import Lean.Data.Json

/-!
# Structured validation errors

Every failure carries a location (`loc`), a machine-readable `code`, a human
message and (optionally) the offending input, in the spirit of Pydantic's
`ValidationError.errors()`.
-/

namespace Leandantic
open Lean

/-- One step of a location inside a JSON document. -/
inductive PathSeg where
  | key (name : String)
  | index (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A location inside a JSON document, outermost segment first. -/
abbrev Path := Array PathSeg

def PathSeg.toJson : PathSeg → Json
  | .key k => .str k
  | .index i => .num (JsonNumber.fromNat i)

private def unsafePathChar (c : Char) : Bool :=
  let n := c.toNat
  n < 0x20 || (0x7F ≤ n && n ≤ 0x9F) || n == 0x061C ||
    (0x200E ≤ n && n ≤ 0x200F) || (0x2028 ≤ n && n ≤ 0x202E) ||
    (0x2066 ≤ n && n ≤ 0x2069)

private def escapePathKey (k : String) : String :=
  k.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if unsafePathChar c then
      let hex := fun n => Char.ofNat (if n < 10 then 48 + n else 87 + n)
      let n := c.toNat
      acc ++ "\\u" ++ String.ofList [hex (n / 4096), hex (n / 256 % 16), hex (n / 16 % 16), hex (n % 16)]
    else acc.push c) ""

/-- Simple keys use dot notation; special keys are quoted, e.g. `map["a.b"][1]`.
The empty path is `<root>`, distinct from a key of that spelling. -/
def renderPath (p : Path) : String :=
  if p.isEmpty then "<root>" else
  p.foldl (init := "") fun acc s =>
    match s with
    | .key k =>
      if k.isEmpty || k == "<root>" || k.any (fun c => unsafePathChar c || ".[]\\\"".contains c)
      then acc ++ "[\"" ++ escapePathKey k ++ "\"]"
      else if acc.isEmpty then k else acc ++ "." ++ k
    | .index i => acc ++ "[" ++ toString i ++ "]"

/-- RFC 6901 JSON Pointer in string form, not URI-fragment form.
The root is the empty string, and an empty key renders as `/`. -/
def renderPointer (p : Path) : String :=
  p.foldl (init := "") fun acc s =>
    acc ++ "/" ++ match s with
    | .index i => toString i
    | .key k => (k.replace "~" "~0").replace "/" "~1"

/-- Machine-readable error codes (names follow Pydantic where one exists). -/
inductive ErrorCode where
  | jsonInvalid
  | modelType
  | missing
  | stringType
  | natType
  | natParsing
  | boolType
  | boolParsing
  | listType
  | greaterThanEqual
  | lessThanEqual
  | stringTooShort
  | stringTooLong
  | jsonTooDeep
  | jsonExponentTooLarge
  | jsonTooLarge
  | jsonMantissaTooLarge
  | jsonDuplicateKey
  | extraForbidden
  | valueError
  | custom (name : String)
  deriving DecidableEq, Repr, Inhabited

def ErrorCode.toString : ErrorCode → String
  | .jsonInvalid => "json_invalid"
  | .modelType => "model_type"
  | .missing => "missing"
  | .stringType => "string_type"
  | .natType => "nat_type"
  | .natParsing => "nat_parsing"
  | .boolType => "bool_type"
  | .boolParsing => "bool_parsing"
  | .listType => "list_type"
  | .greaterThanEqual => "greater_than_equal"
  | .lessThanEqual => "less_than_equal"
  | .stringTooShort => "string_too_short"
  | .stringTooLong => "string_too_long"
  | .jsonTooDeep => "json_too_deep"
  | .jsonExponentTooLarge => "json_exponent_too_large"
  | .jsonTooLarge => "json_too_large"
  | .jsonMantissaTooLarge => "json_mantissa_too_large"
  | .jsonDuplicateKey => "json_duplicate_key"
  | .extraForbidden => "extra_forbidden"
  | .valueError => "value_error"
  | .custom n => n

instance : ToString ErrorCode := ⟨ErrorCode.toString⟩

/-- A single validation failure.

`input` keeps the offending value for programmatic use, but it is **not** shown by the
default `toString` / `toJson`: inputs may hold secrets or be very large. Pass
`(withInput := true)` to `render` / `toJson` to include it explicitly. -/
structure ErrorDetail where
  loc : Path
  code : ErrorCode
  msg : String
  input : Option Json := none

/-- Structured form `{loc, code, msg}`; `input` only with `withInput := true`. -/
def ErrorDetail.toJson (e : ErrorDetail) (withInput : Bool := false) : Json :=
  let base : List (String × Json) :=
    [("loc", .arr (e.loc.map PathSeg.toJson)), ("code", .str e.code.toString), ("msg", .str e.msg)]
  Json.mkObj (match withInput, e.input with
    | true, some j => base ++ [("input", j)]
    | _, _ => base)

/-- RFC 6901 JSON Pointer for this structured error location. -/
def ErrorDetail.pointer (e : ErrorDetail) : String := renderPointer e.loc

/-- Human-readable form; `input=...` only with `withInput := true`. -/
def ErrorDetail.render (e : ErrorDetail) (withInput : Bool := false) : String :=
  let inp := match withInput, e.input with
    | true, some j => s!", input={j.compress}"
    | _, _ => ""
  s!"{renderPath e.loc}\n  {e.msg} [code={e.code}{inp}]"

instance : ToString ErrorDetail := ⟨(·.render)⟩

/-- All failures of one validation run, aggregated. -/
structure ValidationError where
  title : String
  errors : Array ErrorDetail

namespace ValidationError

/-- The error codes, in order. Handy in tests. -/
def codes (e : ValidationError) : List ErrorCode := e.errors.toList.map (·.code)

/-- The rendered locations, in order. Handy in tests. -/
def locs (e : ValidationError) : List String := e.errors.toList.map (renderPath ·.loc)

/-- JSON array of the errors; inputs are omitted unless `withInput := true`. -/
def toJson (e : ValidationError) (withInput : Bool := false) : Json :=
  .arr (e.errors.map (·.toJson withInput))

/-- Human-readable report; inputs are omitted unless `withInput := true`. -/
def render (e : ValidationError) (withInput : Bool := false) : String :=
  let n := e.errors.size
  let header := s!"{n} validation error{if n == 1 then "" else "s"} for {e.title}"
  e.errors.foldl (init := header) fun acc d => acc ++ "\n" ++ d.render withInput

instance : ToString ValidationError := ⟨(·.render)⟩

/-- Enable interactive evaluation without revealing the offending input. -/
instance : Repr ValidationError where
  reprPrec e _ := Std.Format.text e.render

end ValidationError

end Leandantic
