import Leandantic.Codec

/-! Decimal codecs preserve the exact mantissa and decimal exponent. Formatted
strings retain their original spelling and carry proofs of their lexical checks. -/
namespace Leandantic.Codec
open Lean

/-- Signed integer; lax mode also accepts decimal integer strings. A JSON number
with a nonzero stored decimal exponent is not an integer token in this codec. -/
def int : Codec Int where
  decode p j := match j with
    | .num ⟨n, 0⟩ => .ok n
    | .str s =>
      match checkIntegerCoercion s true with
      | .tooManyDigits =>
        .fail p (.custom "int_parsing") s!"Quoted signed integer exceeds {maxCoercionDigits} digits"
      | .invalidLargeInput =>
        .fail p (.custom "int_parsing") "Expected a signed integer"
      | .withinLimit =>
        match s.toInt? with
        | some n => .ok n
        | none => .fail p (.custom "int_parsing") "Expected a signed integer" j
    | _ => .fail p (.custom "int_type") "Expected a signed integer" j
  decodeStrict p j := match j with
    | .num ⟨n, 0⟩ => .ok n
    | _ => .fail p (.custom "int_type") "Expected an integer JSON number" j
  encode n := .num ⟨n, 0⟩
  jsonSchema := Json.mkObj [("type", "integer")]

instance : Lawful int := ⟨fun _ _ => rfl⟩
instance : LawfulStrict int := ⟨fun _ _ => rfl⟩
instance : NonNull int := ⟨fun _ h => Json.noConfusion h⟩

/-- Exact base-ten JSON number, not floating point. No string coercions. -/
def decimal : Codec JsonNumber where
  decode p j := match j with
    | .num n => .ok n
    | _ => .fail p (.custom "decimal_type") "Expected a decimal JSON number" j
  encode := .num
  jsonSchema := Json.mkObj [("type", "number")]

instance : Lawful decimal := ⟨fun _ _ => rfl⟩
instance : LawfulStrict decimal := ⟨fun _ _ => rfl⟩
instance : NonNull decimal := ⟨fun _ h => Json.noConfusion h⟩

namespace Format
private def digits (n : Nat) (s : String) := s.length == n && s.toList.all Char.isDigit

/-- Gregorian YYYY-MM-DD with leap years; four-digit years 0001 through 9999. -/
def date (s : String) : Bool := Id.run do
  if s.utf8ByteSize != 10 then return false
  let [y, m, d] := s.splitOn "-" | return false
  unless digits 4 y && digits 2 m && digits 2 d do return false
  let some year := y.toNat? | return false
  let some month := m.toNat? | return false
  let some day := d.toNat? | return false
  let leap := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
  let last := match month with
    | 2 => if leap then 29 else 28
    | 4 | 6 | 9 | 11 => 30
    | _ => 31
  return year > 0 && month ≥ 1 && month ≤ 12 && day ≥ 1 && day ≤ last

/-- Local clock HH:MM:SS. No leap seconds, timezone, or fractional seconds. -/
def time (s : String) : Bool := Id.run do
  if s.utf8ByteSize != 8 then return false
  let [h, m, sec] := s.splitOn ":" | return false
  unless digits 2 h && digits 2 m && digits 2 sec do return false
  return h < "24" && m < "60" && sec < "60"

/-- UTC timestamp YYYY-MM-DDTHH:MM:SSZ. -/
def dateTime (s : String) : Bool := Id.run do
  if s.utf8ByteSize != 20 then return false
  let [d, t] := s.splitOn "T" | return false
  return date d && t.endsWith "Z" && time (t.dropEnd 1).toString

/-- Hyphenated hexadecimal UUID; no restriction on version or variant bits. -/
def uuid (s : String) : Bool :=
  if s.utf8ByteSize != 36 then false
  else
    let groups := s.splitOn "-"
    groups.map String.length == [8, 4, 4, 4, 12] && groups.all (fun g =>
      g.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F'))

/-- A deliberately narrow ASCII mailbox: dot-separated nonempty local atoms and
DNS labels, including at least one dot in the domain. No DNS/network lookup. -/
def email (s : String) : Bool := Id.run do
  if s.utf8ByteSize < 5 || s.utf8ByteSize > 254 then return false
  let [localPart, domain] := s.splitOn "@" | return false
  let labels := domain.splitOn "."
  let okAtom := fun (a : String) => !a.isEmpty &&
    a.toList.all (fun c => c.isAlphanum || c == '_' || c == '+' || c == '-')
  let okLabel := fun (a : String) => !a.isEmpty && a.length ≤ 63 &&
    !a.startsWith "-" && !a.endsWith "-" && a.toList.all (fun c => c.isAlphanum || c == '-')
  return s.length ≤ 254 && localPart.length ≤ 64 && (localPart.splitOn ".").all okAtom &&
    labels.length ≥ 2 && labels.all okLabel
end Format

/-- A format is an annotation; the Lean predicate specifies the exact accepted subset. -/
abbrev formatted (label : String) (test : String → Bool) (schema : Json → Json) :=
  string.refine (fun s => test s = true) (.custom label) (fun _ => "Invalid " ++ label) schema

private def datePattern : String :=
  "(000[1-9]|00[1-9][0-9]|0[1-9][0-9]{2}|[1-9][0-9]{3})-(0[1-9]|1[0-2])-(0[1-9]|[12][0-9]|3[01])"

private def timePattern : String :=
  "([01][0-9]|2[0-3]):[0-5][0-9]:[0-5][0-9]"

abbrev date := formatted "date" Format.date (fun schema =>
  JsonSchema.setProp "pattern" ("^" ++ datePattern ++ "$")
    (JsonSchema.setProp "format" "date" schema))
abbrev time := formatted "time" Format.time
  (JsonSchema.setProp "pattern" ("^" ++ timePattern ++ "$"))
abbrev dateTime := formatted "date-time" Format.dateTime (fun schema =>
  JsonSchema.setProp "pattern" ("^" ++ datePattern ++ "T" ++ timePattern ++ "Z$")
    (JsonSchema.setProp "format" "date-time" schema))
abbrev uuid := formatted "uuid" Format.uuid (fun schema =>
  JsonSchema.setProp "pattern" "^[0-9a-fA-F]{8}(-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}$"
    (JsonSchema.setProp "format" "uuid" schema))
abbrev email := formatted "email" Format.email (JsonSchema.setProp "format" "email")

/-- A case-sensitive string from an explicit enumeration. Empty sets are rejected
at construction so the emitted JSON Schema always has a nonempty enum. -/
abbrev enumString (first : String) (rest : List String := []) :=
  let values := (first :: rest).eraseDups
  string.refine (fun s => s ∈ values) (.custom "enum") (fun _ => "Expected one of: " ++ String.intercalate ", " values)
    (JsonSchema.setProp "enum" (.arr (values.map Json.str).toArray))

end Leandantic.Codec
