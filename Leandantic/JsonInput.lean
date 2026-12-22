import Leandantic.Limits

namespace Leandantic
open Lean

private def invalidJson : ErrorDetail :=
  { loc := #[], code := .jsonInvalid, msg := "Invalid JSON: syntax error" }

/-- Parse with resource limits, using Lean's default last-key-wins semantics. -/
def JsonLimits.parse (lim : JsonLimits) (s : String) : Except ErrorDetail Json :=
  match lim.scan s with
  | some e => .error e
  | none => (Json.parse s).mapError fun _ => invalidJson

/-- Text-only settings; duplicate detection is opt-in. A parsed Json object
already collapsed any duplicate keys, so this policy must run on the text. -/
structure JsonInputOptions where
  limits : JsonLimits := {}
  rejectDuplicateKeys : Bool := false
  deriving Repr, Inhabited

namespace JsonInputOptions
open Std.Internal.Parsec Std.Internal.Parsec.String

private def firstErr : Option ErrorDetail → Option ErrorDetail → Option ErrorDetail
  | some e, _ => some e
  | none, e => e

-- Lean's normal parser inserts into a TreeMap and thus loses earlier duplicates.
-- Reuse its string/number token parsers (including Unicode escape handling).
-- Track duplicate decoded keys at each object while always parsing the full input
-- so malformed JSON never gets misreported as a duplicate-key error.
mutual
  private partial def value (p : Path) : Parser (Json × Option ErrorDetail) := do
    match ← peek! with
    | '[' =>
      skip; ws
      if (← peek!) == ']' then
        skip; ws
        return (.arr #[], none)
      items p #[] none
    | '{' =>
      skip; ws
      if (← peek!) == '}' then
        skip; ws
        return (Json.mkObj [], none)
      fields p ∅ none
    | '"' =>
      skip
      let t ← Json.Parser.str
      ws
      return (.str t, none)
    | 't' => skipString "true"; ws; return (.bool true, none)
    | 'f' => skipString "false"; ws; return (.bool false, none)
    | 'n' => skipString "null"; ws; return (.null, none)
    | c =>
      if c == '-' || c.isDigit then
        let n ← Json.Parser.num
        ws
        return (.num n, none)
      else fail "unexpected input"

  private partial def items (p : Path) (acc : Array Json) (dup : Option ErrorDetail) :
      Parser (Json × Option ErrorDetail) := do
    let (j, d) ← value (p.push (.index acc.size))
    let dup := firstErr dup d
    let acc := acc.push j
    match ← any with
    | ']' => ws; return (.arr acc, dup)
    | ',' => ws; items p acc dup
    | _ => fail "unexpected array separator"

  private partial def fields (p : Path) (acc : Std.TreeMap.Raw String Json compare)
      (dup : Option ErrorDetail) : Parser (Json × Option ErrorDetail) := do
    skipChar '"'
    let k ← Json.Parser.str
    ws; skipChar ':'; ws
    let q := p.push (.key k)
    let dup :=
      if acc.contains k then
        firstErr dup (some { loc := q, code := .jsonDuplicateKey, msg := "Duplicate JSON object key" })
      else dup
    let (j, d) ← value q
    let dup := firstErr dup d
    let acc := acc.insert k j
    match ← any with
    | '}' => ws; return (.obj acc, dup)
    | ',' => ws; fields p acc dup
    | _ => fail "unexpected object separator"
end

private def parseUnique (s : String) : Except ErrorDetail Json :=
  match Parser.run (do
    ws
    let r ← value #[]
    eof
    return r) s with
  | .ok (_, some e) => .error e
  | .ok (j, none) => .ok j
  | .error _ => .error invalidJson

/-- Parse one JSON value without retaining syntax-error input. The opt-in mode
reports the first duplicate key, with the same escaped-string semantics as Lean. -/
def parse (opts : JsonInputOptions) (s : String) : Except ErrorDetail Json :=
  if opts.rejectDuplicateKeys then
    match opts.limits.scan s with
    | some e => .error e
    | none => parseUnique s
  else opts.limits.parse s

end JsonInputOptions
end Leandantic
