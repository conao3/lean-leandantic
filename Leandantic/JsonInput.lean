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

-- Lean's normal parser inserts into a TreeMap and thus loses earlier duplicates.
-- Reuse its string/number token parsers (including Unicode escape handling).
-- Track duplicate decoded keys at each object while constructing the same Json.
mutual
  private partial def value (p : Path) : Parser (Except ErrorDetail Json) := do
    match ← peek! with
    | '[' =>
      skip; ws
      if (← peek!) == ']' then
        skip; ws
        return .ok (.arr #[])
      items p #[]
    | '{' =>
      skip; ws
      if (← peek!) == '}' then
        skip; ws
        return .ok (Json.mkObj [])
      fields p ∅
    | '"' =>
      skip
      let t ← Json.Parser.str
      ws
      return .ok (.str t)
    | 't' => skipString "true"; ws; return .ok (.bool true)
    | 'f' => skipString "false"; ws; return .ok (.bool false)
    | 'n' => skipString "null"; ws; return .ok .null
    | c =>
      if c == '-' || c.isDigit then
        let n ← Json.Parser.num
        ws
        return .ok (.num n)
      else fail "unexpected input"

  private partial def items (p : Path) (acc : Array Json) : Parser (Except ErrorDetail Json) := do
    match ← value (p.push (.index acc.size)) with
    | .error e => return .error e
    | .ok j =>
      let acc := acc.push j
      match ← any with
      | ']' => ws; return .ok (.arr acc)
      | ',' => ws; items p acc
      | _ => fail "unexpected array separator"

  private partial def fields (p : Path) (acc : Std.TreeMap.Raw String Json compare) :
      Parser (Except ErrorDetail Json) := do
    skipChar '"'
    let k ← Json.Parser.str
    ws; skipChar ':'; ws
    let q := p.push (.key k)
    if acc.contains k then
      return .error { loc := q, code := .jsonDuplicateKey, msg := "Duplicate JSON object key" }
    match ← value q with
    | .error e => return .error e
    | .ok j =>
      let acc := acc.insert k j
      match ← any with
      | '}' => ws; return .ok (.obj acc)
      | ',' => ws; fields p acc
      | _ => fail "unexpected object separator"
end

private def parseUnique (s : String) : Except ErrorDetail Json :=
  match Parser.run (do
    ws
    let r ← value #[]
    if r.isOk then eof
    return r) s with
  | .ok j => j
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
