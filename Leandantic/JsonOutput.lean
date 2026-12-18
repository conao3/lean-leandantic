import Leandantic.Limits

/-! Runtime JSON output preserving both components of a Lean.JsonNumber. -/
namespace Leandantic.JsonOutput
open Lean

/-- Lean's default formatting drops trailing zeros and can emit invalid scaled
zeros. Write ordinary fixed-point money amounts directly. For large scales,
use an exponent, keeping both parts within the default input limits whenever
possible. An arbitrary scale must never allocate that many padding zeros. -/
def number (n : JsonNumber) : String := Id.run do
  if n.exponent == 0 then return toString n.mantissa
  let limits : JsonLimits := {}
  let places := if n.exponent ≤ 16 then n.exponent
    else if n.exponent < limits.maxMantissaDigits + limits.maxExponent then
      n.exponent - limits.maxExponent
    else 0
  let suffix := if places == n.exponent then "" else s!"e-{n.exponent - places}"
  if places == 0 then return toString n.mantissa ++ suffix
  let digits := toString n.mantissa.natAbs
  let sign := if n.mantissa < 0 then "-" else ""
  if places ≥ digits.length then
    let zeros := String.ofList (List.replicate (places - digits.length) '0')
    return sign ++ "0." ++ zeros ++ digits ++ suffix
  return sign ++ (digits.dropEnd places).toString ++ "." ++
    (digits.takeEnd places).toString ++ suffix

private def newline (pretty : Bool) (depth : Nat) (s : String) : String :=
  if pretty then s.push '\n' ++ String.ofList (List.replicate (depth * 2) ' ') else s

/-- Reuse Lean's string escaping and traverse objects in sorted key order. -/
private partial def write (pretty : Bool) (depth : Nat) (acc : String) (j : Json) : String := Id.run do
  match j with
  | .null => return acc ++ "null"
  | .bool b => return acc ++ toString b
  | .str s => return Json.renderString s acc
  | .num n => return acc ++ number n
  | .arr xs =>
    if xs.isEmpty then return acc ++ "[]"
    let mut out := acc.push '['
    for h : i in [:xs.size] do
      if i > 0 then out := out.push ','
      out := write pretty (depth + 1) (newline pretty (depth + 1) out) xs[i]
    return (newline pretty depth out).push ']'
  | .obj kvs =>
    if kvs.isEmpty then return acc ++ "{}"
    let mut out := acc.push '{'
    let mut first := true
    for (k, v) in kvs do
      if !first then out := out.push ','
      first := false
      out := Json.renderString k (newline pretty (depth + 1) out)
      out := write pretty (depth + 1) (out ++ if pretty then ": " else ":") v
    return (newline pretty depth out).push '}'

def render (j : Json) (pretty := false) : String := write pretty 0 "" j

end Leandantic.JsonOutput
