import Tests.Support

open Leandantic

namespace Tests.LargeLists

def run (ref : IO.Ref Stats) : IO Unit := do
  IO.println "== input protection: Codec.nat on direct Json values =="
  check ref "nat: 1 * 10^-(10^12) rejected as fractional without computing 10^e"
    (match Codec.nat.decode #[] (.num ⟨1, 1000000000000⟩) with
      | .err es => es.toList.map (·.code) == [ErrorCode.natType] | .ok _ => false)
  check ref "nat: zero mantissa with huge exponent is 0"
    (match Codec.nat.decode #[] (.num ⟨0, 1000000000000⟩) with | .ok n => n == 0 | .err _ => false)
  check ref "nat: 2400 * 10^-2 is 24, 2401 * 10^-2 fractional"
    ((match Codec.nat.decode #[] (.num ⟨2400, 2⟩) with | .ok n => n == 24 | .err _ => false) &&
     (match Codec.nat.decode #[] (.num ⟨2401, 2⟩) with | .ok _ => false | .err _ => true))

  IO.println "== long lists (tail-recursive decoder) =="
  let n := 200000
  match (Codec.list Codec.nat).decode #[] (.arr (Array.replicate n (Lean.Json.str "x"))) with
  | .err es =>
    let firstLoc := es[0]?.map (fun d => renderPath d.loc)
    let lastLoc := es.back?.map (fun d => renderPath d.loc)
    check ref "long list: every error kept, in index order"
      (es.size == n && firstLoc == some "[0]" && lastLoc == some s!"[{n - 1}]")
  | .ok _ => check ref "long bad list rejected" false
  let good : Lean.Json := .arr ((Array.range n).map (fun i => .num (Lean.JsonNumber.fromNat i)))
  check ref "long list: values decoded in order"
    (match (Codec.list Codec.nat).decode #[] good with
      | .ok l => l.length == n && l.head? == some 0 && l.getLast? == some (n - 1) | .err _ => false)

end Tests.LargeLists
