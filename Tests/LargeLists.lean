import Tests.Support
import Leandantic.Certified

open Leandantic
open scoped Leandantic.Syntax

namespace Tests.LargeLists

model LargeVerifiedPayload (derive := true) where
  text : String := ""
  items : List Nat := []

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

  IO.println "== large verified JSON round-trip (tail-recursive printer, parser, and equality check) =="
  let bigStr := String.ofList ('"' :: '\n' :: List.replicate 199996 'a' ++ ['\\', '\t'])
  let strPayload : LargeVerifiedPayload := { text := bigStr }
  check ref "verified json: 200k-char string round-trips without stack overflow"
    ((Model.dumpVerified? strPayload).any fun wire =>
      match VerifiedJson.validateVerified (α := LargeVerifiedPayload) wire with
      | .ok out => out.text.length == 200000 && out == strPayload
      | .error _ => false)
  let bigItems := List.range 100000
  let arrPayload : LargeVerifiedPayload := { items := bigItems }
  check ref "verified json: 100k-element array round-trips without stack overflow"
    ((Model.dumpVerified? arrPayload).any fun wire =>
      match VerifiedJson.validateVerified (α := LargeVerifiedPayload) wire with
      | .ok out =>
        out.items.length == 100000 && out.items.head? == some 0 && out.items.getLast? == some 99999
      | .error _ => false)

end Tests.LargeLists
