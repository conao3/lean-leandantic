import Tests.Support
import Leandantic.Certified

open Leandantic

namespace Tests.Certified

-- A concrete existence proof also guards against a vacuous serializer.
example : ∃ s, Model.dumpVerified? Person.sample = some s ∧
    VerifiedJson.validateVerified s = .ok Person.sample := by
  have hp : (Model.dumpVerified? Person.sample).isSome := by decide +kernel
  obtain ⟨s, h⟩ := Option.isSome_iff_exists.mp hp
  exact ⟨s, h, Model.validateVerified_dumpVerified Person.sample h⟩

example (v : Reservation) {s : String} (h : Model.dumpVerified? v = some s) :
    VerifiedJson.validateVerified s = .ok v :=
  Model.validateVerified_dumpVerified v h

example (v : Booking) (hv : v.checkIn < v.checkOut)
    {s : String} (h : Model.dumpVerified? v = some s) :
    VerifiedJson.validateVerified s = .ok v :=
  Model.validateVerified_dumpVerified_of_valid v (v.roundtrip_of_valid hv) h

example : verifiedAdapter.validateVerified "[1,2]" = .ok [1, 2] :=
  verifiedAdapter.validateVerified_dumpVerified [1, 2] (by decide +kernel)

example (rs : List CheckedRange) (hv : arrayAdapter.codec.Valid rs)
    {s : String} (h : arrayAdapter.dumpVerified? rs = some s) :
    arrayAdapter.validateVerified s = .ok rs :=
  arrayAdapter.validateVerified_dumpVerified_of_valid rs hv h

private def reservation : Reservation := {
  id := ⟨7, by decide⟩
  account := {
    firstName := ⟨"花子", by decide⟩, lastName := ⟨"山田", by decide⟩, age := ⟨29, by decide⟩
    nickname := some "A\nB\t\\\""
  }
  config := { port := ⟨8080, by decide⟩, host := ⟨"example.org", by decide⟩ }
  items := [{ sku := ⟨"AB", by decide⟩, qty := ⟨2, by decide⟩, tags := ["🦉"] }]
}

def run (ref : IO.Ref Stats) : IO Unit := do
  IO.println "== automatic verified serialization =="
  check ref "nested aliased models preserve Unicode, escapes, bounds, lists and defaults"
    ((Model.dumpVerified? reservation).any fun s =>
      s.contains "\"reservation_id\":7" && s.contains "\"first_name\":\"花子\"" &&
      (VerifiedJson.validateVerified (α := Reservation) s).toOption.any fun r =>
        r.account.nickname == reservation.account.nickname && r.config.port.val == 8080 &&
        r.items.map (·.tags) == [["🦉"]] && r.tags.isEmpty)
  check ref "conditional model checks run when validating the verified text"
    (let b : Booking := { checkIn := 1, checkOut := 3, guests := ⟨2, by decide⟩ }
     (Model.dumpVerified? b).any (fun s =>
       (VerifiedJson.validateVerified (α := Booking) s).toOption.any (·.checkOut == 3)) &&
     (Model.dumpVerified? { b with checkOut := 0 }).any (fun s =>
       codesOf (VerifiedJson.validateVerified (α := Booking) s) == ["invalid_range"]))
  check ref "strict top-level array of conditional records round-trips"
    ((arrayAdapter.dumpVerified? [⟨1, 4⟩, ⟨5, 9⟩]).any fun s =>
      (arrayAdapter.validateVerified s).toOption.any fun rs => rs.map (·.high) == [4, 9])
  check ref "signed scalar and exact scaled numbers use compact verified syntax"
    ((TypeAdapter.ofType Int).dumpVerified? (-43) == some "-43" &&
      VerifiedJson.dump? (.arr #[.num ⟨-125, 2⟩, .num ⟨0, 9⟩, .null]) == some "[-125e-2,0e-9,null]")
  check ref "unsupported control characters are rejected inside values and keys"
    ((Model.dumpVerified? { Person.sample with email := some "nul\x00" }).isNone &&
      (VerifiedJson.dump? (.arr #[Lean.Json.mkObj [("bad\x01key", .null)]])).isNone)
  check ref "balanced object replay handles varied insertion orders"
    ([1, 3, 7, 29].all fun step =>
      let entries := (List.range 61).map fun (i : Nat) =>
        (toString ((i * step) % 61), Lean.Json.num ⟨i, 0⟩)
      let j := Lean.Json.mkObj entries
      (VerifiedJson.dump? j).any fun s => VerifiedJson.parseJson s == some j)
  check ref "a raw tree with incorrect cached size cannot obtain an equality certificate"
    (let j : Lean.Json := .obj ⟨⟨.inner 2 "k" .null .leaf .leaf⟩⟩
     (VerifiedJson.dump? j).isNone)

end Tests.Certified
