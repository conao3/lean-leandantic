import Tests.Support

open Leandantic

namespace Tests.Ergonomics

-- Importing the library leaves common identifiers available.
def model : String := "example"

open scoped Leandantic.Syntax

/-- Aliases, reversed bounds, checked defaults and deriving compose. -/
model Member (derive := true) where
  name as "first_name" : String (minLength := 1) (maxLength := 3)
  age : Nat (le := 100) (ge := 18) := 21

model Team (strict := true, extra := .forbid) where
  model : List Member
  seats : Nat (ge := 1) := 1
  label : String (maxLength := 2) := "日本"

leandantic_model Exact where
  value : Nat (ge := 2) (le := 2) := 2
  note : String (minLength := 1)
  index : Nat (le := 5)
  enabled : Codec.bool := true

example (m : Member) : 18 ≤ m.age.val ∧ m.age.val ≤ 100 := m.age.property
example (m : Member) : m.name.val.length ≤ 3 := m.name.property.2
example (t : Team) : Team.validate t.dumpJsonValue = .ok t := Team.validate_dumpJsonValue t
example : Codec.LawfulStrict (Codec.option (Codec.natRange 1 5)) := inferInstance
example : Codec.Lawful (Codec.list (Codec.lengthRange 1 5)) := inferInstance

/-- error: contradictory bounds: 'ge' (21) exceeds 'le' (20) -/
#guard_msgs in
model EmptyRange where
  age : Nat (ge := 21) (le := 20)

/-- error: duplicate bound 'maxLength' -/
#guard_msgs in
model Duplicate where
  name : String (maxLength := 1) (maxLength := 2)

/-- error: bound 'ge' must be a natural number literal -/
#guard_msgs in
model BadBound where
  age : Nat (ge := -1)

/-- error: unknown bound 'le', expected 'minLength' or 'maxLength' -/
#guard_msgs in
model WrongKind where
  name : String (le := 5)

/-- error: invalid field default: violates 'ge := 18' -/
#guard_msgs in
model BadAge where
  age : Nat (ge := 18) (le := 100) := 17

/-- error: invalid field default: violates 'maxLength := 1' -/
#guard_msgs in
model BadName where
  name : String (maxLength := 1) := "日本"

def run (ref : IO.Ref Stats) : IO Unit := do
  IO.println "== model shorthand and proof-carrying bounds =="
  check ref "model remains usable as an identifier and defaults are applied"
    (model == "example" && (Team.validateJson r#"{"model":[{"first_name":"葵"}]}"#).toOption.any
      (fun t => t.seats.val == 1 && t.label.val == "日本" && t.model.head?.any (·.age.val == 21)))
  check ref "inclusive bounds accept endpoints and round-trip aliased values"
    ([r#"{"first_name":"A","age":"18"}"#, r#"{"first_name":"山田葵","age":100}"#].all
      (fun s => (Member.validateJson s).toOption.any fun m =>
        (Member.validateJson m.dumpJson).toOption == some m))
  check ref "strictness propagates through a list to a bounded field"
    (let r := Team.validateJson r#"{"model":[{"first_name":"A","age":"18"}]}"#
     codesOf r == ["nat_type"] && locsOf r == ["model[0].age"])
  check ref "both endpoints have distinct diagnostics, in field order at aliased paths"
    (let r := Team.validateJson
       r#"{"model":[{"first_name":"","age":17},{"first_name":"abcd","age":101}]}"#
     codesOf r == ["string_too_short", "greater_than_equal", "string_too_long", "less_than_equal"] &&
       locsOf r == ["model[0].first_name", "model[0].age", "model[1].first_name", "model[1].age"])
  check ref "single bounds and equal endpoints work in leandantic_model with an explicit codec"
    ((Exact.validateJson r#"{"note":"x","index":5}"#).toOption.any
      (fun e => e.value.val == 2 && e.enabled) &&
      codesOf (Exact.validateJson r#"{"value":3,"note":"","index":6}"#) ==
        ["less_than_equal", "string_too_short", "less_than_equal"])
  let prop (key feature : String) :=
    (Member.jsonSchema.getObjVal? "properties" >>= (·.getObjVal? key) >>=
      (·.getObjVal? feature) >>= Lean.Json.getNat?).toOption
  check ref "schema retains both bounds and the validated default under wire names"
    (prop "first_name" "minLength" == some 1 && prop "first_name" "maxLength" == some 3 &&
      prop "age" "minimum" == some 18 && prop "age" "maximum" == some 100 &&
      prop "age" "default" == some 21)

end Tests.Ergonomics
