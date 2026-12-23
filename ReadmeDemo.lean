import Leandantic
open Leandantic
open scoped Leandantic.Syntax

model User (derive := true) where
  name : String (minLength := 1)
  age : Nat (ge := 18) (le := 120)
  admin : Bool := false

/-- info: Except.ok { name := "Ada", age := 36, admin := false } -/
#guard_msgs in
#eval User.validateJson r#"{"name":"Ada","age":"36"}"#

example (u : User) : 18 ≤ u.age.val ∧ u.age.val ≤ 120 := u.age.property

example (u : User) {s : String} (h : Model.dumpVerified? u = some s) :
    VerifiedJson.validateVerified s = .ok u :=
  Model.validateVerified_dumpVerified u h
