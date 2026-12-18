import Leandantic
open Leandantic

leandantic_model User (derive := true) where
  name : String
  age : Codec.nat.atLeast 18
  admin : Bool := false

#eval User.validateJson "{\"name\":\"Ada\",\"age\":36}"
-- Except.ok { name := "Ada", age := 36, admin := false }

example (u : User) : 18 ≤ u.age.val := u.age.property
example (u : User) : User.validate u.dumpJsonValue = .ok u :=
  User.validate_dumpJsonValue u
