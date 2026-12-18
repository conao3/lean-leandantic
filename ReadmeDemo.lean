import Leandantic
open Leandantic

leandantic_model User where
  name  : Codec.string
  age   : Codec.nat.atLeast 18        -- constraint lives in the type
  admin : Codec.bool := false         -- default

leandantic_model Team where
  name    : Codec.string.minLength 1
  members : Codec.list (Codec.model User)   -- nested models, lists

#eval (User.validateJson "{\"name\": \"Alice\", \"age\": \"24\", \"role\": \"x\"}").map User.dumpJson
-- ok: {"admin":false,"age":24,"name":"Alice"}

#eval IO.println (User.validateJson "{\"name\": 42, \"age\": 17}" |>.map User.dumpJson)
-- 2 validation errors for User (name: string_type, age: greater_than_equal)

-- Proofs, not runtime hopes:
example (u : User) : 18 ≤ u.age.val := u.age.property
example (u : User) : User.validate u.dumpJsonValue = .ok u := User.validate_dumpJsonValue u
example (t : Team) : ∀ m ∈ t.members, 18 ≤ m.age.val := fun m _ => m.age.property
