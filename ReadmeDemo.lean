import Leandantic
open Leandantic

leandantic_model User where
  name  : Codec.string
  age   : Codec.nat.atLeast 18        -- constraint lives in the type
  admin : Codec.bool := false         -- default

leandantic_model Team where
  name    : Codec.string.minLength 1
  members : Codec.list (Codec.model User)   -- nested models, lists

leandantic_model Booking (strict := true, extra := .forbid) where
  checkIn  as "check_in"  : Codec.nat
  checkOut as "check_out" : Codec.nat
  guests                  : Codec.nat.atLeast 1
  where "invalid_range" : (fun b => b.checkIn < b.checkOut) =>
    "check_out must be after check_in"

#eval (User.validateJson "{\"name\": \"Alice\", \"age\": \"24\", \"role\": \"x\"}").map User.dumpJson
-- ok: {"admin":false,"age":24,"name":"Alice"}

#eval IO.println (User.validateJson "{\"name\": 42, \"age\": 17}" |>.map User.dumpJson)
-- 2 validation errors for User (name: string_type, age: greater_than_equal)

#eval Booking.validateJson "{\"check_in\": 10, \"check_out\": 15, \"guests\": 2}" |>.map Booking.dumpJson
-- ok: {"check_in":10,"check_out":15,"guests":2}

#eval Booking.jsonSchemaString

-- Proofs, not runtime hopes:
example (u : User) : 18 ≤ u.age.val := u.age.property
example (u : User) : User.validate u.dumpJsonValue = .ok u := User.validate_dumpJsonValue u
example (t : Team) : ∀ m ∈ t.members, 18 ≤ m.age.val := fun m _ => m.age.property
example (b : Booking) (h : b.checkIn < b.checkOut) :
    Booking.validate b.dumpJsonValue = .ok b := by
  apply Booking.validate_dumpJsonValue_of_valid b
  intro p
  simp [Booking.checks, ModelCheck.all, ModelCheck.and, ModelCheck.ofPred, ModelCheck.empty, h]

leandantic_model Window (derive := true) where
  a : Nat
  b : Nat
  where "window_order" : (fun w => w.a < w.b) => "a must be less than b"

leandantic_model Timetable (strict := true) where
  windows : StringMap Window
  tags : List (Option String) := []

#eval Window.validateJson "{\"a\":1,\"b\":2}"
#eval (Timetable.validateJson "{\"windows\":{\"朝\":{\"a\":8,\"b\":9}}}").map Timetable.dumpJson
