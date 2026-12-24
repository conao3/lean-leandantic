import Tests.Support

/-! Generated API, constant bounds, checked nesting, `StringMap` and `TypeAdapter` helpers. -/

open Leandantic
open scoped Leandantic.Syntax

namespace Tests.Api

def maxOffset : Int := 12
def maxTags : Nat := 1 + 2

/-- Signed, list and constant-expression bounds on one model. -/
model Limits (derive := [Repr, DecidableEq]) where
  /-- Whole hours from UTC. -/
  offset : Int (ge := -12) (le := maxOffset) := -3
  /-- At least one tag. -/
  tags as "tag_list" : List String (minLength := 1) (maxLength := maxTags) := ["a"]
  floor : Int (ge := -maxOffset) := 0
  ceiling : Int (le := -1) := -1
  first : List (Option Nat) (minLength := 1) := [none]
  few : List Bool (maxLength := 2) := []
  size : Nat (le := 2 ^ 4) := 16

example (l : Limits) : -12 ≤ l.offset.val ∧ l.offset.val ≤ maxOffset := l.offset.property
example (l : Limits) : 1 ≤ l.tags.val.length ∧ l.tags.val.length ≤ maxTags := l.tags.property
example (l : Limits) : Limits.validate l.dumpJsonValue = .ok l := l.validate_dumpJsonValue
example : DecidableEq Limits := inferInstance

/-- info: Whole hours from UTC. -/
#guard_msgs in
run_cmd do
  let some doc ← Lean.findDocString? (← Lean.getEnv) ``Limits.offset | throwError "missing doc"
  Lean.logInfo doc.trimAscii.toString

/-- error: contradictory bounds: 'ge' (20) exceeds 'le' (maxOffset) -/
#guard_msgs in
example := check_bounds% "ge" (20) "le" (maxOffset) Int (Codec.intRange 20 maxOffset)

/-- error: contradictory bounds: 'ge' (3) exceeds 'le' (-3) -/
#guard_msgs in
model EmptyIntRange where
  n : Int (ge := 3) (le := -3)

/-- error: invalid field default: violates 'ge := -2' -/
#guard_msgs in
model BadIntDefault where
  n : Int (ge := -2) := -3

/-- error: unknown bound 'ge', expected 'minLength' or 'maxLength' -/
#guard_msgs in
model BadListBound where
  xs : List Nat (ge := 1)

/-- error: bound 'ge' does not apply to 'Option' here: bounds cover a field of type Nat, Int, String or List; use an explicit codec such as 'Codec.refine' or 'Codec.list (Codec.natRange lo hi)' -/
#guard_msgs in
example := as_codec% (Option Nat (ge := 1))

/-- error: bound 'le' does not apply to 'Nat' here: bounds cover a field of type Nat, Int, String or List; use an explicit codec such as 'Codec.refine' or 'Codec.list (Codec.natRange lo hi)' -/
#guard_msgs in
example := as_codec% (List (Nat (le := 1)))

-- Codec functions may use the same argument names as the shorthand.
abbrev below (le : Nat) := Codec.nat.atMost le
model CustomArgument where
  n : below (le := 5)

/-- error: leandantic_model: `derive` must be `true`, `false` or a list of class names -/
#guard_msgs in
model BadDerive (derive := Repr) where
  n : Nat

-- Bounded lists of conditional models keep the conditional law.
model Bookings where
  items : List Booking (minLength := 1) (maxLength := 9)

example (b : Bookings) (h : b.Valid) : Bookings.validate b.dumpJsonValue = .ok b :=
  b.validate_dumpJsonValue_of_valid h

-- A checked model with a conditional nested field.
model Trip where
  booking : Booking
  seats : Nat
  where "seats" at seats : (fun t => t.booking.guests.val ≤ t.seats) => "Not enough seats"

model Trips where
  trips : List Trip.Checked

example (t : Trips) (h : t.Valid) : Trips.validate t.dumpJsonValue = .ok t :=
  t.validate_dumpJsonValue_of_valid h

abbrev windows := TypeAdapter.ofType (List Window.Checked)
example (ws : List Window.Checked) : windows.validate (windows.dumpJsonValue ws) = .ok ws :=
  windows.validate_dumpJsonValue ws

-- Laws are available when only the default dictionaries are known.
example [DefaultCodec α] [LawfulDefaultCodec α] (v : α) :
    let a := TypeAdapter.fromDefault α
    a.validate (a.dumpJsonValue v) = .ok v :=
  (TypeAdapter.fromDefault α).validate_dumpJsonValue v

example (v : StringMap (List (Option Person))) :
    let a := (TypeAdapter.fromDefault (StringMap (List (Option Person)))).withStrict.withTitle "People"
    a.validate (a.dumpJsonValue v) = .ok v :=
  TypeAdapter.validate_dumpJsonValue _ v

example (v : List Window.Checked) :
    (TypeAdapter.fromDefault _).validate ((TypeAdapter.fromDefault _).dumpJsonValue v) = .ok v :=
  TypeAdapter.validate_dumpJsonValue _ v

-- The generated verified functions are definitionally the generic ones.
example (p : Person) {s : String} (h : p.dumpVerified? = some s) : Person.validateVerified s = .ok p :=
  Model.validateVerified_dumpVerified p h

def positive : Codec {n : Nat // 0 < n} :=
  Codec.nat.refine (0 < ·) (msg := fun _ => "Input should be positive")

def run (ref : IO.Ref Stats) : IO Unit := do
  IO.println "== generated API, bounds, and helpers =="
  check ref "generated verified functions round-trip"
    ((Person.sample.dumpVerified?).any fun s =>
      (Person.validateVerified s).toOption.any (·.dumpJson == Person.sample.dumpJson))
  check ref "derive_leandantic adds verified functions to hand-written models"
    (codesOf (User.validateVerified "{ }") == ["json_invalid"] &&
      (User.validateVerified r#"{"name":"A","age":18}"#).toOption.any (·.age == 18))
  check ref "validateVerifiedChecked returns the proof-carrying value and every check failure"
    ((Window.validateVerifiedChecked r#"{"a":1,"b":2}"#).toOption.any (·.val.b == 2) &&
      codesOf (Window.validateVerifiedChecked r#"{"a":2,"b":2}"#) == ["window_order"] &&
      (errOf (Window.validateVerifiedChecked "[")).any (fun e =>
        e.title == "Window" && e.codes == [.jsonInvalid]))
  let dup := r#"{"name":"A","name":"B","age":20}"#
  check ref "validateJson takes trailing options and agrees with the wrappers"
    ((User.validateJson dup).toOption.any (·.name == "B") &&
      codesOf (User.validateJson dup { rejectDuplicateKeys := true }) == ["json_duplicate_key"] &&
      codesOf (User.validateJsonWithOptions { rejectDuplicateKeys := true } dup) == ["json_duplicate_key"] &&
      codesOf (User.validateJson dup { limits := { maxBytes := 3 } }) == ["json_too_large"] &&
      codesOf (User.validateJsonWith { maxBytes := 3 } dup) == ["json_too_large"])
  check ref "defaults satisfy signed, list and constant-expression bounds"
    ((Limits.validateJson "{}").toOption.any fun l =>
      l.offset.val == -3 && l.tags.val == ["a"] && l.size.val == 16 &&
        (Limits.validateJson l.dumpJson).toOption == some l)
  check ref "signed and list bounds accept endpoints and report distinct codes"
    ((Limits.validateJson r#"{"offset":"-12","tag_list":["a","b","c"],"floor":-12.0}"#).isOk &&
      (let r := Limits.validateJson
         r#"{"offset":-13,"tag_list":[],"ceiling":0,"few":[true,true,true],"size":17}"#
       codesOf r == ["greater_than_equal", "too_short", "less_than_equal", "too_long", "less_than_equal"] &&
         locsOf r == ["offset", "tag_list", "ceiling", "few", "size"]) &&
      codesOf (Limits.validateJson r#"{"offset":13,"tag_list":["a","b","c","d"]}"#) ==
        ["less_than_equal", "too_long"])
  let prop (key feature : String) :=
    (Limits.jsonSchema.getObjVal? "properties" >>= (·.getObjVal? key) >>=
      (·.getObjVal? feature)).toOption.map Lean.Json.compress
  check ref "schema carries negative and item-count bounds"
    (prop "offset" "minimum" == some "-12" && prop "offset" "maximum" == some "12" &&
      prop "ceiling" "maximum" == some "-1" && prop "tag_list" "minItems" == some "1" &&
      prop "tag_list" "maxItems" == some "3")
  check ref "checked fields enforce checks at nested paths in strict and lax parents"
    ((CheckedWindows.validateJson "{}").toOption.any (·.primary.val.b == 1) &&
      (let r := CheckedWindows.validateJson
         r#"{"primary":{"a":2,"b":1},"extras":[{"a":"0","b":1}],"named":{"k":{"a":3,"b":3}}}"#
       codesOf r == ["window_order", "nat_type", "window_order"] &&
         locsOf r == ["primary", "extras[0].a", "named.k"]) &&
      (windows.validateJson r#"[{"a":"0","b":1.0}]"#).toOption.any (·.map (·.val.b) == [1]))
  check ref "checked codec shares the wire format and schema of its model"
    (Window.checkedCodec.jsonSchema == (Codec.model Window).jsonSchema &&
      Window.checkedCodec.encode ⟨⟨1, 2⟩, by decide⟩ == (⟨1, 2⟩ : Window).dumpJsonValue)
  let m : StringMap Nat := StringMap.ofList [("b", 1), ("a", 2), ("b", 3)]
  check ref "StringMap helpers sort keys, keep the last duplicate and look up entries"
    (m.keys == ["a", "b"] && m.values == [2, 3] && m.size == 2 &&
      m.get? "b" == some 3 && m.get? "c" == none && (∅ : StringMap Nat).size == 0 &&
      (StringMap.empty : StringMap Nat).get? "a" == none)
  let a := (TypeAdapter.ofType (List Nat)).withTitle "Numbers" |>.withStrict |>.withInput
    { limits := { maxBytes := 8 } }
  check ref "TypeAdapter setters and schema text"
    (((errOf (a.validateJson "[\"1\"]")).any fun e => e.title == "Numbers" && e.codes == [.natType]) &&
      codesOf (a.validateJson "[1,2,3,4,5]") == ["json_too_large"] &&
      ((a.withStrict false).validateJson "[\"1\"]").toOption == some [1] &&
      (Lean.Json.parse a.jsonSchemaString).toOption == some a.jsonSchema)
  check ref "refine defaults to value_error"
    ((positive.decode #[] (.num 0)).errors.toList.map (·.code) == [.valueError])
  let detail (input : Option Lean.Json) : ErrorDetail :=
    { loc := #[.key "a"], code := .missing, msg := "Field required", input }
  check ref "errors compare structurally, including the retained input"
    (detail none == detail none && detail none != detail (some .null) &&
      ({ title := "A", errors := #[detail none] } : ValidationError) != { title := "B", errors := #[detail none] })

end Tests.Api
