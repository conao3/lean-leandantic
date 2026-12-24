import Leandantic
import Examples.DSL

/-!
# Advanced examples: aliases, strict/extra policies, cross-field checks, JSON Schema, verified strings
-/

open Leandantic

/-- Aliased wire keys with defaults and bounds. -/
leandantic_model Account where
  firstName as "first_name"    : Codec.string.minLength 1
  lastName  as "last_name"     : Codec.string.minLength 1
  age       as "age_years"     : Codec.nat.atLeast 18
  active    as "is_active"     : Codec.bool := true
  nickname  as "nick_name"     : Codec.option Codec.string := none

/-- Opt-in strict primitive decoding and extra-key rejection. -/
leandantic_model StrictConfig (strict := true, extra := .forbid) where
  port  as "listen_port" : Codec.nat.atMost 65535
  debug as "debug_mode"  : Codec.bool := false
  host                   : Codec.string.minLength 1

/-- Cross-field validation with aliases and extra-key rejection. -/
leandantic_model Booking (extra := .forbid) where
  checkIn  as "check_in"  : Codec.nat
  checkOut as "check_out" : Codec.nat
  guests                  : Codec.nat.atLeast 1
  note                    : Codec.option Codec.string := none
  where "invalid_range" : (fun b => b.checkIn < b.checkOut) =>
    "check_out must be strictly greater than check_in"

/-- Nested lawful model for demonstrating JSON Schema across nested models, arrays,
    aliases, required/defaulted fields, and bounds. -/
leandantic_model Reservation (extra := .forbid) where
  id      as "reservation_id" : Codec.nat.atLeast 1
  account                     : Codec.model Account
  config                      : Codec.model StrictConfig
  items                       : Codec.list (Codec.model Shop.Item)
  tags                        : Codec.list Codec.string := []

/-- Lax leaf model (default coercion and `extra := .ignore`). -/
leandantic_model LaxLeaf where
  n    : Codec.nat
  flag : Codec.bool

/-- Lax aliased leaf model with `extra := .forbid`. -/
leandantic_model LaxAliasedLeaf (extra := .forbid) where
  count   as "item_count" : Codec.nat
  enabled as "is_enabled" : Codec.bool

/-- Strict outer model nesting lax models directly, in lists, and in aliased options. -/
leandantic_model StrictEnvelope (strict := true, extra := .forbid) where
  item                  : Codec.model LaxLeaf
  items                 : Codec.list (Codec.model LaxLeaf) := []
  optItem as "opt_item" : Codec.option (Codec.model LaxAliasedLeaf) := none

/-! ## Proved theorems for the advanced models -/

theorem Account.keys_are_aliases (a : Account) :
    (Account.schema.encode a).map Prod.fst =
      ["first_name", "last_name", "age_years", "is_active", "nick_name"] :=
  Account.dump_keys a

/-- Soundness of cross-field validation: every validated `Booking` satisfies `checkIn < checkOut`. -/
theorem Booking.validate_range {j : Lean.Json} {b : Booking}
    (h : Booking.validate j = .ok b) :
    b.checkIn < b.checkOut :=
  (Booking.checks_iff b #[]).mp (Booking.validate_checks_ok h)

/-- Conditional round-trip for `Booking`: any `Booking` with `checkIn < checkOut` round-trips. -/
theorem Booking.roundtrip_of_valid (b : Booking) (h : b.checkIn < b.checkOut) :
    Booking.validate b.dumpJsonValue = .ok b :=
  Booking.validate_dumpJsonValue_of_valid b fun p => (Booking.checks_iff b p).mpr h

/-- End-to-end verified string round-trip for `Person` on the `VerifiedJson` subset. -/
def Person.toVJson (p : Person) : VerifiedJson.VJson :=
  .obj [
    ("name", .str p.name),
    ("age", .nat p.age.val),
    ("email", match p.email with | none => .null | some s => .str s),
    ("admin", .bool p.admin)
  ]

theorem Person.toVJson_toJson (p : Person) :
    p.toVJson.toJson = p.dumpJsonValue := by
  cases p with
  | mk name age email admin =>
    cases email <;> rfl

theorem Person.validateVerified_roundtrip (p : Person)
    (hname : VerifiedJson.SafeString p.name)
    (hemail : ∀ s, p.email = some s → VerifiedJson.SafeString s) :
    VerifiedJson.validateVerified (α := Person) (VerifiedJson.print p.toVJson) = .ok p := by
  apply VerifiedJson.validateVerified_of_dumpJsonValue p p.toVJson
  · refine ⟨(VerifiedJson.isSafeString_iff "name").mp rfl, hname,
            (VerifiedJson.isSafeString_iff "age").mp rfl, trivial,
            (VerifiedJson.isSafeString_iff "email").mp rfl, ?_,
            (VerifiedJson.isSafeString_iff "admin").mp rfl, trivial, trivial⟩
    cases he : p.email with
    | none => trivial
    | some s => exact hemail s he
  · exact p.toVJson_toJson


/-- Bounds compose in either order, preserving both proofs. -/
leandantic_model BoundedEndpoint where
  port : (Codec.nat.atLeast 1).atMost 65535 := 443
  name : (Codec.string.maxLength 30).minLength 1 := "main"
  count : Codec.nat.atLeast 1 := 1

example (e : BoundedEndpoint) : 1 ≤ e.port.val.val := e.port.val.property
example (e : BoundedEndpoint) : e.port.val.val ≤ 65535 := e.port.property

/-- A strict outer model still runs its nested models' cross-field checks. -/
leandantic_model Schedule (strict := true, extra := .forbid) where
  entries : Codec.list (Codec.model Booking) := []
  backup : Codec.option (Codec.model Booking) := none

/-- A meaningful sufficient condition, not a round trip for arbitrary bookings. -/
theorem Schedule.roundtrip (s : Schedule)
    (h : ∀ b ∈ s.entries, b.checkIn < b.checkOut)
    (hb : ∀ b, s.backup = some b → b.checkIn < b.checkOut) :
    Schedule.validate s.dumpJsonValue = .ok s := by
  have valid (b : Booking) (hlt : b.checkIn < b.checkOut) : Booking.Valid b := by
    refine ⟨trivial, trivial, trivial, ?_, ?_⟩
    · cases b.note <;> trivial
    · exact fun p => (Booking.checks_iff b p).mpr hlt
  apply Schedule.validate_dumpJsonValue_of_valid
  refine ⟨fun b hm => valid b (h b hm), ?_, trivial⟩
  cases he : s.backup with
  | none => trivial
  | some b => exact valid b (hb b he)

/-- Type shorthand composes with explicit codecs and nested models. -/
leandantic_model ProfileWire (derive := true) where
  name : String
  offset : Int := -1
  emails : List (Option String) := []
  attributes : StringMap Nat := {}
  timestamp : Codec.dateTime
  role : Codec.enumString "reader" ["writer"] := "reader"

example : BEq ProfileWire := inferInstance
example : Repr ProfileWire := inferInstance

leandantic_model Batch where
  bookings : List (Option Booking) := []
  price : Lean.JsonNumber
  id : Codec.uuid
  owner : Codec.email
  day : Codec.date
  starts : Codec.time

example : VerifiedJson.parse (VerifiedJson.print (.obj [("日本語", .str "😀\n\"\\")])) =
    some (.obj [("日本語", .str "😀\n\"\\")]) := by
  apply VerifiedJson.parse_print
  exact ⟨(VerifiedJson.isSafeString_iff _).mp rfl, (VerifiedJson.isSafeString_iff _).mp rfl, trivial⟩

/-- This invariant is checked on the wire, not baked into the structure. -/
leandantic_model Window (derive := true) where
  a : Nat
  b : Nat
  where "window_order" : (fun w => w.a < w.b) => "a must be less than b"

leandantic_model Windows (strict := true) where
  windows : StringMap Window

/-- Arbitrarily named windows round-trip only when each one is valid. -/
theorem Windows.roundtrip (w : Windows) (h : ∀ kv ∈ w.windows.val, kv.2.a < kv.2.b) :
    Windows.validate w.dumpJsonValue = .ok w := by
  apply Windows.validate_dumpJsonValue_of_valid
  refine ⟨fun kv hm => ⟨trivial, trivial, ?_⟩, trivial⟩
  exact fun p => (Window.checks_iff kv.2 p).mpr (h kv hm)

/-- Checked values keep their proofs inside a parent model. The parent is
lawful, so it round-trips without a hypothesis on the nested windows. -/
leandantic_model CheckedWindows (strict := true) where
  /-- The window that is always present. -/
  primary : Window.Checked := ⟨{ a := 0, b := 1 }, by decide⟩
  extras : List Window.Checked := []
  named : StringMap Window.Checked := {}
  backup : Option Window.Checked := none

example (w : CheckedWindows) : w.primary.val.a < w.primary.val.b := w.primary.property

theorem CheckedWindows.roundtrip (w : CheckedWindows) :
    CheckedWindows.validate w.dumpJsonValue = .ok w :=
  w.validate_dumpJsonValue

leandantic_model NullableLayers where
  value : Option (Option Nat) := none

example : ¬ NullableLayers.Valid ⟨some none⟩ := by
  intro h
  exact h.1.2 rfl

/-- A check attached to a Lean field follows that field's JSON alias. -/
leandantic_model CheckedRange (extra := .forbid) where
  low : Nat
  high as "end" : Nat
  where "bad_order" at high : (fun r => r.low < r.high) => "low must be less than high"

leandantic_model DefaultsEnvelope (strict := true) where
  range as "primary_range" : CheckedRange := { low := 8, high := 4 }
  ranges : List CheckedRange := [{ low := 2, high := 2 }]
  fallback : Option CheckedRange := some { low := 1, high := 0 }

leandantic_model GoodDefaultsEnvelope where
  range as "primary_range" : CheckedRange := { low := 1, high := 2 }
  ranges : List CheckedRange := [{ low := 2, high := 3 }]
  fallback : Option CheckedRange := some { low := 3, high := 4 }

abbrev arrayAdapter : TypeAdapter (List CheckedRange) :=
  { codec := Codec.list (Codec.model CheckedRange), title := "Ranges", strict := true }

theorem arrayAdapterRoundTrip (rs : List CheckedRange) (h : ∀ r ∈ rs, r.low < r.high) :
    arrayAdapter.validate (arrayAdapter.dumpJsonValue rs) = .ok rs := by
  apply TypeAdapter.validate_dumpJsonValue_of_valid
  intro r hr
  refine ⟨trivial, trivial, ?_⟩
  exact fun p => (CheckedRange.checks_iff r p).mpr (h r hr)

abbrev verifiedAdapter : TypeAdapter (List Nat) := { codec := Codec.list Codec.nat }

theorem verifiedAdapterRoundTrip :
    verifiedAdapter.validateVerified (VerifiedJson.print (.arr [.nat 1, .nat 2])) = .ok [1, 2] := by
  refine TypeAdapter.validateVerified_of_dumpJsonValue verifiedAdapter [1, 2] ?_ (.arr [.nat 1, .nat 2]) ?_ rfl
  · intro _ _
    trivial
  · exact ⟨trivial, trivial, trivial⟩
