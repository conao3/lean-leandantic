import Leandantic

/-!
# Example: `User` (low-level `ObjCodec`)

Hand-written `structure` and `ObjCodec` definition corresponding to the `model`
DSL used in `ReadmeDemo.lean` and `Examples/Stay.lean`.

* `name`  : string
* `age`   : natural number `>= 18`; the string `"24"` is coerced to `24`
* `admin` : boolean, `false` when omitted
* unknown keys are stripped
-/

open Leandantic

/-- The constraint `18 ≤ age` lives in the type, as a proof field. -/
structure User where
  name : String
  age : Nat
  age_ge : 18 ≤ age
  admin : Bool

namespace User

/-- The one and only definition of the model's fields. -/
def schema : ObjCodec User User :=
  (fun name (age : {n : Nat // 18 ≤ n}) admin =>
      { name, age := age.val, age_ge := age.property, admin : User })
    <$> field "name" Codec.string (·.name)
    <*> field "age" (Codec.nat.atLeast 18) (fun u => ⟨u.age, u.age_ge⟩)
    <*> fieldD "admin" Codec.bool false (·.admin)

end User

instance : Model User := ⟨"User", User.schema⟩
instance : LawfulModel User := by leandantic_lawful User.schema

derive_leandantic User

namespace User

instance : BEq User := ⟨fun a b => a.name == b.name && a.age == b.age && a.admin == b.admin⟩

instance : ToString User :=
  ⟨fun u => s!"User(name={repr u.name}, age={u.age}, admin={u.admin})"⟩

/-- Every `User` is an adult: the constraint is a theorem, not a runtime hope. -/
theorem adult (u : User) : 18 ≤ u.age := u.age_ge

/-- Whatever JSON came in, a successful validation yields `18 ≤ age`. -/
theorem validate_adult {j : Lean.Json} {u : User} (_ : User.validate j = .ok u) : 18 ≤ u.age :=
  u.age_ge

/-- Round trip on `Lean.Json` values, for every user. -/
theorem validate_dumpJsonValue (u : User) : User.validate u.dumpJsonValue = .ok u :=
  Model.validate_dumpJsonValue u

/-- Dumping emits exactly `name`, `age`, `admin`. -/
theorem dump_keys (u : User) : (User.schema.encode u).map Prod.fst = ["name", "age", "admin"] :=
  User.schema.encode_keys u

/-- Adding any key other than `name`/`age`/`admin` to a well-formed JSON object does not
change the validation result. -/
theorem validate_ignores_unknown (kvs : Std.TreeMap.Raw String Lean.Json compare) (hwf : kvs.WF)
    (k : String) (v : Lean.Json) (hk : k ∉ ["name", "age", "admin"]) :
    User.validate (.obj (kvs.insert k v)) = User.validate (.obj kvs) :=
  Model.validate_insert_unknown kvs hwf k v hk

end User
