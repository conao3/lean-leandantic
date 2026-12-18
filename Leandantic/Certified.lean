import Leandantic.TypeAdapter

/-!
# Checked serialization for the verified parser

Convert a runtime JSON value to the verified AST and check the representation
before printing. Successful conversion carries a proof of exact JSON equality,
so no model-specific AST, equality instance, or parser hypothesis is needed.
-/

namespace Leandantic.VerifiedJson
open Lean

mutual
theorem VJson.isSupported_iff (v : VJson) : v.isSupported = true ↔ v.Supported := by
  cases v with
  | null | bool _ | nat _ | neg _ | decimal _ _ => exact iff_of_true rfl trivial
  | str s => exact isSafeString_iff s
  | arr xs => exact VJson.isSupportedList_iff xs
  | obj xs => exact VJson.isSupportedEntries_iff xs

theorem VJson.isSupportedList_iff (xs : List VJson) :
    VJson.isSupported.isSupportedList xs = true ↔ VJson.Supported.supportedList xs := by
  cases xs with
  | nil => exact iff_of_true rfl trivial
  | cons x xs =>
    simp only [VJson.isSupported.isSupportedList, VJson.Supported.supportedList,
      Bool.and_eq_true, VJson.isSupported_iff x, VJson.isSupportedList_iff xs]

theorem VJson.isSupportedEntries_iff (xs : List (String × VJson)) :
    VJson.isSupported.isSupportedEntries xs = true ↔ VJson.Supported.supportedEntries xs := by
  cases xs with
  | nil => exact iff_of_true rfl trivial
  | cons p xs =>
    cases p with
    | mk k v =>
      simp only [VJson.isSupported.isSupportedEntries, VJson.Supported.supportedEntries,
        Bool.and_eq_true, isSafeString_iff k, VJson.isSupported_iff v,
        VJson.isSupportedEntries_iff xs, and_assoc]
end

-- Json's BEq compares object bindings, but a custom codec can observe the
-- underlying tree. Check structural equality, including the cached sizes.
private abbrev Tree := Std.DTreeMap.Internal.Impl String (fun _ => Json)
private abbrev Evidence {α : Type} (a b : α) := Option (PLift (a = b))
mutual
private def sameJson : (a b : Json) → Evidence a b
  | .null, .null => some ⟨rfl⟩
  | .num ⟨m, e⟩, .num ⟨n, f⟩ =>
    if hm : m = n then
      if he : e = f then some ⟨by cases hm; cases he; rfl⟩ else none
    else none
  | .bool b, .bool c => if h : b = c then some ⟨congrArg Json.bool h⟩ else none
  | .str s, .str t => if h : s = t then some ⟨congrArg Json.str h⟩ else none
  | .arr ⟨xs⟩, .arr ⟨ys⟩ => do
    let ⟨h⟩ ← sameList xs ys
    return ⟨by cases h; rfl⟩
  | .obj ⟨⟨x⟩⟩, .obj ⟨⟨y⟩⟩ => do
    let ⟨h⟩ ← sameTree x y
    return ⟨by cases h; rfl⟩
  | _, _ => none
private def sameList : (a b : List Json) → Evidence a b
  | [], [] => some ⟨rfl⟩
  | x :: xs, y :: ys => do
    let ⟨h⟩ ← sameJson x y
    let ⟨t⟩ ← sameList xs ys
    return ⟨by cases h; cases t; rfl⟩
  | _, _ => none
private def sameTree : (a b : Tree) → Evidence a b
  | .leaf, .leaf => some ⟨rfl⟩
  | .inner n k v l r, .inner m j w a b =>
    if hn : n = m then
      if hk : k = j then do
        let ⟨hv⟩ ← sameJson v w
        let ⟨hl⟩ ← sameTree l a
        let ⟨hr⟩ ← sameTree r b
        return ⟨by cases hn; cases hk; cases hv; cases hl; cases hr; rfl⟩
      else none
    else none
  | _, _ => none
end

private def interleave {α : Type} : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x :: y :: interleave xs ys

-- Replaying sorted keys can change the tree. Insert the root first, then
-- alternate between the subtrees to keep the prefixes balanced. Correctness
-- never depends on a particular balancing algorithm: sameJson checks the result.
mutual
private def candidate : Json → VJson
  | .null => .null
  | .bool b => .bool b
  | .num n => .ofNumber n
  | .str s => .str s
  | .arr ⟨xs⟩ => .arr (candidateList xs)
  | .obj ⟨⟨t⟩⟩ => .obj (candidateEntries t)
private def candidateList : List Json → List VJson
  | [] => []
  | x :: xs => candidate x :: candidateList xs
private def candidateEntries : Tree → List (String × VJson)
  | .leaf => []
  | .inner _ k v l r => (k, candidate v) :: interleave (candidateEntries l) (candidateEntries r)
end

/-- A supported representation with the exact same JSON value. Returns none
if a string or key is unsupported or the object structure cannot be reproduced. -/
def ofJson? (j : Json) : Option { v : VJson // v.Supported ∧ v.toJson = j } := do
  let v := candidate j
  if h : v.isSupported then
    let ⟨he⟩ ← sameJson v.toJson j
    return ⟨v, (VJson.isSupported_iff v).mp h, he⟩
  else none

/-- Compact JSON text for the verified parser. Object key order is unspecified. -/
def dump? (j : Json) : Option String := (ofJson? j).map fun v => print v.val

theorem parseJson_dump {j : Json} {s : String} (h : dump? j = some s) :
    parseJson s = some j := by
  obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [parseJson_print v.val v.property.1, v.property.2]

end Leandantic.VerifiedJson

namespace Leandantic
variable {α : Type}

namespace Model
variable [Model α]

/-- Serialize via the verified subset. As with dumpJsonValue, runtime model
checks are applied on validation, not on serialization. -/
def dumpVerified? (v : α) : Option String := VerifiedJson.dump? (dumpJsonValue v)

/-- Lift a conditional model's generated value-level round trip to text. -/
theorem validateVerified_dumpVerified_of_valid (v : α)
    (hv : validate (dumpJsonValue v) = .ok v)
    {s : String} (h : dumpVerified? v = some s) :
    VerifiedJson.validateVerified s = .ok v := by
  rw [VerifiedJson.validateVerified, VerifiedJson.parseJson_dump h]
  exact hv

/-- Successful verified serialization round-trips any lawful model. -/
theorem validateVerified_dumpVerified [LawfulModel α] (v : α)
    {s : String} (h : dumpVerified? v = some s) :
    VerifiedJson.validateVerified s = .ok v :=
  validateVerified_dumpVerified_of_valid v (validate_dumpJsonValue v) h

end Model

namespace TypeAdapter

/-- Serialize a top-level value via the verified subset. -/
def dumpVerified? (a : TypeAdapter α) (v : α) : Option String :=
  VerifiedJson.dump? (a.dumpJsonValue v)

/-- Valid values round-trip in both strict and lax modes. -/
theorem validateVerified_dumpVerified_of_valid (a : TypeAdapter α) [Codec.On a.codec]
    (v : α) (hv : a.codec.Valid v) {s : String} (h : a.dumpVerified? v = some s) :
    a.validateVerified s = .ok v := by
  rw [validateVerified, VerifiedJson.parseJson_dump h]
  exact a.validate_dumpJsonValue_of_valid v hv

theorem validateVerified_dumpVerified (a : TypeAdapter α)
    [Codec.Lawful a.codec] [Codec.LawfulStrict a.codec]
    (v : α) {s : String} (h : a.dumpVerified? v = some s) :
    a.validateVerified s = .ok v := by
  rw [validateVerified, VerifiedJson.parseJson_dump h]
  exact a.validate_dumpJsonValue v

end TypeAdapter
end Leandantic
