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

mutual
private def sameJsonBool : Json → Json → Bool
  | .null, .null => true
  | .num ⟨m, e⟩, .num ⟨n, f⟩ => m == n && e == f
  | .bool b, .bool c => b == c
  | .str s, .str t => s == t
  | .arr ⟨xs⟩, .arr ⟨ys⟩ => sameListBool xs ys
  | .obj ⟨⟨x⟩⟩, .obj ⟨⟨y⟩⟩ => sameTreeBool x y
  | _, _ => false

private def sameListBool : List Json → List Json → Bool
  | [], [] => true
  | x :: xs, y :: ys => sameJsonBool x y && sameListBool xs ys
  | _, _ => false

private def sameTreeBool : Tree → Tree → Bool
  | .leaf, .leaf => true
  | .inner n k v l r, .inner m j w a b =>
    n == m && k == j && sameJsonBool v w && sameTreeBool l a && sameTreeBool r b
  | _, _ => false
end

mutual
private theorem sameJsonBool_eq : ∀ {a b : Json}, sameJsonBool a b = true → a = b
  | .null, .null, _ => rfl
  | .num ⟨m, e⟩, .num ⟨n, f⟩, h => by
    simp only [sameJsonBool, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | .bool b, .bool c, h => by
    simp only [sameJsonBool, beq_iff_eq] at h
    exact congrArg Json.bool h
  | .str s, .str t, h => by
    simp only [sameJsonBool, beq_iff_eq] at h
    exact congrArg Json.str h
  | .arr ⟨xs⟩, .arr ⟨ys⟩, h => by
    simp only [sameJsonBool] at h
    cases sameListBool_eq h
    rfl
  | .obj ⟨⟨x⟩⟩, .obj ⟨⟨y⟩⟩, h => by
    simp only [sameJsonBool] at h
    cases sameTreeBool_eq h
    rfl

private theorem sameListBool_eq : ∀ {a b : List Json}, sameListBool a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [sameListBool, Bool.and_eq_true] at h
    rw [sameJsonBool_eq h.1, sameListBool_eq h.2]

private theorem sameTreeBool_eq : ∀ {a b : Tree}, sameTreeBool a b = true → a = b
  | .leaf, .leaf, _ => rfl
  | .inner n k v l r, .inner m j w a b, h => by
    simp only [sameTreeBool, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨rfl, rfl⟩, hv⟩, hl⟩, hr⟩
    rw [sameJsonBool_eq hv, sameTreeBool_eq hl, sameTreeBool_eq hr]
end

private def interleave {α : Type} : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x :: y :: interleave xs ys

private def interleaveTR {α : Type} : List α → List α → List α → List α
  | [], ys, acc => acc.reverseAux ys
  | xs, [], acc => acc.reverseAux xs
  | x :: xs, y :: ys, acc => interleaveTR xs ys (y :: x :: acc)

private theorem interleaveTR_eq {α : Type} :
    ∀ (xs ys acc : List α), interleaveTR xs ys acc = acc.reverse ++ interleave xs ys
  | [], ys, acc => by simp [interleaveTR, interleave, List.reverseAux_eq]
  | x :: xs, [], acc => by simp [interleaveTR, interleave, List.reverseAux_eq]
  | x :: xs, y :: ys, acc => by
    rw [interleaveTR, interleaveTR_eq xs ys]
    simp [interleave, List.append_assoc]

private def interleaveImpl {α : Type} (xs ys : List α) : List α :=
  interleaveTR xs ys []

@[csimp] private theorem interleave_eq_impl : @interleave = @interleaveImpl := by
  funext α xs ys
  simp [interleaveImpl, interleaveTR_eq]

-- Replaying sorted keys can change the tree. Insert the root first, then
-- alternate between the subtrees to keep the prefixes balanced. Correctness
-- never depends on a particular balancing algorithm: sameJsonBool checks the result.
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

mutual
private def candidateImpl : Json → VJson
  | .null => .null
  | .bool b => .bool b
  | .num n => .ofNumber n
  | .str s => .str s
  | .arr ⟨xs⟩ => .arr (candidateListTR xs [])
  | .obj ⟨⟨t⟩⟩ => .obj (candidateEntriesImpl t)

private def candidateListTR : List Json → List VJson → List VJson
  | [], acc => acc.reverse
  | x :: xs, acc => candidateListTR xs (candidateImpl x :: acc)

private def candidateEntriesImpl : Tree → List (String × VJson)
  | .leaf => []
  | .inner _ k v l r =>
    (k, candidateImpl v) :: interleave (candidateEntriesImpl l) (candidateEntriesImpl r)
end

mutual
private theorem candidateImpl_eq : ∀ (j : Json), candidateImpl j = candidate j
  | .null | .bool _ | .num _ | .str _ => rfl
  | .arr ⟨xs⟩ => by simp [candidateImpl, candidate, candidateListTR_eq xs []]
  | .obj ⟨⟨t⟩⟩ => by simp [candidateImpl, candidate, candidateEntriesImpl_eq t]

private theorem candidateListTR_eq :
    ∀ (xs : List Json) (acc : List VJson),
      candidateListTR xs acc = acc.reverse ++ candidateList xs
  | [], acc => by simp [candidateListTR, candidateList]
  | x :: xs, acc => by
    rw [candidateListTR, candidateListTR_eq xs, candidateImpl_eq x]
    simp [candidateList, List.append_assoc]

private theorem candidateEntriesImpl_eq :
    ∀ (t : Tree), candidateEntriesImpl t = candidateEntries t
  | .leaf => rfl
  | .inner _ k v l r => by
    simp [candidateEntriesImpl, candidateEntries, candidateImpl_eq v,
      candidateEntriesImpl_eq l, candidateEntriesImpl_eq r]
end

private def candidateListImpl (xs : List Json) : List VJson :=
  candidateListTR xs []

@[csimp] private theorem candidate_eq_impl : @candidate = @candidateImpl := by
  funext j
  exact (candidateImpl_eq j).symm

@[csimp] private theorem candidateList_eq_impl : @candidateList = @candidateListImpl := by
  funext xs
  simp [candidateListImpl, candidateListTR_eq]

/-- A supported representation with the exact same JSON value. Returns none
if a string or key is unsupported or the object structure cannot be reproduced. -/
def ofJson? (j : Json) : Option { v : VJson // v.Supported ∧ v.toJson = j } :=
  let v := candidate j
  if h : v.isSupported then
    if he : sameJsonBool v.toJson j then
      some ⟨v, (VJson.isSupported_iff v).mp h, sameJsonBool_eq he⟩
    else none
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
