import Leandantic.Conditional

namespace Leandantic
open Lean

/-- A JSON string-keyed map has canonical ascending keys (no duplicates).
Representing it by sorted entries makes round trips structural, not just extensional. -/
abbrev StringMap (α : Type) := {xs : List (String × α) // xs.Pairwise (fun a b => a.1 < b.1)}

private theorem lt_of_compare_eq_lt {a b : String} (h : compare a b = Ordering.lt) : a < b := by
  rw [Std.LawfulOrderLT.lt_iff]
  exact ⟨(Std.LawfulOrderOrd.isLE_compare a b).mp (by simp [h]),
    (Std.LawfulOrderOrd.isGE_compare_eq_false).mp (by simp [h])⟩

namespace Codec
private theorem toList_of_sorted (xs : List (String × α)) (h : xs.Pairwise (fun a b => a.1 < b.1)) :
    (Std.TreeMap.Raw.ofList xs compare).toList = xs := by
  let t := Std.TreeMap.Raw.ofList xs compare
  have wf : t.WF := Std.TreeMap.Raw.WF.ofList
  have ord : t.toList.Pairwise (fun a b => a.1 < b.1) :=
    (Std.TreeMap.Raw.ordered_keys_toList wf).imp (fun v => lt_of_compare_eq_lt v)
  have distinct : xs.Pairwise (fun a b => compare a.1 b.1 ≠ .eq) := h.imp fun lt eq =>
    (Std.ne_of_lt lt) (Std.LawfulEqCmp.compare_eq_iff_eq.mp eq)
  have get (k : String) (v : α) (hm : (k,v) ∈ xs) : t[k]? = some v :=
    Std.TreeMap.Raw.getElem?_ofList_of_mem Std.ReflCmp.compare_self distinct hm
  apply List.Perm.eq_of_pairwise (le := fun a b : String × α => a.1 < b.1)
    (fun _ _ _ _ ab ba => False.elim (Std.not_gt_of_lt ab ba)) ord h
  apply (List.perm_ext_iff_of_nodup (ord.imp (fun lt eq => (Std.ne_of_lt lt) (congrArg Prod.fst eq)))
    (h.imp (fun lt eq => (Std.ne_of_lt lt) (congrArg Prod.fst eq)))).mpr
  rintro ⟨k,v⟩
  rw [Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some wf]
  constructor
  · intro hv
    by_cases hk : k ∈ xs.map Prod.fst
    · obtain ⟨⟨k',v'⟩,hm,hk'⟩ := List.mem_map.mp hk
      cases hk'
      have he := (Option.some.inj ((get k' v' hm).symm.trans hv))
      simpa [← he] using hm
    · have hn : t[k]? = none := Std.TreeMap.Raw.getElem?_ofList_of_contains_eq_false (by simpa using hk)
      simp [hn] at hv
  · exact get k v

private def decodeEntries (c : Codec α) (p : Path) : List (String × Json) → Validated (List (String × α))
  | [] => .ok []
  | (k, j) :: xs => Validated.map2 (fun a rest => (k,a) :: rest)
      (c.decode (p.push (.key k)) j) (decodeEntries c p xs)

-- The compiler uses the tail-recursive traversal; the original decoder is the specification.
private def decodeEntriesTR (c : Codec α) (p : Path) :
    List (String × Json) → Validated (Array (String × α)) → Validated (List (String × α))
  | [], .ok vs => .ok vs.toList
  | [], .err es => .err es
  | (k,j) :: xs, acc =>
    decodeEntriesTR c p xs (stepAcc acc ((c.decode (p.push (.key k)) j).map (k, ·)))

private theorem decodeEntriesTR_eq (c : Codec α) (p : Path) :
    ∀ (xs : List (String × Json)) (acc : Validated (Array (String × α))),
      decodeEntriesTR c p xs acc = finishAcc acc (decodeEntries c p xs)
  | [], acc => by cases acc <;> simp [decodeEntriesTR, decodeEntries, finishAcc]
  | (k,j) :: xs, acc => by
    rw [decodeEntriesTR, decodeEntriesTR_eq c p xs]
    simp only [decodeEntries]
    generalize c.decode (p.push (.key k)) j = d
    generalize decodeEntries c p xs = r
    cases acc <;> cases d <;> cases r <;>
      simp [stepAcc, finishAcc, Validated.map2, Validated.map, Validated.seq, Array.append_assoc]

private def decodeEntriesImpl (c : Codec α) (p : Path) (xs : List (String × Json)) :=
  decodeEntriesTR c p xs (.ok #[])

@[csimp] theorem decodeEntries_eq_impl : @decodeEntries = @decodeEntriesImpl := by
  funext α c p xs
  rw [decodeEntriesImpl, decodeEntriesTR_eq]
  generalize decodeEntries c p xs = r
  cases r <;> simp [finishAcc]

-- Check only neighbouring keys; transitivity supplies the erased Pairwise proof.
private def orderedFrom (prev : String) : List (String × α) → Bool
  | [] => true
  | (k,_) :: rest => if prev < k then orderedFrom k rest else false

private def ordered : List (String × α) → Bool
  | [] => true
  | (k,_) :: rest => orderedFrom k rest

private theorem ordered_iff (xs : List (String × α)) :
    ordered xs = true ↔ xs.Pairwise (fun a b => a.1 < b.1) := by
  induction xs with
  | nil => simp [ordered]
  | cons x xs ih =>
    cases xs with
    | nil => simp [ordered, orderedFrom]
    | cons y ys =>
      change (if x.1 < y.1 then orderedFrom y.1 ys else false) = true ↔ _
      change orderedFrom y.1 ys = true ↔ _ at ih
      have hif : (if x.1 < y.1 then orderedFrom y.1 ys else false) = true ↔
          x.1 < y.1 ∧ orderedFrom y.1 ys = true := by
        by_cases h : x.1 < y.1 <;> simp [h]
      rw [hif, ih]
      constructor
      · rintro ⟨hxy, tail⟩
        apply List.pairwise_cons.mpr
        refine ⟨?_, tail⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact Std.lt_trans hxy (List.rel_of_pairwise_cons tail hz)
      · intro hfull
        obtain ⟨h, tail⟩ := List.pairwise_cons.mp hfull
        exact ⟨h _ (by simp), tail⟩

private def decodeMap (c : Codec α) (p : Path) (j : Json) : Validated (StringMap α) :=
  match j with
  | .obj t => match decodeEntries c p t.toList with
    | .err es => .err es
    | .ok xs => if h : ordered xs = true then .ok ⟨xs,(ordered_iff xs).mp h⟩
      else .fail p .mapOrder "Input should be an object with distinct keys in ascending order"
  | _ => .fail p .mapType "Input should be a valid object" j

/-- Decode every object value with its wire key appended to the error path. -/
def stringMap (c : Codec α) : Codec (StringMap α) where
  decode := decodeMap c
  decodeStrict := decodeMap c.strict
  encode xs := Json.mkObj (xs.val.map fun x => (x.1,c.encode x.2))
  jsonSchema := Json.mkObj [("type", "object"), ("additionalProperties", c.jsonSchema)]

private theorem map_roundTrip (c : Codec α) (xs : StringMap α) (p : Path)
    (hr : ∀ x ∈ xs.val, ∀ q, c.decode q (c.encode x.2) = .ok x.2) :
    decodeMap c p ((stringMap c).encode xs) = .ok xs := by
  obtain ⟨xs, h⟩ := xs
  have aux (l : List (String × α)) :
      (∀ x ∈ l, ∀ q, c.decode q (c.encode x.2) = .ok x.2) →
      decodeEntries c p (l.map fun x => (x.1,c.encode x.2)) = .ok l := by
    induction l with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hl
      obtain ⟨k,a⟩ := x
      have hd := hl (k,a) (by simp) (p.push (.key k))
      have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      simp [decodeEntries, hd, ht, Validated.map2, Validated.map, Validated.seq]
  simp only [stringMap, decodeMap, Json.mkObj]
  rw [toList_of_sorted (xs.map fun x => (x.1,c.encode x.2)) (List.pairwise_map.mpr h), aux xs hr]
  simp [(ordered_iff xs).mpr h]

instance {c : Codec α} [Lawful c] : Lawful (stringMap c) :=
  ⟨fun xs p => map_roundTrip c xs p (fun x _ => Lawful.roundTrip x.2)⟩
instance {c : Codec α} [LawfulStrict c] : LawfulStrict (stringMap c) :=
  ⟨fun xs p => map_roundTrip c.strict xs p (fun x _ => LawfulStrict.roundTripStrict (c := c) x.2)⟩
instance {c : Codec α} [On c] : On (stringMap c) where
  Valid xs := ∀ kv ∈ xs.val, c.Valid kv.2
  lax xs h p := map_roundTrip c xs p (fun kv hm => On.lax kv.2 (h kv hm))
  strict xs h p := map_roundTrip c.strict xs p (fun kv hm => On.strict kv.2 (h kv hm))

instance {c : Codec α} : NonNull (stringMap c) := ⟨fun _ h => Json.noConfusion h⟩
end Codec

namespace StringMap

/-- The map without entries, also written `∅` or `{}`. -/
def empty : StringMap α := ⟨[], .nil⟩

instance : EmptyCollection (StringMap α) := ⟨empty⟩

/-- Build a map from entries in any order. The last entry of a repeated key wins. -/
def ofList (xs : List (String × α)) : StringMap α :=
  ⟨(Std.TreeMap.Raw.ofList xs compare).toList, by
    have wf : (Std.TreeMap.Raw.ofList xs compare).WF := Std.TreeMap.Raw.WF.ofList
    exact (Std.TreeMap.Raw.ordered_keys_toList wf).imp fun h => lt_of_compare_eq_lt h⟩

/-- The value stored under a key, found by a linear scan. -/
def get? (m : StringMap α) (k : String) : Option α := m.val.lookup k

/-- Number of entries. -/
def size (m : StringMap α) : Nat := m.val.length

/-- Keys in ascending order. -/
def keys (m : StringMap α) : List String := m.val.map Prod.fst

/-- Values in ascending key order. -/
def values (m : StringMap α) : List α := m.val.map Prod.snd

/-- Lookup returns exactly the stored entries. -/
theorem get?_eq_some_iff (m : StringMap α) (k : String) (v : α) :
    m.get? k = some v ↔ (k, v) ∈ m.val := by
  obtain ⟨xs, h⟩ := m
  simp only [get?]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    have ⟨head, tail⟩ := List.pairwise_cons.mp h
    by_cases hk : k = a
    · subst hk
      have hn : (k, v) ∉ xs := fun hm => Std.lt_irrefl (head (k, v) hm)
      simp [List.lookup, hn, eq_comm]
    · simp [List.lookup, beq_false_of_ne hk, hk, ih tail]

/-- Rebuilding a map from its own entries changes nothing. -/
theorem ofList_val (m : StringMap α) : ofList m.val = m :=
  Subtype.ext (Codec.toList_of_sorted m.val m.property)

end StringMap
end Leandantic
