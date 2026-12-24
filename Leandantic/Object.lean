import Leandantic.Codec

/-!
# Object schemas

`ObjCodec σ α` describes a set of object fields: it validates fields into an `α`
and dumps an `σ` back into key/value pairs. It is an `Applicative` in `α`, so a
model is written once, field by field:

```
(fun name age admin => ...) <$> field "name" Codec.string (·.name)
                            <*> field "age" (Codec.nat.atLeast 18) (·.ageField)
                            <*> fieldD "admin" Codec.bool false (·.admin)
```

The decoder only sees a `Lookup` (key ↦ value), so keys that the schema does
not mention can never influence the field decoding (`Local`), and the encoder emits
exactly the schema keys (`encode_keys`): unknown keys are stripped on dump.

Models may optionally forbid extra keys (`ObjCodec.forbidExtra`, checked at the
`Model.decodeAt` layer) and attach reusable cross-field validators (`ModelCheck`,
`ObjCodec.withCheck`, `ObjCodec.refine`).
-/

namespace Leandantic
open Lean

/-- Read access to the fields of a JSON object. -/
abbrev Lookup := String → Option Json

/-- Policy for keys present in a JSON object that are not declared by the model. -/
inductive ExtraPolicy where
  /-- Ignore unknown keys on input (and strip them on dump). Default. -/
  | ignore
  /-- Reject every unknown key with `ErrorCode.extraForbidden`. -/
  | forbid
  deriving DecidableEq, Repr, Inhabited

/-- A reusable cross-field validation rule on a decoded value `α`.
Returns `#[]` when valid, or one or more `ErrorDetail`s anchored at `p`. -/
structure ModelCheck (α : Type) where
  check : Path → α → Array ErrorDetail

namespace ModelCheck

/-- A check that always succeeds. -/
def empty : ModelCheck α := ⟨fun _ _ => #[]⟩

/-- Turn a decidable predicate on `α` into a reusable `ModelCheck α`. -/
def ofPred (P : α → Prop) [DecidablePred P] (code : ErrorCode) (msg : α → String)
    (relLoc : Path := #[]) : ModelCheck α where
  check p a :=
    if P a then #[]
    else #[{ loc := p ++ relLoc, code, msg := msg a }]

/-- Combine two checks, accumulating errors from both. -/
def and (c1 c2 : ModelCheck α) : ModelCheck α where
  check p a := c1.check p a ++ c2.check p a

/-- Combine a list of checks in order, accumulating every failure. -/
def all (cs : List (ModelCheck α)) : ModelCheck α :=
  cs.foldl and empty

/-- `a` passes `chk` at every path. -/
def Passes (chk : ModelCheck α) (a : α) : Prop :=
  ∀ p : Path, chk.check p a = #[]

/-- Predicate checks have the same truth value at every error location. -/
theorem check_ofPred_iff {P : α → Prop} [DecidablePred P] {code : ErrorCode}
    {msg : α → String} {relLoc p : Path} {a : α} :
    (ofPred P code msg relLoc).check p a = #[] ↔ P a := by
  by_cases h : P a <;> simp [ofPred, h]

theorem passes_ofPred_iff {P : α → Prop} [DecidablePred P] {code : ErrorCode}
    {msg : α → String} {relLoc : Path} {a : α} :
    (ofPred P code msg relLoc).Passes a ↔ P a := by
  constructor
  · intro h
    have h0 := h #[]
    simp only [ofPred] at h0
    by_cases hp : P a
    · exact hp
    · simp [hp] at h0
  · intro hp p
    simp [ofPred, hp]

theorem passes_and_iff {c1 c2 : ModelCheck α} {a : α} :
    (c1.and c2).Passes a ↔ c1.Passes a ∧ c2.Passes a := by
  constructor
  · intro h
    refine ⟨fun p => ?_, fun p => ?_⟩
    · have hp := h p
      simp only [and, Array.append_eq_empty_iff] at hp
      exact hp.1
    · have hp := h p
      simp only [and, Array.append_eq_empty_iff] at hp
      exact hp.2
  · rintro ⟨h1, h2⟩ p
    simp [and, h1 p, h2 p]

private theorem passes_fold_iff (cs : List (ModelCheck α)) (acc : ModelCheck α) (a : α) :
    (cs.foldl and acc).Passes a ↔ acc.Passes a ∧ ∀ c ∈ cs, c.Passes a := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih => simp [List.foldl, ih, passes_and_iff, and_assoc]

/-- All component checks must pass, independent of error location. -/
theorem passes_all_iff (cs : List (ModelCheck α)) (a : α) :
    (all cs).Passes a ↔ ∀ c ∈ cs, c.Passes a := by
  rw [all, passes_fold_iff]
  simp [Passes, empty]

theorem passes_empty (a : α) : (empty : ModelCheck α).Passes a :=
  fun _ => rfl

end ModelCheck

structure ObjCodec (σ α : Type) where
  /-- The JSON wire keys this schema reads and writes, in declaration order. -/
  keys : List String
  decode : Path → Lookup → Validated α
  encode : σ → List (String × Json)
  /-- Dumping emits exactly the declared keys (so unknown input keys are stripped). -/
  encode_keys : ∀ s, (encode s).map Prod.fst = keys
  /-- Strict field decoder (propagated through nested `Codec.model` values). -/
  decodeStrict : Path → Lookup → Validated α := decode
  /-- Policy for unknown keys on input (`ignore` by default). -/
  extra : ExtraPolicy := .ignore
  /-- JSON Schema property entries `(wireKey, schema)` in declaration order. -/
  schemaProps : List (String × Json) := []
  /-- Required JSON wire keys for JSON Schema generation. -/
  requiredKeys : List String := []

namespace ObjCodec

protected def pure (a : α) : ObjCodec σ α where
  keys := []
  decode _ _ := .ok a
  decodeStrict _ _ := .ok a
  encode _ := []
  encode_keys _ := rfl

protected def map (g : α → β) (oc : ObjCodec σ α) : ObjCodec σ β where
  keys := oc.keys
  decode p l := (oc.decode p l).map g
  decodeStrict p l := (oc.decodeStrict p l).map g
  encode := oc.encode
  encode_keys := oc.encode_keys
  extra := oc.extra
  schemaProps := oc.schemaProps
  requiredKeys := oc.requiredKeys

protected def seq (f : ObjCodec σ (α → β)) (x : ObjCodec σ α) : ObjCodec σ β where
  keys := f.keys ++ x.keys
  decode p l := (f.decode p l).seq (x.decode p l)
  decodeStrict p l := (f.decodeStrict p l).seq (x.decodeStrict p l)
  encode s := f.encode s ++ x.encode s
  encode_keys s := by simp only [List.map_append, f.encode_keys, x.encode_keys]
  extra := match f.extra, x.extra with
    | .forbid, _ => .forbid
    | _, .forbid => .forbid
    | .ignore, .ignore => .ignore
  schemaProps := f.schemaProps ++ x.schemaProps
  requiredKeys := f.requiredKeys ++ x.requiredKeys

instance : Applicative (ObjCodec σ) where
  pure := ObjCodec.pure
  map := ObjCodec.map
  seq f x := ObjCodec.seq f (x ())

/-- Opt in to rejecting unknown JSON object keys with `extra_forbidden`. -/
def forbidExtra (oc : ObjCodec σ α) : ObjCodec σ α :=
  { oc with extra := .forbid }

/-- Change the encoded input type via `f : σ' → σ`. -/
def contramap (f : σ' → σ) (oc : ObjCodec σ α) : ObjCodec σ' α where
  keys := oc.keys
  decode := oc.decode
  decodeStrict := oc.decodeStrict
  encode s := oc.encode (f s)
  encode_keys s := oc.encode_keys (f s)
  extra := oc.extra
  schemaProps := oc.schemaProps
  requiredKeys := oc.requiredKeys

/-- Attach a runtime cross-field validator `chk : ModelCheck α`.
If field decoding succeeds with `a`, `chk.check p a` runs and any failures are
reported together. Note the proof boundary: because `chk` is not reflected in
the type `α`, round-trip holds conditionally for values satisfying `chk.Passes`,
while soundness (`decode = .ok a → chk.check p a = #[]`) holds unconditionally. -/
def withCheck (oc : ObjCodec σ α) (chk : ModelCheck α) : ObjCodec σ α where
  keys := oc.keys
  decode p l :=
    match oc.decode p l with
    | .ok a =>
      let es := chk.check p a
      if es.isEmpty then .ok a else .err es
    | .err e => .err e
  decodeStrict p l :=
    match oc.decodeStrict p l with
    | .ok a =>
      let es := chk.check p a
      if es.isEmpty then .ok a else .err es
    | .err e => .err e
  encode := oc.encode
  encode_keys := oc.encode_keys
  extra := oc.extra
  schemaProps := oc.schemaProps
  requiredKeys := oc.requiredKeys

/-- Attach a proof-carrying cross-field refinement `P : α → Prop`, producing
`{a // P a}`. Because every value of `{a // P a}` carries a proof of `P`,
unconditional `RoundTrip` holds when paired with `contramap Subtype.val`. -/
def refine (oc : ObjCodec σ α) (P : α → Prop) [DecidablePred P] (code : ErrorCode := .valueError)
    (msg : α → String) (relLoc : Path := #[]) : ObjCodec σ {a // P a} where
  keys := oc.keys
  decode p l :=
    match oc.decode p l with
    | .ok a => if h : P a then .ok ⟨a, h⟩ else .fail (p ++ relLoc) code (msg a)
    | .err e => .err e
  decodeStrict p l :=
    match oc.decodeStrict p l with
    | .ok a => if h : P a then .ok ⟨a, h⟩ else .fail (p ++ relLoc) code (msg a)
    | .err e => .err e
  encode := oc.encode
  encode_keys := oc.encode_keys
  extra := oc.extra
  schemaProps := oc.schemaProps
  requiredKeys := oc.requiredKeys

end ObjCodec

/-- A required field (the wire key may be a JSON alias different from the Lean field name). -/
def field (key : String) (c : Codec β) (get : σ → β) : ObjCodec σ β where
  keys := [key]
  decode p l := match l key with
    | some j => c.decode (p.push (.key key)) j
    | none => .fail (p.push (.key key)) .missing "Field required"
  decodeStrict p l := match l key with
    | some j => c.decodeStrict (p.push (.key key)) j
    | none => .fail (p.push (.key key)) .missing "Field required"
  encode s := [(key, c.encode (get s))]
  encode_keys _ := rfl
  schemaProps := [(key, c.jsonSchema)]
  requiredKeys := [key]

/-- A field with a default used when the key is absent. -/
def fieldD (key : String) (c : Codec β) (default : β) (get : σ → β) : ObjCodec σ β where
  keys := [key]
  decode p l := match l key with
    | some j => c.decode (p.push (.key key)) j
    | none => .ok default
  decodeStrict p l := match l key with
    | some j => c.decodeStrict (p.push (.key key)) j
    | none => .ok default
  encode s := [(key, c.encode (get s))]
  encode_keys _ := rfl
  schemaProps := [(key, JsonSchema.withDefault (c.encode default) c.jsonSchema)]
  requiredKeys := []

/-- Validate the encoded default when its wire key is absent. This is used by
the DSL, so a default cannot bypass nested runtime validation. -/
def fieldDValidated (key : String) (c : Codec β) (default : β) (get : σ → β) : ObjCodec σ β :=
  let base := fieldD key c default get
  { base with
    decode p l := c.decode (p.push (.key key)) ((l key).getD (c.encode default))
    decodeStrict p l := c.decodeStrict (p.push (.key key)) ((l key).getD (c.encode default)) }

/-- An optional field: absent or `null` both mean `none`. -/
abbrev optField (key : String) (c : Codec β) (get : σ → Option β) : ObjCodec σ (Option β) :=
  fieldD key (Codec.option c) none get

namespace ObjCodec

/-! ## Laws -/

/-- Decoding any lookup that contains the dumped pairs of `s` yields `f s`. -/
def RoundTrip (oc : ObjCodec σ α) (f : σ → α) : Prop :=
  ∀ (s : σ) (p : Path) (look : Lookup),
    (∀ kv ∈ oc.encode s, look kv.1 = some kv.2) → oc.decode p look = .ok (f s)

/-- Strict decoding of any lookup that contains the dumped pairs of `s` yields `f s`. -/
def RoundTripStrict (oc : ObjCodec σ α) (f : σ → α) : Prop :=
  ∀ (s : σ) (p : Path) (look : Lookup),
    (∀ kv ∈ oc.encode s, look kv.1 = some kv.2) → oc.decodeStrict p look = .ok (f s)

/-- Conditional round-trip law for models carrying runtime cross-field checks `P`. -/
def RoundTripWhen (oc : ObjCodec σ α) (P : σ → Prop) (f : σ → α) : Prop :=
  ∀ (s : σ) (p : Path) (look : Lookup),
    P s → (∀ kv ∈ oc.encode s, look kv.1 = some kv.2) → oc.decode p look = .ok (f s)

/-- Decoding only depends on the declared keys: unknown keys are ignored by `decode`. -/
def Local (oc : ObjCodec σ α) : Prop :=
  ∀ (p : Path) (l l' : Lookup), (∀ k ∈ oc.keys, l k = l' k) → oc.decode p l = oc.decode p l'

namespace RoundTrip

theorem ofEq {oc : ObjCodec σ σ} {f : σ → σ} (h : RoundTrip oc f) (heq : ∀ s, f s = s) :
    RoundTrip oc id := by
  intro s p look hl
  rw [h s p look hl, heq s]; rfl

theorem pure' (a : α) : RoundTrip (Pure.pure a : ObjCodec σ α) (fun _ => a) :=
  fun _ _ _ _ => rfl

theorem map' {oc : ObjCodec σ α} {f : σ → α} (g : α → β) (h : RoundTrip oc f) :
    RoundTrip (g <$> oc) (fun s => g (f s)) := by
  intro s p look hl
  show (oc.decode p look).map g = _
  rw [h s p look hl]; rfl

theorem seq' {fa : ObjCodec σ (α → β)} {ox : ObjCodec σ α} {ff : σ → α → β} {fx : σ → α}
    (hf : RoundTrip fa ff) (hx : RoundTrip ox fx) :
    RoundTrip (fa <*> ox) (fun s => ff s (fx s)) := by
  intro s p look hl
  show (fa.decode p look).seq (ox.decode p look) = _
  rw [hf s p look (fun kv h => hl kv (List.mem_append_left _ h)),
      hx s p look (fun kv h => hl kv (List.mem_append_right _ h))]
  rfl

theorem field' (key : String) (c : Codec β) [Codec.Lawful c] (get : σ → β) :
    RoundTrip (field key c get) get := by
  intro s p look hl
  have hk : look key = some (c.encode (get s)) := hl _ (List.mem_singleton.mpr rfl)
  simp only [field, hk, Codec.Lawful.roundTrip]

theorem fieldD' (key : String) (c : Codec β) [Codec.Lawful c] (d : β) (get : σ → β) :
    RoundTrip (fieldD key c d get) get := by
  intro s p look hl
  have hk : look key = some (c.encode (get s)) := hl _ (List.mem_singleton.mpr rfl)
  simp only [fieldD, hk, Codec.Lawful.roundTrip]

theorem fieldDValidated' (key : String) (c : Codec β) [Codec.Lawful c] (d : β) (get : σ → β) :
    RoundTrip (fieldDValidated key c d get) get := by
  intro s p look hl
  have hk : look key = some (c.encode (get s)) := hl _ (List.mem_singleton.mpr rfl)
  simp only [fieldDValidated, hk, Option.getD_some, Codec.Lawful.roundTrip]

theorem forbidExtra' {oc : ObjCodec σ α} {f : σ → α} (h : RoundTrip oc f) :
    RoundTrip oc.forbidExtra f := h

theorem contramap' {oc : ObjCodec σ α} {g : σ → α} (f : σ' → σ) (h : RoundTrip oc g) :
    RoundTrip (oc.contramap f) (fun s => g (f s)) :=
  fun s p look hl => h (f s) p look hl

theorem refine' {oc : ObjCodec σ α} {f : σ → α} (P : α → Prop) [DecidablePred P]
    (code : ErrorCode) (msg : α → String) (relLoc : Path := #[])
    (h : RoundTrip oc f) (hP : ∀ s, P (f s)) :
    RoundTrip (oc.refine P code msg relLoc) (fun s => ⟨f s, hP s⟩) := by
  intro s p look hl
  simp only [ObjCodec.refine, h s p look hl, hP s, dite_true]

theorem contramap_refine' {oc : ObjCodec σ α} {f : σ' → α}
    (g : σ' → σ) (P : α → Prop) [DecidablePred P]
    (code : ErrorCode) (msg : α → String) (relLoc : Path := #[])
    (h : RoundTrip (oc.contramap g) f) (hP : ∀ s, P (f s)) :
    RoundTrip ((oc.refine P code msg relLoc).contramap g) (fun s => ⟨f s, hP s⟩) :=
  refine' P code msg relLoc h hP

end RoundTrip

namespace RoundTripStrict

theorem ofEq {oc : ObjCodec σ σ} {f : σ → σ} (h : RoundTripStrict oc f) (heq : ∀ s, f s = s) :
    RoundTripStrict oc id := by
  intro s p look hl
  rw [h s p look hl, heq s]; rfl

theorem pure' (a : α) : RoundTripStrict (Pure.pure a : ObjCodec σ α) (fun _ => a) :=
  fun _ _ _ _ => rfl

theorem map' {oc : ObjCodec σ α} {f : σ → α} (g : α → β) (h : RoundTripStrict oc f) :
    RoundTripStrict (g <$> oc) (fun s => g (f s)) := by
  intro s p look hl
  show (oc.decodeStrict p look).map g = _
  rw [h s p look hl]; rfl

theorem seq' {fa : ObjCodec σ (α → β)} {ox : ObjCodec σ α} {ff : σ → α → β} {fx : σ → α}
    (hf : RoundTripStrict fa ff) (hx : RoundTripStrict ox fx) :
    RoundTripStrict (fa <*> ox) (fun s => ff s (fx s)) := by
  intro s p look hl
  show (fa.decodeStrict p look).seq (ox.decodeStrict p look) = _
  rw [hf s p look (fun kv h => hl kv (List.mem_append_left _ h)),
      hx s p look (fun kv h => hl kv (List.mem_append_right _ h))]
  rfl

theorem field' (key : String) (c : Codec β) [Codec.LawfulStrict c] (get : σ → β) :
    RoundTripStrict (field key c get) get := by
  intro s p look hl
  have hk : look key = some (c.encode (get s)) := hl _ (List.mem_singleton.mpr rfl)
  simp only [field, hk, Codec.LawfulStrict.roundTripStrict]

theorem fieldD' (key : String) (c : Codec β) [Codec.LawfulStrict c] (d : β) (get : σ → β) :
    RoundTripStrict (fieldD key c d get) get := by
  intro s p look hl
  have hk : look key = some (c.encode (get s)) := hl _ (List.mem_singleton.mpr rfl)
  simp only [fieldD, hk, Codec.LawfulStrict.roundTripStrict]

theorem fieldDValidated' (key : String) (c : Codec β) [Codec.LawfulStrict c] (d : β) (get : σ → β) :
    RoundTripStrict (fieldDValidated key c d get) get := by
  intro s p look hl
  have hk : look key = some (c.encode (get s)) := hl _ (List.mem_singleton.mpr rfl)
  simp only [fieldDValidated, hk, Option.getD_some, Codec.LawfulStrict.roundTripStrict]

theorem forbidExtra' {oc : ObjCodec σ α} {f : σ → α} (h : RoundTripStrict oc f) :
    RoundTripStrict oc.forbidExtra f := h

theorem contramap' {oc : ObjCodec σ α} {g : σ → α} (f : σ' → σ) (h : RoundTripStrict oc g) :
    RoundTripStrict (oc.contramap f) (fun s => g (f s)) :=
  fun s p look hl => h (f s) p look hl

theorem refine' {oc : ObjCodec σ α} {f : σ → α} (P : α → Prop) [DecidablePred P]
    (code : ErrorCode) (msg : α → String) (relLoc : Path := #[])
    (h : RoundTripStrict oc f) (hP : ∀ s, P (f s)) :
    RoundTripStrict (oc.refine P code msg relLoc) (fun s => ⟨f s, hP s⟩) := by
  intro s p look hl
  simp only [ObjCodec.refine, h s p look hl, hP s, dite_true]

theorem contramap_refine' {oc : ObjCodec σ α} {f : σ' → α}
    (g : σ' → σ) (P : α → Prop) [DecidablePred P]
    (code : ErrorCode) (msg : α → String) (relLoc : Path := #[])
    (h : RoundTripStrict (oc.contramap g) f) (hP : ∀ s, P (f s)) :
    RoundTripStrict ((oc.refine P code msg relLoc).contramap g) (fun s => ⟨f s, hP s⟩) :=
  refine' P code msg relLoc h hP

end RoundTripStrict

namespace RoundTripWhen

theorem withCheck' {oc : ObjCodec σ α} {f : σ → α} (chk : ModelCheck α) (h : RoundTrip oc f) :
    RoundTripWhen (oc.withCheck chk) (fun s => chk.Passes (f s)) f := by
  intro s p look hpass hl
  simp only [ObjCodec.withCheck, h s p look hl, hpass p, Array.isEmpty_empty, ite_true]

theorem forbidExtra' {oc : ObjCodec σ α} {P : σ → Prop} {f : σ → α}
    (h : RoundTripWhen oc P f) : RoundTripWhen oc.forbidExtra P f := h

end RoundTripWhen

/-- Soundness of `withCheck`: any accepted value passes `chk` at `p`. -/
theorem decode_withCheck_ok {oc : ObjCodec σ α} {chk : ModelCheck α} {p : Path} {l : Lookup}
    {a : α} (h : (oc.withCheck chk).decode p l = .ok a) : chk.check p a = #[] := by
  simp only [ObjCodec.withCheck] at h
  cases hd : oc.decode p l with
  | err e => simp [hd] at h
  | ok a' =>
    simp only [hd] at h
    split at h
    · rename_i hemp
      cases h
      exact Array.isEmpty_iff.mp hemp
    · cases h

/-- Soundness of `withCheck` in strict mode. -/
theorem decodeStrict_withCheck_ok {oc : ObjCodec σ α} {chk : ModelCheck α} {p : Path} {l : Lookup}
    {a : α} (h : (oc.withCheck chk).decodeStrict p l = .ok a) : chk.check p a = #[] :=
  decode_withCheck_ok (oc := { oc with decode := oc.decodeStrict }) h

/-- Soundness of `withCheck` for a predicate check: any accepted value satisfies `P`. -/
theorem decode_withCheck_ofPred_ok {oc : ObjCodec σ α} {P : α → Prop} [DecidablePred P]
    {code : ErrorCode} {msg : α → String} {relLoc : Path} {p : Path} {l : Lookup} {a : α}
    (h : (oc.withCheck (ModelCheck.ofPred P code msg relLoc)).decode p l = .ok a) : P a := by
  have hchk := decode_withCheck_ok h
  simp only [ModelCheck.ofPred] at hchk
  by_cases hp : P a
  · exact hp
  · simp [hp] at hchk

namespace Local

theorem pure' (a : α) : Local (Pure.pure a : ObjCodec σ α) := fun _ _ _ _ => rfl

theorem map' {oc : ObjCodec σ α} (g : α → β) (h : Local oc) : Local (g <$> oc) := by
  intro p l l' hk
  show (oc.decode p l).map g = (oc.decode p l').map g
  rw [h p l l' hk]

theorem seq' {fa : ObjCodec σ (α → β)} {ox : ObjCodec σ α} (hf : Local fa) (hx : Local ox) :
    Local (fa <*> ox) := by
  intro p l l' hk
  show (fa.decode p l).seq (ox.decode p l) = (fa.decode p l').seq (ox.decode p l')
  rw [hf p l l' (fun k h => hk k (List.mem_append_left _ h)),
      hx p l l' (fun k h => hk k (List.mem_append_right _ h))]

theorem field' (key : String) (c : Codec β) (get : σ → β) : Local (field key c get) := by
  intro p l l' hk
  have h : l key = l' key := hk key (List.mem_singleton.mpr rfl)
  simp only [field, h]

theorem fieldD' (key : String) (c : Codec β) (d : β) (get : σ → β) :
    Local (fieldD key c d get) := by
  intro p l l' hk
  have h : l key = l' key := hk key (List.mem_singleton.mpr rfl)
  simp only [fieldD, h]

theorem fieldDValidated' (key : String) (c : Codec β) (d : β) (get : σ → β) :
    Local (fieldDValidated key c d get) := by
  intro p l l' hk
  have h : l key = l' key := hk key (List.mem_singleton.mpr rfl)
  simp only [fieldDValidated, h]

theorem forbidExtra' {oc : ObjCodec σ α} (h : Local oc) : Local oc.forbidExtra := h

theorem contramap' {oc : ObjCodec σ α} (f : σ' → σ) (h : Local oc) : Local (oc.contramap f) := h

theorem withCheck' {oc : ObjCodec σ α} (chk : ModelCheck α) (h : Local oc) :
    Local (oc.withCheck chk) := by
  intro p l l' hk
  simp only [ObjCodec.withCheck, h p l l' hk]

theorem refine' {oc : ObjCodec σ α} (P : α → Prop) [DecidablePred P] (code : ErrorCode)
    (msg : α → String) (relLoc : Path := #[]) (h : Local oc) :
    Local (oc.refine P code msg relLoc) := by
  intro p l l' hk
  simp only [ObjCodec.refine, h p l l' hk]

end Local

end ObjCodec

/-- Proves `RoundTrip schema id` for a schema built from `<$>`, `<*>`, `field`, `fieldD`,
`optField`, `forbidExtra`, `contramap`, `refine` and `pure`. -/
macro "leandantic_roundtrip" : tactic => `(tactic| (
  apply ObjCodec.RoundTrip.ofEq
  · repeat (first
      | apply ObjCodec.RoundTrip.forbidExtra'
      | apply ObjCodec.RoundTrip.contramap_refine'
      | apply ObjCodec.RoundTrip.refine'
      | apply ObjCodec.RoundTrip.contramap'
      | apply ObjCodec.RoundTrip.seq'
      | apply ObjCodec.RoundTrip.map'
      | apply ObjCodec.RoundTrip.field'
      | apply ObjCodec.RoundTrip.fieldD'
      | apply ObjCodec.RoundTrip.fieldDValidated'
      | apply ObjCodec.RoundTrip.pure'
      | exact fun s => s.property)
  · intro s; first | rfl | exact Subtype.eta s _))

/-- Proves `RoundTripStrict schema id` for a schema built from the same combinators. -/
macro "leandantic_roundtrip_strict" : tactic => `(tactic| (
  apply ObjCodec.RoundTripStrict.ofEq
  · repeat (first
      | apply ObjCodec.RoundTripStrict.forbidExtra'
      | apply ObjCodec.RoundTripStrict.contramap_refine'
      | apply ObjCodec.RoundTripStrict.refine'
      | apply ObjCodec.RoundTripStrict.contramap'
      | apply ObjCodec.RoundTripStrict.seq'
      | apply ObjCodec.RoundTripStrict.map'
      | apply ObjCodec.RoundTripStrict.field'
      | apply ObjCodec.RoundTripStrict.fieldD'
      | apply ObjCodec.RoundTripStrict.fieldDValidated'
      | apply ObjCodec.RoundTripStrict.pure'
      | exact fun s => s.property)
  · intro s; first | rfl | exact Subtype.eta s _))

/-- Proves `Local schema` for a schema built from the same combinators (plus `withCheck`/`refine`). -/
macro "leandantic_local" : tactic => `(tactic| (
  repeat (first
    | apply ObjCodec.Local.forbidExtra'
    | apply ObjCodec.Local.withCheck'
    | apply ObjCodec.Local.refine'
    | apply ObjCodec.Local.contramap'
    | apply ObjCodec.Local.seq'
    | apply ObjCodec.Local.map'
    | apply ObjCodec.Local.field'
    | apply ObjCodec.Local.fieldD'
    | apply ObjCodec.Local.fieldDValidated'
    | apply ObjCodec.Local.pure')))

end Leandantic
