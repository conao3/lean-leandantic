import Leandantic.Model

namespace Leandantic
open Lean

/-- Values satisfying `Valid` round-trip in both modes. Unlike an unconditional
law, this can express runtime-only checks on nested records. -/
class Codec.On (c : Codec α) where
  Valid : α → Prop
  lax : ∀ a, Valid a → ∀ p, c.decode p (c.encode a) = .ok a
  strict : ∀ a, Valid a → ∀ p, c.decodeStrict p (c.encode a) = .ok a

namespace Codec
instance (priority := low) {c : Codec α} [Lawful c] [LawfulStrict c] : On c :=
  ⟨fun _ => True, fun a _ => Lawful.roundTrip a, fun a _ => LawfulStrict.roundTripStrict a⟩

abbrev Valid (c : Codec α) [On c] : α → Prop := On.Valid (c := c)

instance {c : Codec α} [On c] : On c.strict :=
  ⟨c.Valid, On.strict (c := c), On.strict (c := c)⟩

instance {c : Codec α} [On c] {P : α → Prop} [DecidablePred P] {code : ErrorCode}
    {msg : α → String} {schemaMod : Json → Json} : On (c.refine P code msg schemaMod) where
  Valid a := c.Valid a.val
  lax a h p := by simp only [refine, On.lax a.val h p, a.property, dite_true]
  strict a h p := by simp only [refine, On.strict a.val h p, a.property, dite_true]

/-- Fallback for refinements of codecs that round-trip only conditionally. -/
instance (priority := 50) {P Q : α → Prop} {c : Codec {x : Subtype P // Q x.val}} [On c] :
    On (combineRefinements Q c) where
  Valid x := c.Valid ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  lax x h p := by simp only [combineRefinements, On.lax _ h p, Validated.map]
  strict x h p := by simp only [combineRefinements, On.strict _ h p, Validated.map]

theorem decodeList_on (c : Codec α) (vs : List α) (p : Path) (i : Nat)
    (h : ∀ a ∈ vs, ∀ q, c.decode q (c.encode a) = .ok a) :
    decodeList c p i (vs.map c.encode) = .ok vs := by
  induction vs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, decodeList, h a (by simp), ih (i + 1) (fun x hx => h x (by simp [hx]))]
    rfl

instance {c : Codec α} [On c] : On (list c) where
  Valid vs := ∀ a ∈ vs, c.Valid a
  lax vs h p := by
    change decodeList c p 0 (vs.map c.encode).toArray.toList = _
    rw [List.toList_toArray]
    exact decodeList_on c vs p 0 fun a ha => On.lax a (h a ha)
  strict vs h p := by
    change decodeList c.strict p 0 (vs.map c.strict.encode).toArray.toList = _
    rw [List.toList_toArray]
    exact decodeList_on c.strict vs p 0 fun a ha => On.strict a (h a ha)

private theorem decodeOption_on (c : Codec α) (a : α) (p : Path) (hn : c.encode a ≠ .null)
    (h : c.decode p (c.encode a) = .ok a) : (option c).decode p ((option c).encode (some a)) = .ok (some a) := by
  change (match c.encode a with | .null => Validated.ok none | j => (c.decode p j).map some) = .ok (some a)
  generalize c.encode a = j at *
  cases j <;> simp_all [Validated.map]

instance {c : Codec α} [On c] [NonNull c] : On (option c) where
  Valid | none => True | some a => c.Valid a
  lax | none, _, _ => rfl | some a, h, p => decodeOption_on c a p (NonNull.encode_ne_null (c := c) a) (On.lax a h p)
  strict | none, _, _ => rfl | some a, h, p => decodeOption_on c.strict a p (NonNull.encode_ne_null (c := c) a) (On.strict a h p)


/-- Nullable inner codecs lose the distinction between outer none and some null.
Require the precise non-null condition on present values instead of claiming a law. -/
instance (priority := 800) {c : Codec α} [On c] : On (option c) where
  Valid | none => True | some a => c.Valid a ∧ c.encode a ≠ .null
  lax | none, _, _ => rfl | some a, h, p => decodeOption_on c a p h.2 (On.lax a h.1 p)
  strict | none, _, _ => rfl | some a, h, p => decodeOption_on c.strict a p h.2 (On.strict a h.1 p)

end Codec

/-- A single schema traversal with a fixed source record allows conditional field
laws to compose independently of aliases, defaults, and extra-key policy. -/
def ObjCodec.At (oc : ObjCodec σ α) (s : σ) (a : α) (strict : Bool) : Prop :=
  ∀ p look, (∀ kv ∈ oc.encode s, look kv.1 = some kv.2) →
    (if strict then oc.decodeStrict p look else oc.decode p look) = .ok a

namespace ObjCodec.At
theorem field' (key : String) (c : Codec α) [Codec.On c] (g : σ → α) (s : σ)
    (h : c.Valid (g s)) (b : Bool) : (field key c g).At s (g s) b := by
  intro p l hl
  have hk := hl _ (List.mem_singleton.mpr rfl)
  cases b <;> simp [field, hk, Codec.On.lax _ h, Codec.On.strict _ h]

/-- A lawful field needs no assumption about the stored value. -/
theorem fieldLawful (key : String) (c : Codec α) [Codec.Lawful c] [Codec.LawfulStrict c]
    (g : σ → α) (s : σ) (b : Bool) : (field key c g).At s (g s) b := by
  intro p l hl
  have hk := hl _ (List.mem_singleton.mpr rfl)
  cases b <;> simp [field, hk, Codec.Lawful.roundTrip, Codec.LawfulStrict.roundTripStrict]

theorem fieldDValidatedLawful (key : String) (c : Codec α) [Codec.Lawful c] [Codec.LawfulStrict c]
    (d : α) (g : σ → α) (s : σ) (b : Bool) : (fieldDValidated key c d g).At s (g s) b := by
  intro p l hl
  have hk := hl _ (List.mem_singleton.mpr rfl)
  cases b <;> simp [fieldDValidated, hk, Codec.Lawful.roundTrip, Codec.LawfulStrict.roundTripStrict]

theorem fieldD' (key : String) (c : Codec α) [Codec.On c] (d : α) (g : σ → α) (s : σ)
    (h : c.Valid (g s)) (b : Bool) : (fieldD key c d g).At s (g s) b := by
  intro p l hl
  have hk := hl _ (List.mem_singleton.mpr rfl)
  cases b <;> simp [fieldD, hk, Codec.On.lax _ h, Codec.On.strict _ h]

theorem fieldDValidated' (key : String) (c : Codec α) [Codec.On c] (d : α) (g : σ → α) (s : σ)
    (h : c.Valid (g s)) (b : Bool) : (fieldDValidated key c d g).At s (g s) b := by
  intro p l hl
  have hk := hl _ (List.mem_singleton.mpr rfl)
  cases b <;> simp [fieldDValidated, hk, Codec.On.lax _ h, Codec.On.strict _ h]

theorem map' (f : α → β) {oc : ObjCodec σ α} {s a b} (h : oc.At s a b) :
    (f <$> oc).At s (f a) b := by
  intro p l hl
  have ha := h p l hl
  cases b <;> simp_all [Functor.map, ObjCodec.map, Validated.map]

theorem seq' {f : ObjCodec σ (α → β)} {x : ObjCodec σ α} {s a g b}
    (hf : f.At s g b) (hx : x.At s a b) : (f <*> x).At s (g a) b := by
  intro p l hl
  have h₁ := hf p l (fun kv hm => hl kv (List.mem_append_left _ hm))
  have h₂ := hx p l (fun kv hm => hl kv (List.mem_append_right _ hm))
  cases b <;> simp_all [Seq.seq, ObjCodec.seq, Validated.seq]

theorem forbid' {oc : ObjCodec σ α} {s a b} (h : oc.At s a b) : oc.forbidExtra.At s a b := h

theorem contramap' (f : σ' → σ) {oc : ObjCodec σ α} {s : σ'} {a : α} {b : Bool}
    (h : oc.At (f s) a b) : (oc.contramap f).At s a b :=
  fun p l hl => h p l hl

theorem check' {oc : ObjCodec σ α} {s a b} (chk : ModelCheck α)
    (hp : chk.Passes a) (h : oc.At s a b) : (oc.withCheck chk).At s a b := by
  intro p l hl
  have hv := h p l hl
  cases b <;> simp_all [ObjCodec.withCheck, hp p]

theorem refine' {oc : ObjCodec σ α} {s : σ} {a : α} {b : Bool}
    (P : α → Prop) [DecidablePred P] (code : ErrorCode) (msg : α → String)
    (relLoc : Path := #[]) (hP : P a) (h : oc.At s a b) :
    (oc.refine P code msg relLoc).At s ⟨a, hP⟩ b := by
  intro p l hl
  have hv := h p l hl
  cases b <;> simp_all [ObjCodec.refine]

end ObjCodec.At

theorem Model.decode_dump_on [Model α] (a : α) (b : Bool) (h : (schema (α := α)).At a a b)
    (hnd : (schema (α := α)).keys.Nodup) (p : Path) :
    (if b then decodeAtStrict p (dumpJsonValue a) else decodeAt p (dumpJsonValue a)) = .ok a := by
  let oc := schema (α := α)
  have hh := h p (objLookup (Std.TreeMap.Raw.ofList (oc.encode a) compare)) (by
    apply objLookup_mkObj
    simpa only [ObjCodec.encode_keys] using hnd)
  have he := checkExtraKeys_ofList oc.keys p (oc.encode a) (oc.encode_keys a)
  cases b <;> cases hp : oc.extra <;>
    simp_all [decodeAt, decodeAtStrict, dumpJsonValue, Json.mkObj, ← show oc = schema (α := α) from rfl,
      Validated.map, Validated.seq]

section CheckedModel
variable {α : Type} [Model α] {Q : α → Prop}
  {lax : ∀ p j a, Model.decodeAt (α := α) p j = .ok a → Q a}
  {strict : ∀ p j a, Model.decodeAtStrict (α := α) p j = .ok a → Q a}

/-- Nested model codec that keeps the proof `Q` established by the model's own
cross-field checks. Wire format, errors and schema equal those of `Codec.model`. -/
def Codec.checkedModel (α : Type) [Model α] (Q : α → Prop)
    (lax : ∀ p j a, Model.decodeAt (α := α) p j = .ok a → Q a)
    (strict : ∀ p j a, Model.decodeAtStrict (α := α) p j = .ok a → Q a) : Codec {a : α // Q a} where
  decode p j := match h : Model.decodeAt p j with
    | .ok a => .ok ⟨a, lax p j a h⟩
    | .err e => .err e
  decodeStrict p j := match h : Model.decodeAtStrict p j with
    | .ok a => .ok ⟨a, strict p j a h⟩
    | .err e => .err e
  encode a := Model.dumpJsonValue a.val
  jsonSchema := Model.jsonSchemaInline (α := α)

private theorem checkedModel_decode {a : {a : α // Q a}} {p : Path} {j : Json}
    (h : Model.decodeAt p j = .ok a.val) :
    (Codec.checkedModel α Q lax strict).decode p j = .ok a := by
  simp only [Codec.checkedModel]
  split <;> simp_all

private theorem checkedModel_decodeStrict {a : {a : α // Q a}} {p : Path} {j : Json}
    (h : Model.decodeAtStrict p j = .ok a.val) :
    (Codec.checkedModel α Q lax strict).decodeStrict p j = .ok a := by
  simp only [Codec.checkedModel]
  split <;> simp_all

instance : Codec.NonNull (Codec.checkedModel α Q lax strict) := ⟨fun _ h => Json.noConfusion h⟩

/-- Fallback for checked models whose fields round-trip only conditionally. -/
instance (priority := 50) [Codec.On (Codec.model α)] :
    Codec.On (Codec.checkedModel α Q lax strict) where
  Valid a := (Codec.model α).Valid a.val
  lax a h p := checkedModel_decode (Codec.On.lax (c := Codec.model α) a.val h p)
  strict a h p := checkedModel_decodeStrict (Codec.On.strict (c := Codec.model α) a.val h p)

theorem Codec.checkedModel_lawful
    (h : ∀ a, Q a → ∀ b, (Model.schema (α := α)).At a a b)
    (hnd : (Model.schema (α := α)).keys.Nodup) : Codec.Lawful (Codec.checkedModel α Q lax strict) :=
  ⟨fun a p => checkedModel_decode (Model.decode_dump_on a.val false (h a.val a.property false) hnd p)⟩

theorem Codec.checkedModel_lawfulStrict
    (h : ∀ a, Q a → ∀ b, (Model.schema (α := α)).At a a b)
    (hnd : (Model.schema (α := α)).keys.Nodup) :
    Codec.LawfulStrict (Codec.checkedModel α Q lax strict) :=
  ⟨fun a p => checkedModel_decodeStrict (Model.decode_dump_on a.val true (h a.val a.property true) hnd p)⟩

end CheckedModel

end Leandantic
