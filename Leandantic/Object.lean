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
not mention can never influence the result (`Local`), and the encoder emits
exactly the schema keys (`encode_keys`): unknown keys are stripped.
-/

namespace Leandantic
open Lean

/-- Read access to the fields of a JSON object. -/
abbrev Lookup := String → Option Json

structure ObjCodec (σ α : Type) where
  /-- The keys this schema reads and writes, in declaration order. -/
  keys : List String
  decode : Path → Lookup → Validated α
  encode : σ → List (String × Json)
  /-- Dumping emits exactly the declared keys (so unknown input keys are stripped). -/
  encode_keys : ∀ s, (encode s).map Prod.fst = keys

namespace ObjCodec

protected def pure (a : α) : ObjCodec σ α where
  keys := []
  decode _ _ := .ok a
  encode _ := []
  encode_keys _ := rfl

protected def map (g : α → β) (oc : ObjCodec σ α) : ObjCodec σ β where
  keys := oc.keys
  decode p l := (oc.decode p l).map g
  encode := oc.encode
  encode_keys := oc.encode_keys

protected def seq (f : ObjCodec σ (α → β)) (x : ObjCodec σ α) : ObjCodec σ β where
  keys := f.keys ++ x.keys
  decode p l := (f.decode p l).seq (x.decode p l)
  encode s := f.encode s ++ x.encode s
  encode_keys s := by simp only [List.map_append, f.encode_keys, x.encode_keys]

instance : Applicative (ObjCodec σ) where
  pure := ObjCodec.pure
  map := ObjCodec.map
  seq f x := ObjCodec.seq f (x ())

end ObjCodec

/-- A required field. -/
def field (key : String) (c : Codec β) (get : σ → β) : ObjCodec σ β where
  keys := [key]
  decode p l := match l key with
    | some j => c.decode (p.push (.key key)) j
    | none => .fail (p.push (.key key)) .missing "Field required"
  encode s := [(key, c.encode (get s))]
  encode_keys _ := rfl

/-- A field with a default used when the key is absent. -/
def fieldD (key : String) (c : Codec β) (default : β) (get : σ → β) : ObjCodec σ β where
  keys := [key]
  decode p l := match l key with
    | some j => c.decode (p.push (.key key)) j
    | none => .ok default
  encode s := [(key, c.encode (get s))]
  encode_keys _ := rfl

/-- An optional field: absent or `null` both mean `none`. -/
abbrev optField (key : String) (c : Codec β) (get : σ → Option β) : ObjCodec σ (Option β) :=
  fieldD key (Codec.option c) none get

namespace ObjCodec

/-! ## Laws -/

/-- Decoding any lookup that contains the dumped pairs of `s` yields `f s`. -/
def RoundTrip (oc : ObjCodec σ α) (f : σ → α) : Prop :=
  ∀ (s : σ) (p : Path) (look : Lookup),
    (∀ kv ∈ oc.encode s, look kv.1 = some kv.2) → oc.decode p look = .ok (f s)

/-- Decoding only depends on the declared keys: unknown keys are ignored. -/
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

end RoundTrip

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

end Local

end ObjCodec

/-- Proves `RoundTrip schema id` for a schema built from `<$>`, `<*>`, `field`, `fieldD`,
`optField` and `pure`. -/
macro "leandantic_roundtrip" : tactic => `(tactic| (
  apply ObjCodec.RoundTrip.ofEq
  · repeat (first
      | apply ObjCodec.RoundTrip.seq'
      | apply ObjCodec.RoundTrip.map'
      | apply ObjCodec.RoundTrip.field'
      | apply ObjCodec.RoundTrip.fieldD'
      | apply ObjCodec.RoundTrip.pure')
  · intro s; rfl))

/-- Proves `Local schema` for a schema built from the same combinators. -/
macro "leandantic_local" : tactic => `(tactic| (
  repeat (first
    | apply ObjCodec.Local.seq'
    | apply ObjCodec.Local.map'
    | apply ObjCodec.Local.field'
    | apply ObjCodec.Local.fieldD'
    | apply ObjCodec.Local.pure')))

end Leandantic
