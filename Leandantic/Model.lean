import Leandantic.Object
import Leandantic.Limits
import Std.Data.TreeMap.Raw.Lemmas

/-!
# Models

A model is a Lean structure plus one `ObjCodec` schema. From it you get
`validate` / `validateJson` / `dumpJsonValue` / `dumpJson`, and, once the
schema is shown lawful, proved round-trip and unknown-key theorems.
-/

namespace Leandantic
open Lean

class Model (α : Type) where
  /-- Name used in error reports (`2 validation errors for User`). -/
  name : String
  schema : ObjCodec α α

/-- The laws a model schema satisfies; for combinator-built schemas they are
discharged by `leandantic_lawful`. -/
class LawfulModel (α : Type) [Model α] : Prop where
  roundTrip : (Model.schema (α := α)).RoundTrip id
  keysNodup : (Model.schema (α := α)).keys.Nodup
  isLocal : (Model.schema (α := α)).Local

namespace Model

variable {α : Type} [Model α]

/-- Field access on a JSON object's key/value map. -/
def objLookup (kvs : Std.TreeMap.Raw String Json compare) : Lookup := fun k => kvs[k]?

/-- Validate a JSON value at a location (used for nested models). -/
def decodeAt (p : Path) : Json → Validated α
  | .obj kvs => (schema (α := α)).decode p (objLookup kvs)
  | j => .fail p .modelType "Input should be a valid object" j

/-- Dump to a `Lean.Json` object containing exactly the schema keys. -/
def dumpJsonValue (a : α) : Json := Json.mkObj ((schema (α := α)).encode a)

/-- Validate a `Lean.Json` value, collecting every error. -/
def validate (j : Json) : Except ValidationError α := (decodeAt #[] j).toExcept (name α)

/-- Parse and validate a JSON string under explicit input limits (see `JsonLimits`).
The text is scanned for over-deep nesting and extreme exponents *before* `Json.parse`
runs; syntax errors are reported without echoing any of the input. -/
def validateJsonWith (lim : JsonLimits) (s : String) : Except ValidationError α :=
  match lim.scan s with
  | some d => .error { title := name α, errors := #[d] }
  | none =>
    match Json.parse s with
    | .ok j => validate j
    | .error _ =>
      let d : ErrorDetail := { loc := #[], code := .jsonInvalid, msg := "Invalid JSON: syntax error" }
      .error { title := name α, errors := #[d] }

/-- Parse and validate a JSON string with the default `JsonLimits`, collecting every error. -/
def validateJson (s : String) : Except ValidationError α := validateJsonWith {} s

/-- Dump to a compact JSON string. -/
def dumpJson (a : α) : String := (dumpJsonValue a).compress

/-! ## Theorems -/

/-- In an object built with `Json.mkObj` from pairs with distinct keys, every pair can be
looked up again. -/
theorem objLookup_mkObj (l : List (String × Json)) (hnd : (l.map Prod.fst).Nodup) :
    ∀ kv ∈ l, objLookup (Std.TreeMap.Raw.ofList l compare) kv.1 = some kv.2 := by
  intro kv hkv
  apply Std.TreeMap.Raw.getElem?_ofList_of_mem (k := kv.1) Std.ReflCmp.compare_self _ hkv
  exact (List.pairwise_map.mp hnd).imp fun hne heq => hne (Std.LawfulEqCmp.compare_eq_iff_eq.mp heq)

variable [LawfulModel α]

/-- **Round trip on `Lean.Json`**: validating a dumped value gives the value back,
at any location. -/
theorem decodeAt_dumpJsonValue (a : α) (p : Path) : decodeAt p (dumpJsonValue a) = .ok a := by
  apply LawfulModel.roundTrip a p
  apply objLookup_mkObj
  rw [(schema (α := α)).encode_keys]
  exact LawfulModel.keysNodup

/-- **Round trip on `Lean.Json`**: `validate (dumpJsonValue a) = .ok a`. -/
theorem validate_dumpJsonValue (a : α) : validate (dumpJsonValue a) = .ok a := by
  simp only [validate, decodeAt_dumpJsonValue, Validated.toExcept]

/-- Dumping a validated value gives back the very same JSON, so
`validate ∘ dumpJsonValue ∘ validate` agrees with `validate`. -/
theorem validate_eq_ok_dump {j : Json} {a : α} (h : validate j = .ok a) :
    validate (dumpJsonValue a) = validate (α := α) j := by
  rw [h, validate_dumpJsonValue]

omit [LawfulModel α] in
/-- The dumped object has exactly the declared keys: unknown input keys are stripped. -/
theorem dumpJsonValue_keys (a : α) :
    ((schema (α := α)).encode a).map Prod.fst = (schema (α := α)).keys :=
  (schema (α := α)).encode_keys a

/-- **Unknown keys are ignored**: adding a key that the schema does not declare to a
(well-formed) JSON object never changes the validation result. -/
theorem validate_insert_unknown (kvs : Std.TreeMap.Raw String Json compare) (hwf : kvs.WF)
    (k : String) (v : Json) (hk : k ∉ (schema (α := α)).keys) :
    validate (α := α) (.obj (kvs.insert k v)) = validate (.obj kvs) := by
  simp only [validate, decodeAt]
  rw [LawfulModel.isLocal (α := α) #[] (objLookup (kvs.insert k v)) (objLookup kvs)]
  intro k' hk'
  simp only [objLookup]
  rw [Std.TreeMap.Raw.getElem?_insert hwf]
  have hne : compare k k' ≠ .eq := fun h =>
    hk (Std.LawfulEqCmp.compare_eq_iff_eq.mp h ▸ hk')
  simp only [hne, ite_false]

end Model

/-- Nested model codec. -/
def Codec.model (α : Type) [Model α] : Codec α where
  decode := Model.decodeAt
  encode := Model.dumpJsonValue

instance {α : Type} [Model α] [LawfulModel α] : Codec.Lawful (Codec.model α) :=
  ⟨Model.decodeAt_dumpJsonValue⟩

instance {α : Type} [Model α] : Codec.NonNull (Codec.model α) := ⟨fun _ h => Json.noConfusion h⟩

/-- Discharge `LawfulModel T` for a schema `s` built from the combinators. -/
macro "leandantic_lawful " s:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_⟩
  · show ObjCodec.RoundTrip $s id
    unfold $s:ident
    leandantic_roundtrip
  · show List.Nodup (ObjCodec.keys $s)
    decide
  · show ObjCodec.Local $s
    unfold $s:ident
    leandantic_local))

/-- `derive_leandantic T` adds `T.validate`, `T.validateJson`, `T.validateJsonWith`, `T.dumpJsonValue` and
`T.dumpJson`, so a model is used as `User.validateJson s` and `u.dumpJson`. -/
macro "derive_leandantic " t:ident : command => do
  let mk (s : Name) := mkIdent (t.getId ++ s)
  `(def $(mk `validate) (j : Lean.Json) : Except Leandantic.ValidationError $t :=
      Leandantic.Model.validate j
    def $(mk `validateJson) (s : String) : Except Leandantic.ValidationError $t :=
      Leandantic.Model.validateJson s
    def $(mk `validateJsonWith) (lim : Leandantic.JsonLimits) (s : String) :
        Except Leandantic.ValidationError $t :=
      Leandantic.Model.validateJsonWith lim s
    def $(mk `dumpJsonValue) (a : $t) : Lean.Json := Leandantic.Model.dumpJsonValue a
    def $(mk `dumpJson) (a : $t) : String := Leandantic.Model.dumpJson a)

end Leandantic
