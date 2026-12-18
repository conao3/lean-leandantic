import Leandantic.Object
import Leandantic.JsonInput
import Std.Data.TreeMap.Raw.Lemmas
import Std.Data.TreeMap.Raw.WF

/-!
# Models

A model is a Lean structure plus one `ObjCodec` schema. From it you get
`validate` / `validateJson` / `dumpJsonValue` / `dumpJson` / `jsonSchema`,
and, once the schema is shown lawful, proved round-trip and unknown-key
(ignore or forbid) theorems.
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
  roundTripStrict : (Model.schema (α := α)).RoundTripStrict id
  keysNodup : (Model.schema (α := α)).keys.Nodup
  isLocal : (Model.schema (α := α)).Local

namespace Model

variable {α : Type} [Model α]

/-- Field access on a JSON object's key/value map. -/
def objLookup (kvs : Std.TreeMap.Raw String Json compare) : Lookup := fun k => kvs[k]?

/-- Check for keys in `kvs` that are not declared in `keys`. -/
def checkExtraKeys (keys : List String) (p : Path)
    (kvs : Std.TreeMap.Raw String Json compare) : Validated Unit :=
  let extras := kvs.toList.filter (fun kv => !keys.contains kv.1)
  if extras.isEmpty then .ok ()
  else .err (extras.toArray.map fun kv =>
    { loc := p.push (.key kv.1)
      code := .extraForbidden
      msg := "Extra inputs are not permitted"
      input := some kv.2 })

/-- Validate a JSON value at a location (used for nested models). -/
def decodeAt (p : Path) : Json → Validated α
  | .obj kvs =>
    let base := (schema (α := α)).decode p (objLookup kvs)
    match (schema (α := α)).extra with
    | .ignore => base
    | .forbid => (base.map fun a _ => a).seq (checkExtraKeys (schema (α := α)).keys p kvs)
  | j => .fail p .modelType "Input should be a valid object" j

/-- Strictly validate a JSON value at a location (used when a strict outer model
decodes a nested `Codec.model`, preserving the nested model's declared `extra`
policy, aliases, and cross-field checks while disabling lax primitive coercions). -/
def decodeAtStrict (p : Path) : Json → Validated α
  | .obj kvs =>
    let base := (schema (α := α)).decodeStrict p (objLookup kvs)
    match (schema (α := α)).extra with
    | .ignore => base
    | .forbid => (base.map fun a _ => a).seq (checkExtraKeys (schema (α := α)).keys p kvs)
  | j => .fail p .modelType "Input should be a valid object" j

/-- Dump to a `Lean.Json` object containing exactly the schema keys. -/
def dumpJsonValue (a : α) : Json := Json.mkObj ((schema (α := α)).encode a)

/-- Validate a `Lean.Json` value, collecting every error. -/
def validate (j : Json) : Except ValidationError α := (decodeAt #[] j).toExcept (name α)

private def validateParsed (j : Except ErrorDetail Json) : Except ValidationError α :=
  match j with
  | .ok j => validate j
  | .error e => .error { title := name α, errors := #[e] }

/-- Parse and validate JSON text under explicit input limits. -/
def validateJsonWith (lim : JsonLimits) (s : String) : Except ValidationError α :=
  validateParsed (lim.parse s)

/-- Parse and validate JSON text with limits and optional duplicate-key rejection. -/
def validateJsonWithOptions (opts : JsonInputOptions) (s : String) : Except ValidationError α :=
  validateParsed (opts.parse s)

/-- Parse and validate a JSON string with the default `JsonLimits`, collecting every error. -/
def validateJson (s : String) : Except ValidationError α := validateJsonWith {} s

/-- Dump to a compact JSON string. -/
def dumpJson (a : α) : String := (dumpJsonValue a).compress

/-- Inline JSON Schema object for nested `Codec.model` references (without `$schema`). -/
def jsonSchemaInline : Json :=
  let s := schema (α := α)
  JsonSchema.object (name α) s.schemaProps s.requiredKeys (s.extra == .ignore) (includeDraft := false)

/-- Top-level JSON Schema (Draft 2020-12) generated from the model's declaration. -/
def jsonSchema : Json :=
  let s := schema (α := α)
  JsonSchema.object (name α) s.schemaProps s.requiredKeys (s.extra == .ignore) (includeDraft := true)

/-- Pretty-printed JSON Schema string. -/
def jsonSchemaString : String := (jsonSchema (α := α)).pretty

/-! ## Theorems -/

/-- In an object built with `Json.mkObj` from pairs with distinct keys, every pair can be
looked up again. -/
theorem objLookup_mkObj (l : List (String × Json)) (hnd : (l.map Prod.fst).Nodup) :
    ∀ kv ∈ l, objLookup (Std.TreeMap.Raw.ofList l compare) kv.1 = some kv.2 := by
  intro kv hkv
  apply Std.TreeMap.Raw.getElem?_ofList_of_mem (k := kv.1) Std.ReflCmp.compare_self _ hkv
  exact (List.pairwise_map.mp hnd).imp fun hne heq => hne (Std.LawfulEqCmp.compare_eq_iff_eq.mp heq)

/-- Every key in `ofList l compare` came from `l.map Prod.fst`, so `checkExtraKeys`
always succeeds on a freshly dumped object. -/
theorem checkExtraKeys_ofList (keys : List String) (p : Path) (l : List (String × Json))
    (hkeys : l.map Prod.fst = keys) :
    checkExtraKeys keys p (Std.TreeMap.Raw.ofList l compare) = .ok () := by
  unfold checkExtraKeys
  have hwf : (Std.TreeMap.Raw.ofList l compare).WF := Std.TreeMap.Raw.WF.ofList
  have hemp : ((Std.TreeMap.Raw.ofList l compare).toList.filter
      (fun kv => !keys.contains kv.1)).isEmpty = true := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    intro kv hmem
    have hget : (Std.TreeMap.Raw.ofList l compare)[kv.1]? = some kv.2 :=
      (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf).mp hmem
    have hcont : (Std.TreeMap.Raw.ofList l compare).contains kv.1 = true := by
      rw [Std.TreeMap.Raw.contains_eq_isSome_getElem? hwf, hget]; rfl
    rw [Std.TreeMap.Raw.contains_ofList, hkeys] at hcont
    simpa using List.contains_iff_mem.mp hcont
  simp only [hemp, ite_true]

/-- Conditional round trip on `Lean.Json` for models with runtime cross-field checks. -/
theorem decodeAt_dumpJsonValue_when {P : α → Prop}
    (hrt : (schema (α := α)).RoundTripWhen P id)
    (hnd : (schema (α := α)).keys.Nodup)
    (a : α) (ha : P a) (p : Path) :
    decodeAt p (dumpJsonValue a) = .ok a := by
  have hbase : (schema (α := α)).decode p (objLookup (Std.TreeMap.Raw.ofList ((schema (α := α)).encode a) compare)) = .ok a := by
    apply hrt a p _ ha
    apply objLookup_mkObj
    rw [(schema (α := α)).encode_keys]
    exact hnd
  simp only [decodeAt, dumpJsonValue, Json.mkObj]
  cases hex : (schema (α := α)).extra with
  | ignore => exact hbase
  | forbid =>
    have hchk := checkExtraKeys_ofList (schema (α := α)).keys p ((schema (α := α)).encode a)
      ((schema (α := α)).encode_keys a)
    simp [hbase, hchk, Validated.map, Validated.seq]

theorem validate_dumpJsonValue_when {P : α → Prop}
    (hrt : (schema (α := α)).RoundTripWhen P id)
    (hnd : (schema (α := α)).keys.Nodup)
    (a : α) (ha : P a) :
    validate (dumpJsonValue a) = .ok a := by
  simp only [validate, decodeAt_dumpJsonValue_when hrt hnd a ha, Validated.toExcept]

/-- Soundness for a model whose schema has a runtime cross-field `ModelCheck`. -/
theorem validate_withCheck_ok {oc : ObjCodec α α} {chk : ModelCheck α}
    (hsch : schema (α := α) = oc.withCheck chk) {j : Json} {a : α}
    (h : validate j = .ok a) : chk.check #[] a = #[] := by
  simp only [validate, Validated.toExcept] at h
  cases hd : decodeAt (α := α) #[] j with
  | err e => simp [hd] at h
  | ok a' =>
    simp only [hd] at h
    cases h
    cases j with
    | obj kvs =>
      simp only [decodeAt, hsch] at hd
      cases hex : (oc.withCheck chk).extra with
      | ignore =>
        simp only [hex] at hd
        exact ObjCodec.decode_withCheck_ok hd
      | forbid =>
        simp only [hex] at hd
        cases hbase : (oc.withCheck chk).decode #[] (objLookup kvs) with
        | err e =>
          cases hck : checkExtraKeys (oc.withCheck chk).keys #[] kvs <;>
            simp [hbase, hck, Validated.map, Validated.seq] at hd
        | ok a'' =>
          cases hck : checkExtraKeys (oc.withCheck chk).keys #[] kvs with
          | err e => simp [hbase, hck, Validated.map, Validated.seq] at hd
          | ok u =>
            simp only [hbase, hck, Validated.map, Validated.seq] at hd
            cases hd
            exact ObjCodec.decode_withCheck_ok hbase
    | _ => simp [decodeAt, Validated.fail] at hd

variable [LawfulModel α]

/-- **Round trip on `Lean.Json`**: validating a dumped value gives the value back,
at any location (holds for both `ExtraPolicy.ignore` and `ExtraPolicy.forbid`). -/
theorem decodeAt_dumpJsonValue (a : α) (p : Path) : decodeAt p (dumpJsonValue a) = .ok a := by
  apply decodeAt_dumpJsonValue_when (P := fun _ => True)
  · intro s p' look _ hl
    exact LawfulModel.roundTrip s p' look hl
  · exact LawfulModel.keysNodup
  · trivial

/-- **Strict round trip on `Lean.Json`**: strictly validating a dumped value gives the
value back, at any location (holds for both `ExtraPolicy.ignore` and `ExtraPolicy.forbid`). -/
theorem decodeAtStrict_dumpJsonValue (a : α) (p : Path) :
    decodeAtStrict p (dumpJsonValue a) = .ok a := by
  have hbase : (schema (α := α)).decodeStrict p
      (objLookup (Std.TreeMap.Raw.ofList ((schema (α := α)).encode a) compare)) = .ok a := by
    apply LawfulModel.roundTripStrict a p
    apply objLookup_mkObj
    rw [(schema (α := α)).encode_keys]
    exact LawfulModel.keysNodup
  simp only [decodeAtStrict, dumpJsonValue, Json.mkObj]
  cases hex : (schema (α := α)).extra with
  | ignore => exact hbase
  | forbid =>
    have hchk := checkExtraKeys_ofList (schema (α := α)).keys p ((schema (α := α)).encode a)
      ((schema (α := α)).encode_keys a)
    simp [hbase, hchk, Validated.map, Validated.seq]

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

omit [LawfulModel α] in
/-- **Unknown keys are ignored** (for models with `ExtraPolicy.ignore`): adding a key
that the schema does not declare to a well-formed JSON object never changes the
validation result. -/
theorem validate_insert_unknown_of_local (locality : (schema (α := α)).Local)
    (kvs : Std.TreeMap.Raw String Json compare) (hwf : kvs.WF)
    (k : String) (v : Json) (hk : k ∉ (schema (α := α)).keys)
    (hextra : (schema (α := α)).extra = .ignore := by rfl) :
    validate (α := α) (.obj (kvs.insert k v)) = validate (.obj kvs) := by
  simp only [validate, decodeAt, hextra]
  rw [locality #[] (objLookup (kvs.insert k v)) (objLookup kvs)]
  intro k' hk'
  simp only [objLookup]
  rw [Std.TreeMap.Raw.getElem?_insert hwf]
  have hne : compare k k' ≠ .eq := fun h =>
    hk (Std.LawfulEqCmp.compare_eq_iff_eq.mp h ▸ hk')
  simp only [hne, ite_false]

/-- **Unknown keys are ignored** (for models with `ExtraPolicy.ignore`): adding a key
that the schema does not declare to a well-formed JSON object never changes the
validation result. -/
theorem validate_insert_unknown (kvs : Std.TreeMap.Raw String Json compare) (hwf : kvs.WF)
    (k : String) (v : Json) (hk : k ∉ (schema (α := α)).keys)
    (hextra : (schema (α := α)).extra = .ignore := by rfl) :
    validate (α := α) (.obj (kvs.insert k v)) = validate (.obj kvs) :=
  validate_insert_unknown_of_local LawfulModel.isLocal kvs hwf k v hk hextra

omit [LawfulModel α] in
/-- **Unknown keys are rejected** (for models with `ExtraPolicy.forbid`): inserting any
undeclared key into a well-formed JSON object causes `validate` to fail with
`ErrorCode.extraForbidden` among the reported error codes. -/
theorem validate_rejects_unknown (kvs : Std.TreeMap.Raw String Json compare) (hwf : kvs.WF)
    (k : String) (v : Json) (hk : k ∉ (schema (α := α)).keys)
    (hextra : (schema (α := α)).extra = .forbid := by rfl) :
    ∃ e, validate (α := α) (.obj (kvs.insert k v)) = .error e ∧
         ErrorCode.extraForbidden ∈ e.codes := by
  have hwf' : (kvs.insert k v).WF := hwf.insert
  have hget : (kvs.insert k v)[k]? = some v := by
    rw [Std.TreeMap.Raw.getElem?_insert_self hwf]
  have hmem : (k, v) ∈ (kvs.insert k v).toList :=
    (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf').mpr hget
  have hfilt : (k, v) ∈ (kvs.insert k v).toList.filter
      (fun kv => !(schema (α := α)).keys.contains kv.1) := by
    rw [List.mem_filter]
    refine ⟨hmem, ?_⟩
    simp [hk]
  have hne : ((kvs.insert k v).toList.filter
      (fun kv => !(schema (α := α)).keys.contains kv.1)).isEmpty = false := by
    cases hf : (kvs.insert k v).toList.filter
        (fun kv => !(schema (α := α)).keys.contains kv.1) with
    | nil => rw [hf] at hfilt; cases hfilt
    | cons _ _ => rfl
  let extras := (kvs.insert k v).toList.filter (fun kv => !(schema (α := α)).keys.contains kv.1)
  have hchk : ∃ es, checkExtraKeys (schema (α := α)).keys #[] (kvs.insert k v) = .err es ∧
      ErrorCode.extraForbidden ∈ es.toList.map (·.code) := by
    refine ⟨extras.toArray.map (fun kv =>
      { loc := #[].push (.key kv.1)
        code := .extraForbidden
        msg := "Extra inputs are not permitted"
        input := some kv.2 }), ?_, ?_⟩
    · simp only [checkExtraKeys, extras, hne, Bool.false_eq_true, ite_false]
    · simp only [Array.toList_map, List.map_map, Function.comp_def, List.mem_map]
      exact ⟨(k, v), hfilt, trivial⟩
  rcases hchk with ⟨es, hes, hcode⟩
  simp only [validate, decodeAt, hextra, hes]
  cases hbase : (schema (α := α)).decode #[] (objLookup (kvs.insert k v)) with
  | ok a =>
    refine ⟨{ title := name α, errors := es }, rfl, hcode⟩
  | err es0 =>
    refine ⟨{ title := name α, errors := es0 ++ es }, rfl, ?_⟩
    simp only [ValidationError.codes, Array.toList_append, List.map_append, List.mem_append]
    exact Or.inr hcode

/-- **Explicit-assumption string round trip for `Lean.Json.parse` / `Lean.Json.compress`**:
In Lean 4.35.0, both `Lean.Json.Parser.anyCore` and `Lean.Json.compress` are `partial def`
(`opaque` to the kernel), so `Lean.Json.parse (j.compress) = .ok j` cannot be proved
without new axioms. This theorem cleanly isolates the two external requirements:
1. `hlim`: `lim.scan (dumpJson a) = none` (the dumped JSON fits within `lim`), and
2. `hparse`: `Lean.Json.parse (dumpJson a) = .ok (dumpJsonValue a)`.
For a kernel-verified string round trip with no parser/printer assumption and no new axioms, see
`Leandantic.VerifiedJson`. -/
theorem validateJsonWith_dumpJson_of (lim : JsonLimits) (a : α)
    (hlim : lim.scan (dumpJson a) = none)
    (hparse : Json.parse (dumpJson a) = .ok (dumpJsonValue a)) :
    validateJsonWith lim (dumpJson a) = .ok a := by
  simp only [validateJsonWith, validateParsed, JsonLimits.parse, hlim, hparse, Except.mapError, validate_dumpJsonValue]

theorem validateJson_dumpJson_of (a : α)
    (hlim : ({} : JsonLimits).scan (dumpJson a) = none)
    (hparse : Json.parse (dumpJson a) = .ok (dumpJsonValue a)) :
    validateJson (dumpJson a) = .ok a :=
  validateJsonWith_dumpJson_of {} a hlim hparse

end Model

/-- Nested model codec. -/
def Codec.model (α : Type) [Model α] : Codec α where
  decode := Model.decodeAt
  decodeStrict := Model.decodeAtStrict
  encode := Model.dumpJsonValue
  jsonSchema := Model.jsonSchemaInline (α := α)

instance {α : Type} [Model α] [LawfulModel α] : Codec.Lawful (Codec.model α) :=
  ⟨Model.decodeAt_dumpJsonValue⟩

instance {α : Type} [Model α] [LawfulModel α] : Codec.LawfulStrict (Codec.model α) :=
  ⟨Model.decodeAtStrict_dumpJsonValue⟩

instance {α : Type} [Model α] : Codec.NonNull (Codec.model α) := ⟨fun _ h => Json.noConfusion h⟩

/-- Discharge `LawfulModel T` for a schema `s` built from the combinators. -/
macro "leandantic_lawful " s:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ObjCodec.RoundTrip $s id
    unfold $s:ident
    leandantic_roundtrip
  · show ObjCodec.RoundTripStrict $s id
    unfold $s:ident
    leandantic_roundtrip_strict
  · show List.Nodup (ObjCodec.keys $s)
    decide
  · show ObjCodec.Local $s
    unfold $s:ident
    leandantic_local))

/-- `derive_leandantic T` adds `T.validate`, `T.validateJson`, `T.validateJsonWith`,
`T.dumpJsonValue`, `T.dumpJson`, `T.jsonSchema` and `T.jsonSchemaString`. -/
macro "derive_leandantic " t:ident : command => do
  let mk (s : Name) := mkIdent (t.getId ++ s)
  `(def $(mk `validate) (j : Lean.Json) : Except Leandantic.ValidationError $t :=
      Leandantic.Model.validate j
    def $(mk `validateJson) (s : String) : Except Leandantic.ValidationError $t :=
      Leandantic.Model.validateJson s
    def $(mk `validateJsonWith) (lim : Leandantic.JsonLimits) (s : String) :
        Except Leandantic.ValidationError $t :=
      Leandantic.Model.validateJsonWith lim s
    def $(mk `validateJsonWithOptions) (opts : Leandantic.JsonInputOptions) (s : String) :
        Except Leandantic.ValidationError $t :=
      Leandantic.Model.validateJsonWithOptions opts s
    def $(mk `dumpJsonValue) (a : $t) : Lean.Json := Leandantic.Model.dumpJsonValue a
    def $(mk `dumpJson) (a : $t) : String := Leandantic.Model.dumpJson a
    def $(mk `jsonSchema) : Lean.Json := Leandantic.Model.jsonSchema (α := $t)
    def $(mk `jsonSchemaString) : String := Leandantic.Model.jsonSchemaString (α := $t))

end Leandantic
