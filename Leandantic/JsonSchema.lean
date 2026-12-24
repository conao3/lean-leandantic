import Lean.Data.Json

/-!
# JSON Schema (Draft 2020-12) helpers

Builds JSON Schema objects directly from Leandantic `Codec` and `ObjCodec`
declarations so validation and schema generation stay in sync.

## Supported semantics and limitations

- Primitive types map to `"string"`, `"integer"` (with `"minimum": 0` for `Nat`,
  unbounded for `Codec.int`), `"number"` (`Codec.decimal`), and `"boolean"`.
- Formatted strings (`Codec.date`, `Codec.time`, `Codec.dateTime`, `Codec.uuid`,
  `Codec.email`) emit `"type": "string"` with `"format"` and/or `"pattern"`
  keywords; `Codec.enumString` emits `"type": "string"` with deduplicated `"enum"`.
- Lax codecs (`Codec.nat`, `Codec.int`, `Codec.bool`) accept coerced string
  inputs (`"24"`, `"true"`) at runtime; the generated schema describes the
  canonical JSON type (matching strict mode and dumped output).
- JSON Schema `"integer"` admits any number with an integral value, including
  `24.0`. Lax `Codec.nat` and `Codec.int` agree; strict mode additionally
  requires stored exponent zero, which JSON Schema cannot express.
- Numeric and string bounds (`.atLeast`, `.atMost`, `.intAtLeast`, `.intAtMost`,
  `.minLength`, `.maxLength`) map to `"minimum"`, `"maximum"`, `"minLength"`,
  `"maxLength"`. List bounds (`.minItems`, `.maxItems`) map to `"minItems"` and
  `"maxItems"`.
- `Codec.list` maps to `"type": "array"` with `"items"`; `Codec.stringMap` maps
  to `"type": "object"` with `"additionalProperties"` set to the value schema.
- `Codec.option` maps to `"anyOf": [<inner>, {"type": "null"}]`.
- `Codec.model` inlines the nested object schema (`title`, `type`, `properties`,
  `required`, `additionalProperties`).
- Required fields appear in `"required"`; defaulted/optional fields include
  `"default"` and are omitted from `"required"`.
- Field aliases appear as the property names in `"properties"` and `"required"`.
- `ExtraPolicy.forbid` emits `"additionalProperties": false`; `.ignore` emits
  `"additionalProperties": true`.
- Arbitrary `Codec.refine` predicates and cross-field `ModelCheck` validators
  cannot be expressed in standard JSON Schema Draft 2020-12; only the underlying
  codec/field schemas are emitted.
-/

namespace Leandantic.JsonSchema
open Lean

def draft202012 : String := "https://json-schema.org/draft/2020-12/schema"

def string : Json := Json.mkObj [("type", .str "string")]

def nat : Json := Json.mkObj [("type", .str "integer"), ("minimum", .num (JsonNumber.fromNat 0))]

def bool : Json := Json.mkObj [("type", .str "boolean")]

def array (items : Json) : Json :=
  Json.mkObj [("type", .str "array"), ("items", items)]

def nullable (inner : Json) : Json :=
  Json.mkObj [("anyOf", .arr #[inner, Json.mkObj [("type", .str "null")]])]

/-- Set or update a key on a JSON object schema. Non-object schemas (such as
boolean schemas or arrays) are returned unchanged. -/
def setProp (k : String) (v : Json) : Json → Json
  | .obj kvs => .obj (kvs.insert k v)
  | j => j

private def getIntProp (k : String) : Json → Option Int
  | .obj kvs =>
    match kvs[k]? with
    | some (.num ⟨n, 0⟩) => some n
    | _ => none
  | _ => none

private def getNatProp (k : String) : Json → Option Nat
  | .obj kvs =>
    match kvs[k]? with
    | some (.num ⟨.ofNat n, 0⟩) => some n
    | _ => none
  | _ => none

/-- Set or tighten `"minimum"` to `max existing lo`. -/
def withMinimum (lo : Int) (s : Json) : Json :=
  let v := match getIntProp "minimum" s with
    | some prev => max prev lo
    | none => lo
  setProp "minimum" (.num (JsonNumber.fromInt v)) s

/-- Set or tighten `"maximum"` to `min existing hi`. -/
def withMaximum (hi : Int) (s : Json) : Json :=
  let v := match getIntProp "maximum" s with
    | some prev => min prev hi
    | none => hi
  setProp "maximum" (.num (JsonNumber.fromInt v)) s

/-- Set or tighten `"minLength"` to `max existing n`. -/
def withMinLength (n : Nat) (s : Json) : Json :=
  let v := match getNatProp "minLength" s with
    | some prev => max prev n
    | none => n
  setProp "minLength" (.num (JsonNumber.fromNat v)) s

/-- Set or tighten `"maxLength"` to `min existing n`. -/
def withMaxLength (n : Nat) (s : Json) : Json :=
  let v := match getNatProp "maxLength" s with
    | some prev => min prev n
    | none => n
  setProp "maxLength" (.num (JsonNumber.fromNat v)) s

/-- Set or tighten `"minItems"` to `max existing n`. -/
def withMinItems (n : Nat) (s : Json) : Json :=
  let v := match getNatProp "minItems" s with
    | some prev => max prev n
    | none => n
  setProp "minItems" (.num (JsonNumber.fromNat v)) s

/-- Set or tighten `"maxItems"` to `min existing n`. -/
def withMaxItems (n : Nat) (s : Json) : Json :=
  let v := match getNatProp "maxItems" s with
    | some prev => min prev n
    | none => n
  setProp "maxItems" (.num (JsonNumber.fromNat v)) s

/-- Attach `"default": d` to a field's schema. -/
def withDefault (d : Json) (s : Json) : Json :=
  setProp "default" d s

/-- Build a JSON Schema object definition from model metadata. -/
def object (title : String) (props : List (String × Json)) (required : List String)
    (additionalProperties : Bool) (includeDraft : Bool := false) : Json :=
  let base : List (String × Json) :=
    [ ("title", .str title)
    , ("type", .str "object")
    , ("properties", Json.mkObj props)
    , ("additionalProperties", .bool additionalProperties)
    ]
  let withReq :=
    if required.isEmpty then base
    else base ++ [("required", .arr (required.map Json.str).toArray)]
  let full :=
    if includeDraft then ("$schema", .str draft202012) :: withReq
    else withReq
  Json.mkObj full

end Leandantic.JsonSchema
