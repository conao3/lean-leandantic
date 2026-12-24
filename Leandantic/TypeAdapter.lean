import Leandantic.DSL

namespace Leandantic
open Lean

/-- Validate directly with a codec: the wire value need not be a JSON object. -/
structure TypeAdapter (α : Type) where
  codec : Codec α
  title : String := "Value"
  strict : Bool := false
  input : JsonInputOptions := {}

namespace TypeAdapter

/-- Generic constructor for contexts where the default dictionary is a parameter.
A `LawfulDefaultCodec α` instance supplies the round-trip laws. -/
abbrev fromDefault (α : Type) [DefaultCodec α] : TypeAdapter α :=
  { codec := DefaultCodec.codec }

/-- Replace the title of error reports. -/
abbrev withTitle (a : TypeAdapter α) (title : String) : TypeAdapter α := { a with title }

/-- Turn strict decoding on, or off with `false`. -/
abbrev withStrict (a : TypeAdapter α) (strict : Bool := true) : TypeAdapter α := { a with strict }

/-- Replace the limits and duplicate-key policy for JSON text. -/
abbrev withInput (a : TypeAdapter α) (input : JsonInputOptions) : TypeAdapter α := { a with input }

/-- Use the same type-to-codec mapping as the model DSL. The elaborated codec's
combinators are visible to instance search for round-trip laws. -/
syntax (name := typeAdapterOfType) "TypeAdapter.ofType " term:max : term

private def defaultInput : JsonInputOptions := {}

@[term_elab typeAdapterOfType] def elabOfType : Lean.Elab.Term.TermElab := fun stx expected => do
  let type ← Lean.Elab.Term.elabType stx[1]
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let codec ← materializeDefaultCodec (← Lean.instantiateMVars type)
  let res ← Lean.Meta.mkAppOptM ``TypeAdapter.mk #[some type, some codec,
    some (Lean.mkStrLit "Value"), some (Lean.mkConst ``Bool.false), some (Lean.mkConst ``defaultInput)]
  Lean.Elab.Term.ensureHasType expected res

def validate (a : TypeAdapter α) (j : Json) : Except ValidationError α :=
  ((if a.strict then a.codec.decodeStrict else a.codec.decode) #[] j).toExcept a.title

def validateJson (a : TypeAdapter α) (s : String) : Except ValidationError α :=
  match a.input.parse s with
  | .ok j => a.validate j
  | .error e => .error { title := a.title, errors := #[e] }

def dumpJsonValue (a : TypeAdapter α) (v : α) : Json := a.codec.encode v
def dumpJson (a : TypeAdapter α) (v : α) : String := JsonOutput.render (a.dumpJsonValue v)
def jsonSchema (a : TypeAdapter α) : Json :=
  JsonSchema.setProp "$schema" (.str JsonSchema.draft202012) a.codec.jsonSchema

/-- Pretty-printed JSON Schema string. -/
def jsonSchemaString (a : TypeAdapter α) : String := JsonOutput.render a.jsonSchema (pretty := true)

/-- The verified compact parser is available explicitly. This does not use the
adapter's standard-parser options. -/
def validateVerified (a : TypeAdapter α) (s : String) : Except ValidationError α :=
  VerifiedJson.validateWith a.title a.validate s

theorem validate_dumpJsonValue_of_valid (a : TypeAdapter α) [Codec.On a.codec]
    (v : α) (h : a.codec.Valid v) : a.validate (a.dumpJsonValue v) = .ok v := by
  unfold validate dumpJsonValue
  cases a.strict <;> simp [Codec.On.lax v h, Codec.On.strict v h, Validated.toExcept]

/-- A lawful codec needs no per-value validity assumption in either mode. -/
theorem validate_dumpJsonValue (a : TypeAdapter α) [Codec.Lawful a.codec] [Codec.LawfulStrict a.codec]
    (v : α) : a.validate (a.dumpJsonValue v) = .ok v := by
  unfold validate dumpJsonValue
  cases a.strict <;> simp [Codec.Lawful.roundTrip, Codec.LawfulStrict.roundTripStrict, Validated.toExcept]

/-- Standard text round trips require the bounded parser to accept the dump. -/
theorem validateJson_dumpJson_of_valid (a : TypeAdapter α) [Codec.On a.codec]
    (v : α) (hv : a.codec.Valid v)
    (hp : a.input.parse (a.dumpJson v) = .ok (a.dumpJsonValue v)) :
    a.validateJson (a.dumpJson v) = .ok v := by
  rw [validateJson, hp]
  exact a.validate_dumpJsonValue_of_valid v hv

/-- Kernel-checked text round trip without assuming anything about Lean's parser. -/
theorem validateVerified_of_dumpJsonValue (a : TypeAdapter α) [Codec.On a.codec]
    (v : α) (hv : a.codec.Valid v) (j : VerifiedJson.VJson) (hj : j.Supported)
    (he : j.toJson = a.dumpJsonValue v) : a.validateVerified (VerifiedJson.print j) = .ok v := by
  rw [validateVerified, VerifiedJson.validateWith, VerifiedJson.parseJson_print j hj, he]
  exact a.validate_dumpJsonValue_of_valid v hv

/-- Serialize a top-level value via the verified subset. -/
def dumpVerified? (a : TypeAdapter α) (v : α) : Option String :=
  VerifiedJson.dump? (a.dumpJsonValue v)

/-- Valid values round-trip in both strict and lax modes. -/
theorem validateVerified_dumpVerified_of_valid (a : TypeAdapter α) [Codec.On a.codec]
    (v : α) (hv : a.codec.Valid v) {s : String} (h : a.dumpVerified? v = some s) :
    a.validateVerified s = .ok v := by
  rw [validateVerified, VerifiedJson.validateWith, VerifiedJson.parseJson_dump h]
  exact a.validate_dumpJsonValue_of_valid v hv

theorem validateVerified_dumpVerified (a : TypeAdapter α)
    [Codec.Lawful a.codec] [Codec.LawfulStrict a.codec]
    (v : α) {s : String} (h : a.dumpVerified? v = some s) :
    a.validateVerified s = .ok v := by
  rw [validateVerified, VerifiedJson.validateWith, VerifiedJson.parseJson_dump h]
  exact a.validate_dumpJsonValue v

end TypeAdapter
end Leandantic
