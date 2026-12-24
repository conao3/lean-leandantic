import Leandantic.Certified

/-!
# `derive_leandantic`: the per-type API

Generates the same functions for a hand-written `Model` instance as the DSL
generates for a declared model.
-/

namespace Leandantic
open Lean

/-- `derive_leandantic T` adds `T.validate`, `T.validateJson`, `T.validateJsonWith`,
`T.validateJsonWithOptions`, `T.validateVerified`, `T.dumpJsonValue`, `T.dumpJson`,
`T.dumpVerified?`, `T.jsonSchema` and `T.jsonSchemaString`. -/
macro "derive_leandantic " t:ident : command => do
  let mk (s : Name) := mkIdent (t.getId ++ s)
  `(def $(mk `validate) (j : Lean.Json) : Except Leandantic.ValidationError $t :=
      Leandantic.Model.validate j
    def $(mk `validateJson) (s : String) (opts : Leandantic.JsonInputOptions := {}) :
        Except Leandantic.ValidationError $t :=
      Leandantic.Model.validateJson s opts
    def $(mk `validateJsonWith) (lim : Leandantic.JsonLimits) (s : String) :
        Except Leandantic.ValidationError $t :=
      Leandantic.Model.validateJsonWith lim s
    def $(mk `validateJsonWithOptions) (opts : Leandantic.JsonInputOptions) (s : String) :
        Except Leandantic.ValidationError $t :=
      Leandantic.Model.validateJsonWithOptions opts s
    def $(mk `validateVerified) (s : String) : Except Leandantic.ValidationError $t :=
      Leandantic.VerifiedJson.validateVerified s
    def $(mk `dumpJsonValue) (a : $t) : Lean.Json := Leandantic.Model.dumpJsonValue a
    def $(mk `dumpJson) (a : $t) : String := Leandantic.Model.dumpJson a
    def $(mk `dumpVerified?) (a : $t) : Option String := Leandantic.Model.dumpVerified? a
    def $(mk `jsonSchema) : Lean.Json := Leandantic.Model.jsonSchema (α := $t)
    def $(mk `jsonSchemaString) : String := Leandantic.Model.jsonSchemaString (α := $t))

end Leandantic
