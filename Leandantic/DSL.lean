import Lean.Elab.SyntheticMVars
import Leandantic.Model

/-!
# `leandantic_model`: declare a model once

```
leandantic_model User where
  name  : Codec.string
  age   : Codec.nat.atLeast 18
  admin : Codec.bool := false
```

Optional features on the same declaration:
- **Aliases**: `firstName as "first_name" : Codec.string` (controls input key,
  output key, error location, and JSON Schema property name; duplicate keys are
  rejected at compile time).
- **Model options**: `(strict := true)`, `(extra := .forbid)`, or both.
- **Cross-field checks**: `check "code" (fun m => ...) "message"` clauses after
  fields. Models without `check` get an unconditional `LawfulModel` instance;
  models with `check` get unconditional soundness (`validate_checks_pass`) and
  conditional round-trip (`validate_dumpJsonValue_of_valid`), reflecting the
  proof boundary when a check is not carried in the structure's type.
-/

namespace Leandantic
open Lean Elab Term Meta

/-- `codec_type% c` is the value type `α` of a codec `c : Codec α`. -/
syntax (name := codecTypeStx) "codec_type% " term:max : term

@[term_elab codecTypeStx] def elabCodecType : TermElab := fun stx _ => do
  let e ← elabTerm stx[1] none
  synthesizeSyntheticMVarsNoPostponing
  let ty ← whnf (← instantiateMVars (← inferType e))
  if ty.isAppOfArity ``Codec 1 then
    return ty.appArg!
  else
    throwError "codec_type%: expected a term of type `Leandantic.Codec _`, got{indentExpr ty}"

declare_syntax_cat leandantic_opt
syntax ident " := " term : leandantic_opt

declare_syntax_cat leandantic_item

/-- One model field: `name [as "alias"] : codec [:= default]`. -/
syntax withPosition(ident (&"as" str)? " : " term (" := " term)?) : leandantic_item

/-- One cross-field validation check: `where "code" : pred => "message"`. -/
syntax withPosition("where " str " : " term " => " str) : leandantic_item

/-- Declare a model: structure, schema, `Model`/`LawfulModel` instances, JSON Schema and API. -/
syntax (docComment)? "leandantic_model " ident ("(" leandantic_opt,+ ")")? " where"
  many1Indent(ppLine leandantic_item) : command

macro_rules
  | `($[$doc?:docComment]? leandantic_model $t:ident $[($opts:leandantic_opt,*)]? where $items:leandantic_item*) => do
    let tn := t.getId
    let mk (s : Name) : Ident := mkIdent (tn ++ s)
    let mut isStrict := false
    let mut forbidExtra := false
    if let some optArr := opts then
      for opt in optArr.getElems do
        match opt with
        | `(leandantic_opt| $k:ident := $v:term) =>
          match k.getId.eraseMacroScopes with
          | `strict =>
            match v with
            | `(true) => isStrict := true
            | `(false) => isStrict := false
            | _ => Macro.throwErrorAt v "leandantic_model: `strict` must be `true` or `false`"
          | `extra =>
            match v with
            | `(.forbid) => forbidExtra := true
            | `(.ignore) => forbidExtra := false
            | _ => Macro.throwErrorAt v "leandantic_model: `extra` must be `.ignore` or `.forbid`"
          | other => Macro.throwErrorAt k s!"leandantic_model: unknown option `{other}` (expected `strict` or `extra`)"
        | _ => Macro.throwUnsupported
    let mut names : Array Ident := #[]
    let mut tys : Array Term := #[]
    let mut defs : Array (Option Term) := #[]
    let mut flds : Array Term := #[]
    let mut keys : Array Term := #[]
    let mut seenKeys : Array (String × String) := #[]
    let mut checkTerms : Array Term := #[]
    for item in items do
      match item with
      | `(leandantic_item| $n:ident $[as $alias?]? : $c:term $[:= $d?]?) =>
        let fieldName := n.getId.eraseMacroScopes.toString (escape := false)
        let key := match alias? with
          | some s => s.getString
          | none => fieldName
        if let some (_, prevField) := seenKeys.find? (fun kv => kv.1 == key) then
          Macro.throwErrorAt item
            s!"leandantic_model: duplicate JSON key \"{key}\" (collision between fields `{prevField}` and `{fieldName}`)"
        seenKeys := seenKeys.push (key, fieldName)
        let getter ← `(fun (s : $t) => $(mk n.getId) s)
        let codecTerm ← if isStrict then `(Leandantic.Codec.strict ($c)) else `($c)
        let fld ← match d? with
          | some d => `(Leandantic.fieldD $(quote key) $codecTerm ($d) $getter)
          | none => `(Leandantic.field $(quote key) $codecTerm $getter)
        names := names.push n
        tys := tys.push (← `(codec_type% ($c)))
        defs := defs.push d?
        flds := flds.push fld
        keys := keys.push (quote key)
      | `(leandantic_item| where $code:str : $pred:term => $msg:str) =>
        let chk ← `(Leandantic.ModelCheck.ofPred (α := $t) ($pred) (Leandantic.ErrorCode.custom $code) (fun _ => $msg))
        checkTerms := checkTerms.push chk
      | _ => Macro.throwUnsupported
    if flds.isEmpty then Macro.throwError "leandantic_model: at least one field is required"
    let mut body ← `($(mk `mk) <$> $(flds[0]!))
    for fld in flds[1:] do
      body ← `($body <*> $fld)
    let keyList ← `([$keys,*])
    let schema := mk `schema
    let title : Term := quote (tn.eraseMacroScopes.toString (escape := false))
    if checkTerms.isEmpty then
      let finalBody ← if forbidExtra then `(($body).forbidExtra) else pure body
      if forbidExtra then
        `($[$doc?:docComment]? structure $t:ident where
            $[$names:ident : $tys $[:= $defs]?]*
          def $schema : Leandantic.ObjCodec $t $t := $finalBody
          instance : Leandantic.Model $t := ⟨$title, $schema⟩
          instance $(mk `lawfulModel):ident : Leandantic.LawfulModel $t := by leandantic_lawful $schema
          derive_leandantic $t
          /-- Round trip on `Lean.Json` values. -/
          theorem $(mk `validate_dumpJsonValue) (a : $t) :
              $(mk `validate) ($(mk `dumpJsonValue) a) = .ok a :=
            Leandantic.Model.validate_dumpJsonValue a
          /-- Dumping emits exactly the declared JSON keys, in order. -/
          theorem $(mk `dump_keys) (a : $t) : (($schema).encode a).map Prod.fst = $keyList :=
            ($schema).encode_keys a
          /-- Keys that the model does not declare are rejected with `extra_forbidden`. -/
          theorem $(mk `validate_rejects_unknown) (kvs : Std.TreeMap.Raw String Lean.Json compare)
              (hwf : kvs.WF) (k : String) (v : Lean.Json) (hk : k ∉ $keyList) :
              ∃ e, $(mk `validate) (.obj (kvs.insert k v)) = .error e ∧
                   Leandantic.ErrorCode.extraForbidden ∈ e.codes :=
            Leandantic.Model.validate_rejects_unknown kvs hwf k v hk)
      else
        `($[$doc?:docComment]? structure $t:ident where
            $[$names:ident : $tys $[:= $defs]?]*
          def $schema : Leandantic.ObjCodec $t $t := $finalBody
          instance : Leandantic.Model $t := ⟨$title, $schema⟩
          instance $(mk `lawfulModel):ident : Leandantic.LawfulModel $t := by leandantic_lawful $schema
          derive_leandantic $t
          /-- Round trip on `Lean.Json` values. -/
          theorem $(mk `validate_dumpJsonValue) (a : $t) :
              $(mk `validate) ($(mk `dumpJsonValue) a) = .ok a :=
            Leandantic.Model.validate_dumpJsonValue a
          /-- Dumping emits exactly the declared JSON keys, in order. -/
          theorem $(mk `dump_keys) (a : $t) : (($schema).encode a).map Prod.fst = $keyList :=
            ($schema).encode_keys a
          /-- Keys that the model does not declare never change the validation result. -/
          theorem $(mk `validate_ignores_unknown) (kvs : Std.TreeMap.Raw String Lean.Json compare)
              (hwf : kvs.WF) (k : String) (v : Lean.Json) (hk : k ∉ $keyList) :
              $(mk `validate) (.obj (kvs.insert k v)) = $(mk `validate) (.obj kvs) :=
            Leandantic.Model.validate_insert_unknown kvs hwf k v hk)
    else
      let baseSchema := mk `baseSchema
      let checksIdent := mk `checks
      let chkList ← `([$checkTerms,*])
      let baseBody ← if forbidExtra then `(($body).forbidExtra) else pure body
      if forbidExtra then
        `($[$doc?:docComment]? structure $t:ident where
            $[$names:ident : $tys $[:= $defs]?]*
          def $baseSchema : Leandantic.ObjCodec $t $t := $baseBody
          def $checksIdent : Leandantic.ModelCheck $t := Leandantic.ModelCheck.all $chkList
          def $schema : Leandantic.ObjCodec $t $t := ($baseSchema).withCheck $checksIdent
          instance : Leandantic.Model $t := ⟨$title, $schema⟩
          derive_leandantic $t
          /-- Soundness: any accepted value satisfies all cross-field checks. -/
          theorem $(mk `validate_checks_ok) {j : Lean.Json} {a : $t}
              (h : $(mk `validate) j = .ok a) : ($checksIdent).check #[] a = #[] :=
            Leandantic.Model.validate_withCheck_ok rfl h
          /-- Conditional round trip: any value passing the cross-field checks round-trips on `Lean.Json`. -/
          theorem $(mk `validate_dumpJsonValue_of_valid) (a : $t)
              (ha : ($checksIdent).Passes a) :
              $(mk `validate) ($(mk `dumpJsonValue) a) = .ok a := by
            apply Leandantic.Model.validate_dumpJsonValue_when (P := ($checksIdent).Passes)
            · show Leandantic.ObjCodec.RoundTripWhen (($baseSchema).withCheck $checksIdent) ($checksIdent).Passes id
              apply Leandantic.ObjCodec.RoundTripWhen.withCheck'
              unfold $baseSchema:ident
              leandantic_roundtrip
            · show List.Nodup (Leandantic.ObjCodec.keys $schema)
              decide
            · exact ha
          /-- Dumping emits exactly the declared JSON keys, in order. -/
          theorem $(mk `dump_keys) (a : $t) : (($schema).encode a).map Prod.fst = $keyList :=
            ($schema).encode_keys a
          /-- Keys that the model does not declare are rejected with `extra_forbidden`. -/
          theorem $(mk `validate_rejects_unknown) (kvs : Std.TreeMap.Raw String Lean.Json compare)
              (hwf : kvs.WF) (k : String) (v : Lean.Json) (hk : k ∉ $keyList) :
              ∃ e, $(mk `validate) (.obj (kvs.insert k v)) = .error e ∧
                   Leandantic.ErrorCode.extraForbidden ∈ e.codes :=
            Leandantic.Model.validate_rejects_unknown kvs hwf k v hk)
      else
        `($[$doc?:docComment]? structure $t:ident where
            $[$names:ident : $tys $[:= $defs]?]*
          def $baseSchema : Leandantic.ObjCodec $t $t := $baseBody
          def $checksIdent : Leandantic.ModelCheck $t := Leandantic.ModelCheck.all $chkList
          def $schema : Leandantic.ObjCodec $t $t := ($baseSchema).withCheck $checksIdent
          instance : Leandantic.Model $t := ⟨$title, $schema⟩
          derive_leandantic $t
          /-- Soundness: any accepted value satisfies all cross-field checks. -/
          theorem $(mk `validate_checks_ok) {j : Lean.Json} {a : $t}
              (h : $(mk `validate) j = .ok a) : ($checksIdent).check #[] a = #[] :=
            Leandantic.Model.validate_withCheck_ok rfl h
          /-- Conditional round trip: any value passing the cross-field checks round-trips on `Lean.Json`. -/
          theorem $(mk `validate_dumpJsonValue_of_valid) (a : $t)
              (ha : ($checksIdent).Passes a) :
              $(mk `validate) ($(mk `dumpJsonValue) a) = .ok a := by
            apply Leandantic.Model.validate_dumpJsonValue_when (P := ($checksIdent).Passes)
            · show Leandantic.ObjCodec.RoundTripWhen (($baseSchema).withCheck $checksIdent) ($checksIdent).Passes id
              apply Leandantic.ObjCodec.RoundTripWhen.withCheck'
              unfold $baseSchema:ident
              leandantic_roundtrip
            · show List.Nodup (Leandantic.ObjCodec.keys $schema)
              decide
            · exact ha
          /-- Dumping emits exactly the declared JSON keys, in order. -/
          theorem $(mk `dump_keys) (a : $t) : (($schema).encode a).map Prod.fst = $keyList :=
            ($schema).encode_keys a)

end Leandantic
