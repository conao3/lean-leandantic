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

Each line is `field : codec [:= default]`. The field's Lean type is read off the
codec (`Codec.nat.atLeast 18 : Codec {n : Nat // 18 <= n}`), so names and
constraints are written exactly once. The command expands to

* `structure User` (fields typed by their codecs, defaults as structure defaults),
* `User.schema : ObjCodec User User` built from `field` / `fieldD`,
* `instance : Model User` and a proved `instance User.lawfulModel : LawfulModel User`,
* `User.validate`, `User.validateJson`, `User.dumpJsonValue`, `User.dumpJson`,
* theorems `User.validate_dumpJsonValue`, `User.dump_keys`, `User.validate_ignores_unknown`.

A constraint is a `Subtype`, so its proof is `u.age.property : 18 <= u.age.val`.
Nested models use `Codec.model T`, lists `Codec.list c`, optional values
`Codec.option c := none`. It works inside namespaces.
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

declare_syntax_cat leandantic_field

/-- One model field: `name : codec` or `name : codec := default`. -/
syntax withPosition(ident " : " term (" := " term)?) : leandantic_field

/-- Declare a model: structure, schema, `Model`/`LawfulModel` instances and the API. -/
syntax (docComment)? "leandantic_model " ident " where"
  many1Indent(ppLine leandantic_field) : command

macro_rules
  | `($[$doc?:docComment]? leandantic_model $t:ident where $fs:leandantic_field*) => do
    let tn := t.getId
    let mk (s : Name) : Ident := mkIdent (tn ++ s)
    let mut names : Array Ident := #[]
    let mut tys : Array Term := #[]
    let mut defs : Array (Option Term) := #[]
    let mut flds : Array Term := #[]
    let mut keys : Array Term := #[]
    for f in fs do
      match f with
      | `(leandantic_field| $n:ident : $c:term $[:= $d?]?) =>
        let key := n.getId.eraseMacroScopes.toString (escape := false)
        let getter ← `(fun (s : $t) => $(mk n.getId) s)
        let fld ← match d? with
          | some d => `(Leandantic.fieldD $(quote key) ($c) ($d) $getter)
          | none => `(Leandantic.field $(quote key) ($c) $getter)
        names := names.push n
        tys := tys.push (← `(codec_type% ($c)))
        defs := defs.push d?
        flds := flds.push fld
        keys := keys.push (quote key)
      | _ => Macro.throwUnsupported
    if flds.isEmpty then Macro.throwError "leandantic_model: at least one field is required"
    let mut body ← `($(mk `mk) <$> $(flds[0]!))
    for fld in flds[1:] do
      body ← `($body <*> $fld)
    let keyList ← `([$keys,*])
    let schema := mk `schema
    let title : Term := quote (tn.eraseMacroScopes.toString (escape := false))
    `($[$doc?:docComment]? structure $t:ident where
        $[$names:ident : $tys $[:= $defs]?]*
      def $schema : Leandantic.ObjCodec $t $t := $body
      instance : Leandantic.Model $t := ⟨$title, $schema⟩
      instance $(mk `lawfulModel):ident : Leandantic.LawfulModel $t := by leandantic_lawful $schema
      derive_leandantic $t
      /-- Round trip on `Lean.Json` values. -/
      theorem $(mk `validate_dumpJsonValue) (a : $t) :
          $(mk `validate) ($(mk `dumpJsonValue) a) = .ok a :=
        Leandantic.Model.validate_dumpJsonValue a
      /-- Dumping emits exactly the declared keys, in order. -/
      theorem $(mk `dump_keys) (a : $t) : (($schema).encode a).map Prod.fst = $keyList :=
        ($schema).encode_keys a
      /-- Keys that the model does not declare never change the validation result. -/
      theorem $(mk `validate_ignores_unknown) (kvs : Std.TreeMap.Raw String Lean.Json compare)
          (hwf : kvs.WF) (k : String) (v : Lean.Json) (hk : k ∉ $keyList) :
          $(mk `validate) (.obj (kvs.insert k v)) = $(mk `validate) (.obj kvs) :=
        Leandantic.Model.validate_insert_unknown kvs hwf k v hk)

end Leandantic
