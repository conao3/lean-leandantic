import Lean.Elab.Command
import Lean.Elab.SyntheticMVars
import Leandantic.StringMap
import Leandantic.Formats
import Leandantic.Derive

/-!
# `model` and `leandantic_model`: declare a model once

Enable `model` with `open scoped Leandantic.Syntax` (or use `leandantic_model`
directly without opening the syntax namespace):

```
open scoped Leandantic.Syntax

model User (derive := true) where
  name  : String (minLength := 1)
  age   : Nat (ge := 18) (le := 120)
  admin : Bool := false
```

Optional features on the same declaration:
- **Type shorthand and explicit codecs**: `DefaultCodec`-backed types (`String`,
  `Nat`, `Int`, `Bool`, `Lean.JsonNumber`, nested models, `List`, `Option`,
  `StringMap`), or explicit `Codec` expressions. `Nat` and `Int` take
  `(ge := ...)` and `(le := ...)`; `String` and `List` take `(minLength := ...)`
  and `(maxLength := ...)`. Bounds are constant expressions.
- **Aliases**: `firstName as "first_name" : String` (controls input key, output
  key, error location, and JSON Schema property name; duplicate keys are
  rejected at compile time).
- **Model options**: `(strict := true)`, `(extra := .forbid)`, `(derive := true)`
  (deriving `Repr` and `BEq`) or `(derive := [Repr, DecidableEq])` with an
  explicit class list, or any combination.
- **Doc comments**: `/-- ... -/` before a field documents the structure field.
- **Cross-field checks**: `where "code" [at field] : (fun m => ...) => "message"`
  clauses after fields (`at field` attaches errors to that field's wire key).
  Models whose fields have unconditional laws and no `where` checks get a
  `LawfulModel` instance; models with `where` get proof-carrying validation
  (`validateChecked`, `validateJsonChecked`, `validateVerifiedChecked`), a
  `T.Checked` codec for nesting, and conditional round-trip
  (`validate_dumpJsonValue_of_valid`).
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

/-- Type shorthand is opt-in through instances; explicit codec expressions still
work and always take precedence over the shorthand. -/
class DefaultCodec (α : Type) where
  codec : Codec α

instance : DefaultCodec String := ⟨Codec.string⟩
instance : DefaultCodec Nat := ⟨Codec.nat⟩
instance : DefaultCodec Int := ⟨Codec.int⟩
instance : DefaultCodec Bool := ⟨Codec.bool⟩
instance : DefaultCodec Lean.JsonNumber := ⟨Codec.decimal⟩
instance [DefaultCodec α] : DefaultCodec (List α) := ⟨Codec.list DefaultCodec.codec⟩
instance [DefaultCodec α] : DefaultCodec (Option α) := ⟨Codec.option DefaultCodec.codec⟩
instance [DefaultCodec α] : DefaultCodec (StringMap α) := ⟨Codec.stringMap DefaultCodec.codec⟩
instance (priority := low) DefaultCodec.ofModel [Model α] : DefaultCodec α := ⟨Codec.model α⟩

/-- The default codec satisfies both round-trip laws. Use this in contexts where
`α` is a parameter and its codec is not visible to instance search. -/
class LawfulDefaultCodec (α : Type) [DefaultCodec α] : Prop where
  lawful : Codec.Lawful (DefaultCodec.codec (α := α))
  lawfulStrict : Codec.LawfulStrict (DefaultCodec.codec (α := α))

/-- The default codec never dumps `null`, as required inside `Option`. -/
class NonNullDefaultCodec (α : Type) [DefaultCodec α] : Prop where
  nonNull : Codec.NonNull (DefaultCodec.codec (α := α))

instance [DefaultCodec α] [h : LawfulDefaultCodec α] : Codec.Lawful (DefaultCodec.codec (α := α)) :=
  h.lawful
instance [DefaultCodec α] [h : LawfulDefaultCodec α] :
    Codec.LawfulStrict (DefaultCodec.codec (α := α)) := h.lawfulStrict
instance [DefaultCodec α] [h : NonNullDefaultCodec α] : Codec.NonNull (DefaultCodec.codec (α := α)) :=
  h.nonNull

instance : LawfulDefaultCodec String := ⟨inferInstanceAs (Codec.Lawful Codec.string), inferInstanceAs (Codec.LawfulStrict Codec.string)⟩
instance : LawfulDefaultCodec Nat := ⟨inferInstanceAs (Codec.Lawful Codec.nat), inferInstanceAs (Codec.LawfulStrict Codec.nat)⟩
instance : LawfulDefaultCodec Int := ⟨inferInstanceAs (Codec.Lawful Codec.int), inferInstanceAs (Codec.LawfulStrict Codec.int)⟩
instance : LawfulDefaultCodec Bool := ⟨inferInstanceAs (Codec.Lawful Codec.bool), inferInstanceAs (Codec.LawfulStrict Codec.bool)⟩
instance : LawfulDefaultCodec Lean.JsonNumber :=
  ⟨inferInstanceAs (Codec.Lawful Codec.decimal), inferInstanceAs (Codec.LawfulStrict Codec.decimal)⟩
instance [DefaultCodec α] [LawfulDefaultCodec α] : LawfulDefaultCodec (List α) :=
  ⟨inferInstanceAs (Codec.Lawful (Codec.list DefaultCodec.codec)),
    inferInstanceAs (Codec.LawfulStrict (Codec.list DefaultCodec.codec))⟩
instance [DefaultCodec α] [LawfulDefaultCodec α] [NonNullDefaultCodec α] : LawfulDefaultCodec (Option α) :=
  ⟨inferInstanceAs (Codec.Lawful (Codec.option DefaultCodec.codec)),
    inferInstanceAs (Codec.LawfulStrict (Codec.option DefaultCodec.codec))⟩
instance [DefaultCodec α] [LawfulDefaultCodec α] : LawfulDefaultCodec (StringMap α) :=
  ⟨inferInstanceAs (Codec.Lawful (Codec.stringMap DefaultCodec.codec)),
    inferInstanceAs (Codec.LawfulStrict (Codec.stringMap DefaultCodec.codec))⟩
instance (priority := low) [Model α] [LawfulModel α] : LawfulDefaultCodec α :=
  ⟨inferInstanceAs (Codec.Lawful (Codec.model α)), inferInstanceAs (Codec.LawfulStrict (Codec.model α))⟩

instance : NonNullDefaultCodec String := ⟨inferInstanceAs (Codec.NonNull Codec.string)⟩
instance : NonNullDefaultCodec Nat := ⟨inferInstanceAs (Codec.NonNull Codec.nat)⟩
instance : NonNullDefaultCodec Int := ⟨inferInstanceAs (Codec.NonNull Codec.int)⟩
instance : NonNullDefaultCodec Bool := ⟨inferInstanceAs (Codec.NonNull Codec.bool)⟩
instance : NonNullDefaultCodec Lean.JsonNumber := ⟨inferInstanceAs (Codec.NonNull Codec.decimal)⟩
instance [DefaultCodec α] : NonNullDefaultCodec (List α) :=
  ⟨inferInstanceAs (Codec.NonNull (Codec.list DefaultCodec.codec))⟩
instance [DefaultCodec α] : NonNullDefaultCodec (StringMap α) :=
  ⟨inferInstanceAs (Codec.NonNull (Codec.stringMap DefaultCodec.codec))⟩
instance (priority := low) [Model α] : NonNullDefaultCodec α :=
  ⟨inferInstanceAs (Codec.NonNull (Codec.model α))⟩

/-- Normalize the dictionaries chosen for type shorthand to expose the codec
combinators to typeclass search, including inside collections. -/
def materializeDefaultCodec (type : Expr) : MetaM Expr := do
  let h ← synthInstance (← mkAppM ``DefaultCodec #[type])
  let projected := mkApp2 (mkConst ``DefaultCodec.codec) type h
  Meta.transform projected (pre := fun term => do
    if term.isAppOfArity ``DefaultCodec.codec 2 then
      let dict ← whnf term.appArg!
      if dict.isAppOfArity ``DefaultCodec.mk 2 then return .visit dict.appArg!
    return .continue)

/-- Explain named bounds left on a type constructor that has no such argument.
Functions returning a codec may use these argument names freely. -/
private partial def rejectMisplacedBounds (stx : Syntax) : TermElabM Unit := do
  if let `($head:ident $args:term*) := stx then
    for arg in args do
      if let `(Lean.Parser.Term.namedArgument| ($k:ident := $_)) := arg then
        let key := k.getId.eraseMacroScopes
        if [`ge, `le, `minLength, `maxLength].contains key then
          let isType ← try
              withoutErrToSorry do
                forallTelescopeReducing (← inferType (← elabTerm head none)) fun xs result => do
                  let names ← xs.mapM fun x => return (← x.fvarId!.getDecl).userName
                  return result.isSort && !names.contains key
            catch _ => pure false
          if isType then
            throwErrorAt k "bound '{key}' does not apply to '{head}' here: bounds cover a field of type Nat, Int, String or List; use an explicit codec such as 'Codec.refine' or 'Codec.list (Codec.natRange lo hi)'"
  for child in stx.getArgs do rejectMisplacedBounds child

syntax (name := asCodecStx) "as_codec% " term:max : term
@[term_elab asCodecStx] def elabAsCodec : TermElab := fun stx _ => do
  rejectMisplacedBounds stx[1]
  let e ← elabTerm stx[1] none
  synthesizeSyntheticMVarsNoPostponing
  let ty ← whnf (← instantiateMVars (← inferType e))
  if ty.isAppOfArity ``Codec 1 then return e
  if ty.isSort then return ← materializeDefaultCodec e
  throwErrorAt stx[1] "expected a Codec or a type with a DefaultCodec instance"

/-- Elaborate an ordinary default first. For a refinement, recursively build the
subtype and ask the kernel to check its decidable predicate on the literal. -/
syntax (name := fieldDefaultStx) "field_default% " term:max : term

@[term_elab fieldDefaultStx] def elabFieldDefault : TermElab := fun stx expected => do
  let some ty := expected | throwError "field default needs an expected type"
  let d : Term := ⟨stx[1]⟩
  let rec expand (ty : Expr) (fuel : Nat) : TermElabM Term := do
    let fuel + 1 := fuel | return d
    let t ← whnf ty
    if t.isAppOfArity ``Subtype 2 then
      let inner ← expand t.appFn!.appArg! fuel
      `(by first | exact $d | exact ⟨$inner, by decide⟩)
    else pure d
  try
    withoutErrToSorry do
      let res ← elabTermEnsuringType (← expand ty 64) ty
      synthesizeSyntheticMVarsNoPostponing
      return res
  catch _ => throwErrorAt d "invalid field default: expected a value satisfying{indentExpr ty}"

/-- Emit the unconditional API only when all field codecs have both laws. -/
elab "leandantic_if_lawful " "[" cs:term,* "]" " then " yes:command " else " no:command : command => do
  let allLawful ← Lean.Elab.Command.liftTermElabM do
    for c in cs.getElems do
      let e ← elabTerm c none
      synthesizeSyntheticMVarsNoPostponing
      for law in [``Codec.Lawful, ``Codec.LawfulStrict] do
        if (← synthInstance? (← mkAppM law #[e])).isNone then return false
    return true
  Lean.Elab.Command.elabCommand (if allLawful then yes else no)

/-- `check_bounds% loKey lo hiKey hi ty c` elaborates `c` after rejecting constant
bounds of type `ty` that evaluate to an empty range. -/
syntax (name := checkBoundsStx) "check_bounds% " str term:max str term:max ident term:max : term

@[term_elab checkBoundsStx] def elabCheckBounds : TermElab := fun stx expected => do
  let `(check_bounds% $loKey $lo $hiKey $hi $ty $c) := stx | throwUnsupportedSyntax
  let ty ← elabType ty
  let loExpr ← elabTermEnsuringType lo ty
  let hiExpr ← elabTermEnsuringType hi ty
  synthesizeSyntheticMVarsNoPostponing
  let ordered ← mkDecide (← mkAppM ``LE.le #[← instantiateMVars loExpr, ← instantiateMVars hiExpr])
  if (← withTransparency .all (whnf ordered)).isConstOf ``Bool.false then
    throwErrorAt lo "contradictory bounds: '{loKey.getString}' ({loExpr}) exceeds '{hiKey.getString}' ({hiExpr})"
  elabTerm c expected

/-- Value of an integer literal with an optional minus sign. -/
private def intLit? (v : Term) : Option Int :=
  match v with
  | `(-$n:num) => some (-Int.ofNat n.getNat)
  | `($n:num) => some (Int.ofNat n.getNat)
  | _ => none

/-- Lower the built-in field shorthand before ordinary codec elaboration.
Only applications of Nat, Int, String and List are special, so explicit codecs
and other type constructors retain Lean's normal argument syntax. -/
private def expandBounds (c : Term) (d? : Option Term) : MacroM Term := do
  let `($head:ident $args:term*) := c | return c
  let kind := head.getId.eraseMacroScopes
  let (loKey, hiKey) ← match kind with
    | `Nat | `Int => pure (`ge, `le)
    | `String | `List => pure (`minLength, `maxLength)
    | _ => return c
  let isNamed (arg : Term) := arg.raw.isOfKind ``Lean.Parser.Term.namedArgument
  if kind == `List && !args.any isNamed then return c
  let element? := if kind == `List then args[0]? else none
  if let some element := element? then
    if isNamed element then Macro.throwErrorAt element "expected the element type before the bounds"
  let mut lower : Option Term := none
  let mut upper : Option Term := none
  for arg in (if element?.isSome then args.extract 1 args.size else args) do
    let `(Lean.Parser.Term.namedArgument| ($k:ident := $v:term)) := arg
      | Macro.throwErrorAt arg s!"expected a named bound '({loKey} := ...)' or '({hiKey} := ...)'"
    let key := k.getId.eraseMacroScopes
    unless key == loKey || key == hiKey do
      Macro.throwErrorAt k s!"unknown bound '{key}', expected '{loKey}' or '{hiKey}'"
    if (if key == loKey then lower else upper).isSome then
      Macro.throwErrorAt k s!"duplicate bound '{key}'"
    if kind != `Int && (intLit? v).any (· < 0) then
      Macro.throwErrorAt v s!"bound '{key}' must be a natural number"
    if key == loKey then lower := some v else upper := some v
  let lowerLit := lower.bind intLit?
  let upperLit := upper.bind intLit?
  if let (some lo, some hi) := (lowerLit, upperLit) then
    if lo > hi then
      Macro.throwErrorAt c s!"contradictory bounds: '{loKey}' ({lo}) exceeds '{hiKey}' ({hi})"
  if let some d := d? then
    let measure := match kind with
      | `String => d.raw.isStrLit?.map (Int.ofNat ·.length)
      | `List => none
      | _ => intLit? d
    if let some n := measure then
      if let some lo := lowerLit then
        if n < lo then Macro.throwErrorAt d s!"invalid field default: violates '{loKey} := {lo}'"
      if let some hi := upperLit then
        if n > hi then Macro.throwErrorAt d s!"invalid field default: violates '{hiKey} := {hi}'"
  let element ← match element? with
    | some e => `(as_codec% ($e))
    | none => pure c
  match lower, upper with
  | some lo, some hi =>
    let range ← match kind with
      | `Nat => `(Leandantic.Codec.natRange ($lo) ($hi))
      | `Int => `(Leandantic.Codec.intRange ($lo) ($hi))
      | `String => `(Leandantic.Codec.lengthRange ($lo) ($hi))
      | _ => `(Leandantic.Codec.itemsRange $element ($lo) ($hi))
    if lowerLit.isSome && upperLit.isSome then return range
    let ty ← if kind == `Int then `(Int) else `(Nat)
    `(check_bounds% $(quote loKey.toString) ($lo) $(quote hiKey.toString) ($hi) $(⟨ty.raw⟩) ($range))
  | some lo, none => match kind with
    | `Nat => `(Leandantic.Codec.nat.atLeast ($lo))
    | `Int => `(Leandantic.Codec.int.intAtLeast ($lo))
    | `String => `(Leandantic.Codec.string.minLength ($lo))
    | _ => `(Leandantic.Codec.minItems (Leandantic.Codec.list $element) ($lo))
  | none, some hi => match kind with
    | `Nat => `(Leandantic.Codec.nat.atMost ($hi))
    | `Int => `(Leandantic.Codec.int.intAtMost ($hi))
    | `String => `(Leandantic.Codec.string.maxLength ($hi))
    | _ => `(Leandantic.Codec.maxItems (Leandantic.Codec.list $element) ($hi))
  | none, none => return c

declare_syntax_cat leandantic_opt
syntax ident " := " term : leandantic_opt

declare_syntax_cat leandantic_item

/-- One model field: `[/-- doc -/] name [as "alias"] : codec [:= default]`. -/
syntax withPosition((docComment)? ident (&"as" str)? " : " term (" := " term)?) : leandantic_item

/-- One cross-field validation check: `where "code" : pred => "message"`. -/
syntax withPosition("where " str (&"at" ident)? " : " term " => " str) : leandantic_item

/-- Declare a model: structure, schema, `Model`/`LawfulModel` instances, JSON Schema and API. -/
syntax (docComment)? "leandantic_model " ident ("(" leandantic_opt,+ ")")? " where"
  many1Indent(ppLine leandantic_item) : command

private def checkNotReservedField (reserved : List Name) (kind : String) (n : Ident) : MacroM Unit := do
  let fieldId := n.getId.eraseMacroScopes
  if reserved.contains fieldId then
    let fieldName := fieldId.toString (escape := false)
    Macro.throwErrorAt n
      s!"leandantic_model: field '{fieldName}' conflicts with a generated {kind}; rename the Lean field and preserve the JSON key with 'as \"{fieldName}\"'"

macro_rules
  | `($[$doc?:docComment]? leandantic_model $t:ident $[($opts:leandantic_opt,*)]? where $items:leandantic_item*) => do
    let tn := t.getId
    let mk (s : Name) : Ident := mkIdent (tn ++ s)
    let mut isStrict := false
    let mut forbidExtra := false
    let mut deriveClasses : Array Term := #[]
    let mut seenOptions : Array Name := #[]
    if let some optArr := opts then
      for opt in optArr.getElems do
        match opt with
        | `(leandantic_opt| $k:ident := $v:term) =>
          let option := k.getId.eraseMacroScopes
          if seenOptions.contains option then
            Macro.throwErrorAt k s!"leandantic_model: duplicate option '{option}'"
          seenOptions := seenOptions.push option
          match option with
          | `strict =>
            match v with
            | `(true) => isStrict := true
            | `(false) => isStrict := false
            | _ => Macro.throwErrorAt v "leandantic_model: `strict` must be `true` or `false`"
          | `derive =>
            match v with
            | `(true) => deriveClasses := #[← `(Repr), ← `(BEq)]
            | `(false) => deriveClasses := #[]
            | `([$classes:ident,*]) => deriveClasses := classes.getElems.map fun c => ⟨c.raw⟩
            | _ => Macro.throwErrorAt v "leandantic_model: `derive` must be `true`, `false` or a list of class names"
          | `extra =>
            match v with
            | `(.forbid) => forbidExtra := true
            | `(.ignore) => forbidExtra := false
            | _ => Macro.throwErrorAt v "leandantic_model: `extra` must be `.ignore` or `.forbid`"
          | other => Macro.throwErrorAt k s!"leandantic_model: unknown option `{other}` (expected `strict`, `extra`, or `derive`)"
        | _ => Macro.throwUnsupported
    let mut helperDecls : Array Command := #[]
    let mut names : Array Ident := #[]
    let mut fieldDocs : Array (Option (TSyntax ``Lean.Parser.Command.docComment)) := #[]
    let mut tys : Array Term := #[]
    let mut defs : Array (Option Term) := #[]
    let mut flds : Array Term := #[]
    let mut keys : Array Term := #[]
    let mut codecs : Array Term := #[]
    let mut predicates : Array Term := #[]
    let mut fieldProofs : Array Term := #[]
    let mut lawfulProofs : Array Term := #[]
    let mut cursor ← `(ha)
    let mut seenKeys : Array (String × String) := #[]
    let reserved : List Name := [`mk, `rec, `recOn, `casesOn, `noConfusion, `noConfusionType,
      `toCtorIdx, `ctorIdx, `ctorElim, `below, `brecOn, `sizeOf_spec, `ext, `ext_iff, `beq,
      `baseSchema, `checks, `schema, `Valid, `schema_at_valid, `onModel, `lawfulModel, `validate,
      `validateJson, `validateJsonWith, `validateJsonWithOptions, `validateVerified, `dumpJsonValue,
      `dumpJson, `dumpVerified?,
      `jsonSchema, `jsonSchemaString, `validate_dumpJsonValue, `validate_dumpJsonValue_of_valid,
      `dump_keys, `validate_rejects_unknown, `validate_ignores_unknown, `validate_checks_ok]
    let checkReserved : List Name :=
      [`Meets, `Checked, `checks_iff, `validateChecked, `validateJsonChecked,
        `validateVerifiedChecked, `decidableMeets, `checkedCodec, `checkedDefaultCodec,
        `checkedNonNullDefaultCodec, `checkedLawful, `checkedLawfulStrict,
        `checkedLawfulDefaultCodec]
    let mut checkTerms : Array Term := #[]
    let mut conditions : Array Term := #[]
    for item in items do
      match item with
      | `(leandantic_item| $[$fieldDoc?:docComment]? $n:ident $[as $alias?]? : $c:term $[:= $d?]?) =>
        let fieldId := n.getId.eraseMacroScopes
        let fieldName := fieldId.toString (escape := false)
        checkNotReservedField reserved "name" n
        let key := match alias? with
          | some s => s.getString
          | none => fieldName
        if let some (_, prevField) := seenKeys.find? (fun kv => kv.1 == key) then
          Macro.throwErrorAt item
            s!"leandantic_model: duplicate JSON key \"{key}\" (collision between fields `{prevField}` and `{fieldName}`)"
        seenKeys := seenKeys.push (key, fieldName)
        let idx := names.size
        let getter ← `(fun (s : $t) => $(mk n.getId) s)
        let c ← expandBounds c d?
        let baseCodec ← `(as_codec% ($c))
        let codecExpr ← if isStrict then `(Leandantic.Codec.strict ($baseCodec)) else pure baseCodec
        let codecId := mkIdent (← Macro.addMacroScope (Name.mkSimple s!"fieldCodec_{idx}"))
        helperDecls := helperDecls.push (← `(abbrev $codecId := $codecExpr))
        let codecTerm : Term ← `($codecId)
        let fieldTy ← `(codec_type% $codecTerm)
        let d? ← match d? with
          | some d =>
            let defaultId := mkIdent (← Macro.addMacroScope (Name.mkSimple s!"fieldDefault_{idx}"))
            helperDecls := helperDecls.push (← `(abbrev $defaultId : $fieldTy := field_default% ($d)))
            pure (some (← `($defaultId)))
          | none => pure none
        let fld ← match d? with
          | some d => `(Leandantic.fieldDValidated $(quote key) $codecTerm ($d) $getter)
          | none => `(Leandantic.field $(quote key) $codecTerm $getter)
        codecs := codecs.push codecTerm
        predicates := predicates.push (← `(Leandantic.Codec.Valid $codecTerm ($(mk n.getId) a)))
        let h ← `(($cursor).1)
        let fp ← match d? with
          | some d => `(Leandantic.ObjCodec.At.fieldDValidated' $(quote key) $codecTerm ($d) $getter a $h b)
          | none => `(Leandantic.ObjCodec.At.field' $(quote key) $codecTerm $getter a $h b)
        fieldProofs := fieldProofs.push fp
        lawfulProofs := lawfulProofs.push (← match d? with
          | some d => `(Leandantic.ObjCodec.At.fieldDValidatedLawful $(quote key) $codecTerm ($d) $getter a b)
          | none => `(Leandantic.ObjCodec.At.fieldLawful $(quote key) $codecTerm $getter a b))
        fieldDocs := fieldDocs.push fieldDoc?
        cursor ← `(($cursor).2)
        names := names.push n
        tys := tys.push fieldTy
        defs := defs.push d?
        flds := flds.push fld
        keys := keys.push (quote key)
      | `(leandantic_item| where $code:str $[at $fieldName:ident]? : $pred:term => $msg:str) =>
        let codeStr := code.getString
        if ErrorCode.isBuiltinName codeStr then
          Macro.throwErrorAt code
            s!"leandantic_model: check code \"{codeStr}\" conflicts with a built-in ErrorCode; choose a custom code name"
        let loc ← match fieldName with
          | none => `(#[])
          | some name =>
            let fieldId := name.getId.eraseMacroScopes.toString (escape := false)
            let some (wireKey, _) := seenKeys.find? (fun kv => kv.2 == fieldId)
              | Macro.throwErrorAt name s!"leandantic_model: unknown field '{fieldId}' in check location (declare it before the check)"
            `(#[Leandantic.PathSeg.key $(quote wireKey)])
        let chk ← `(Leandantic.ModelCheck.ofPred (α := $t) ($pred)
          (Leandantic.ErrorCode.custom $code) (fun _ => $msg) $loc)
        checkTerms := checkTerms.push chk
        conditions := conditions.push (← `(($pred : $t → Prop) a))
      | _ => Macro.throwUnsupported
    if flds.isEmpty then Macro.throwError "leandantic_model: at least one field is required"
    let mut body ← `($(mk `mk) <$> $(flds[0]!))
    for fld in flds[1:] do
      body ← `($body <*> $fld)
    let keyList ← `([$keys,*])
    let schema := mk `schema
    let title : Term := quote (tn.eraseMacroScopes.toString (escape := false))
    let base := mk `baseSchema
    let checks := mk `checks
    let valid := mk `Valid
    let chkList ← `([$checkTerms,*])
    let baseBody ← if forbidExtra then `(($body).forbidExtra) else pure body
    let schemaBody ← if checkTerms.isEmpty then `($base) else `(($base).withCheck $checks)
    let mut pred ← if checkTerms.isEmpty then `(True) else `(($checks).Passes a)
    for fieldPred in predicates.reverse do
      pred ← `($fieldPred ∧ $pred)
    let combine (proofs : Array Term) : MacroM Term := do
      let mut pf ← `(Leandantic.ObjCodec.At.map' $(mk `mk) $(proofs[0]!))
      for f in proofs[1:] do
        pf ← `(Leandantic.ObjCodec.At.seq' $pf $f)
      if forbidExtra then `(Leandantic.ObjCodec.At.forbid' $pf) else return pf
    let mut pf ← combine fieldProofs
    if !checkTerms.isEmpty then pf ← `(Leandantic.ObjCodec.At.check' $checks $cursor $pf)
    let atProof ← `(fun a ha b => $pf)
    let atThm := mk `schema_at_valid
    let onInst := mk `onModel
    let condProof ← `(theorem $(mk `validate_dumpJsonValue_of_valid) (a : $t) (h : $valid a) :
        $(mk `validate) ($(mk `dumpJsonValue) a) = .ok a := by
      have hrt := Leandantic.Codec.On.lax (c := Leandantic.Codec.model $t) a h #[]
      exact congrArg (fun v => Leandantic.Validated.toExcept (Leandantic.Model.name $t) v) hrt)
    let lawfulCmd ← if checkTerms.isEmpty then
      `(section
        instance $(mk `lawfulModel):ident : Leandantic.LawfulModel $t := by
          change Leandantic.LawfulModel $t
          leandantic_lawful $base
        theorem $(mk `validate_dumpJsonValue) (a : $t) :
            $(mk `validate) ($(mk `dumpJsonValue) a) = .ok a :=
          Leandantic.Model.validate_dumpJsonValue a
        end)
    else
      `(theorem $(mk `validate_dumpJsonValue_of_valid) (a : $t) (ha : ($checks).Passes a) :
          $(mk `validate) ($(mk `dumpJsonValue) a) = .ok a := by
        apply Leandantic.Model.validate_dumpJsonValue_when (P := ($checks).Passes)
        · show Leandantic.ObjCodec.RoundTripWhen (($base).withCheck $checks) ($checks).Passes id
          apply Leandantic.ObjCodec.RoundTripWhen.withCheck'
          unfold $base:ident
          leandantic_roundtrip
        · decide
        · exact ha)
    let keysThm ← if forbidExtra then
      `(theorem $(mk `validate_rejects_unknown) (kvs : Std.TreeMap.Raw String Lean.Json compare)
            (hwf : kvs.WF) (k : String) (v : Lean.Json) (hk : k ∉ $keyList) :
            ∃ e, $(mk `validate) (.obj (kvs.insert k v)) = .error e ∧
                 Leandantic.ErrorCode.extraForbidden ∈ e.codes :=
          Leandantic.Model.validate_rejects_unknown kvs hwf k v hk)
    else
      `(theorem $(mk `validate_ignores_unknown)
            (kvs : Std.TreeMap.Raw String Lean.Json compare)
            (hwf : kvs.WF) (k : String) (v : Lean.Json) (hk : k ∉ $keyList) :
            $(mk `validate) (.obj (kvs.insert k v)) = $(mk `validate) (.obj kvs) :=
          Leandantic.Model.validate_insert_unknown_of_local (by
            show ($schema).Local
            unfold $schema:ident $base:ident
            leandantic_local) kvs hwf k v hk)
    let sound ← if checkTerms.isEmpty then `(section end) else do
      -- Preserve declaration order and expose the predicates directly. In
      -- particular a single check gives a proof of P, without a trailing True.
      let mut condition := conditions.back!
      for c in conditions.pop.reverse do
        condition ← `($c ∧ $condition)
      let meets := mk `Meets
      let checked := mk `Checked
      let checkIff := mk `checks_iff
      let validateChecked := mk `validateChecked
      let checkedCodec := mk `checkedCodec
      let lawfulAt ← `(fun a h b => Leandantic.ObjCodec.At.check' $checks
        (fun p => ($checkIff a p).mpr h) $(← combine lawfulProofs))
      let noLaws ← `(section end)
      let checkedLaws ← `(section
        instance $(mk `checkedLawful):ident : Leandantic.Codec.Lawful $checkedCodec :=
          Leandantic.Codec.checkedModel_lawful $lawfulAt (by decide)
        instance $(mk `checkedLawfulStrict):ident : Leandantic.Codec.LawfulStrict $checkedCodec :=
          Leandantic.Codec.checkedModel_lawfulStrict $lawfulAt (by decide)
        instance $(mk `checkedLawfulDefaultCodec):ident : Leandantic.LawfulDefaultCodec $checked :=
          ⟨inferInstanceAs (Leandantic.Codec.Lawful $checkedCodec),
            inferInstanceAs (Leandantic.Codec.LawfulStrict $checkedCodec)⟩
        end)
      for n in names do
        checkNotReservedField checkReserved "check name" n
      `(section
        def $meets (a : $t) : Prop := $condition
        instance $(mk `decidableMeets):ident : DecidablePred $meets := fun a => inferInstanceAs (Decidable $condition)
        abbrev $checked := { a : $t // $meets a }
        theorem $checkIff (a : $t) (p : Leandantic.Path) :
            ($checks).check p a = #[] ↔ $meets a := by
          simp only [$checks:ident, $meets:ident, Leandantic.ModelCheck.all, List.foldl,
            Leandantic.ModelCheck.and, Array.append_eq_empty_iff,
            Leandantic.ModelCheck.check_ofPred_iff, Leandantic.ModelCheck.empty,
            and_assoc, true_and]
        theorem $(mk `validate_checks_ok) {j : Lean.Json} {a : $t}
          (h : $(mk `validate) j = .ok a) : ($checks).check #[] a = #[] :=
          Leandantic.Model.validate_withCheck_ok rfl h
        def $validateChecked (j : Lean.Json) : Except Leandantic.ValidationError $checked :=
          match h : $(mk `validate) j with
          | .ok a => .ok ⟨a, ($checkIff a #[]).mp ($(mk `validate_checks_ok) h)⟩
          | .error e => .error e
        def $(mk `validateJsonChecked) (s : String) (opts : Leandantic.JsonInputOptions := {}) :
            Except Leandantic.ValidationError $checked :=
          match opts.parse s with
          | .ok j => $validateChecked j
          | .error e => .error { title := Leandantic.Model.name $t, errors := #[e] }
        def $(mk `validateVerifiedChecked) (s : String) : Except Leandantic.ValidationError $checked :=
          Leandantic.VerifiedJson.validateWith (Leandantic.Model.name $t) $validateChecked s
        abbrev $checkedCodec : Leandantic.Codec $checked :=
          Leandantic.Codec.checkedModel $t $meets
            (fun _ _ _ h => ($checkIff _ _).mp (Leandantic.Model.decodeAt_withCheck_ok rfl h))
            (fun _ _ _ h => ($checkIff _ _).mp (Leandantic.Model.decodeAtStrict_withCheck_ok rfl h))
        instance $(mk `checkedDefaultCodec):ident : Leandantic.DefaultCodec $checked := ⟨$checkedCodec⟩
        instance $(mk `checkedNonNullDefaultCodec):ident : Leandantic.NonNullDefaultCodec $checked :=
          ⟨inferInstanceAs (Leandantic.Codec.NonNull $checkedCodec)⟩
        leandantic_if_lawful [$codecs,*] then $checkedLaws else $noLaws
        end)
    let deriveCmd ← if deriveClasses.isEmpty then `(section end)
      else `(deriving instance $[$deriveClasses:term],* for $t)
    let mainCmd ← `($[$doc?:docComment]? structure $t:ident where
        $[$[$fieldDocs:docComment]? $names:ident : $tys $[:= $defs]?]*
      $deriveCmd:command
      def $base : Leandantic.ObjCodec $t $t := $baseBody
      def $checks : Leandantic.ModelCheck $t := Leandantic.ModelCheck.all $chkList
      def $schema : Leandantic.ObjCodec $t $t := $schemaBody
      instance : Leandantic.Model $t := ⟨$title, $schema⟩
      derive_leandantic $t
      def $valid (a : $t) : Prop := $pred
      theorem $atThm : ∀ a : $t, $valid a → ∀ b : Bool, ($schema).At a a b := $atProof
      instance (priority := low) $onInst:ident : Leandantic.Codec.On (Leandantic.Codec.model $t) where
        Valid := $valid
        lax a h p := Leandantic.Model.decode_dump_on a false ($atThm a h false) (by decide) p
        strict a h p := Leandantic.Model.decode_dump_on a true ($atThm a h true) (by decide) p
      leandantic_if_lawful [$codecs,*] then $lawfulCmd else $condProof
      theorem $(mk `dump_keys) (a : $t) : (($schema).encode a).map Prod.fst = $keyList :=
        ($schema).encode_keys a
      $sound:command
      $keysThm:command)
    return mkNullNode ((helperDecls.map (·.raw)).push mainCmd.raw)

end Leandantic

namespace Leandantic.Syntax

-- Command dispatch needs to consider identifiers as possible starting tokens.
def modelKw := Lean.Parser.nonReservedSymbol "model " (includeIdent := true)

/-- Opt in with `open scoped Leandantic.Syntax`. The token `model` remains
available as an identifier, even when the command is enabled. -/
scoped syntax (docComment)? modelKw ident ("(" leandantic_opt,+ ")")? " where"
  many1Indent(ppLine leandantic_item) : command

macro_rules
  | `($[$doc?:docComment]? model $t:ident $[($opts:leandantic_opt,*)]? where $items:leandantic_item*) =>
    `($[$doc?:docComment]? leandantic_model $t $[($opts,*)]? where $items*)

end Leandantic.Syntax
