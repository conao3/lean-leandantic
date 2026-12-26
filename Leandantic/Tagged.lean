import Leandantic.TypeAdapter

/-! # Discriminated unions with an optional payload field -/

namespace Leandantic
open Lean

namespace Tagged

structure Variant (α : Type) where
  tag : String
  payload : Option Json
  read : Bool → Path → Option Json → Validated α

def constant (tag : String) (a : α) : Variant α :=
  ⟨tag, none, fun _ _ _ => .ok a⟩

def unary [DefaultCodec β] (tag : String) (ctor : β → α) : Variant α where
  tag := tag
  payload := some (DefaultCodec.codec (α := β)).jsonSchema
  read strict p value :=
    let c := DefaultCodec.codec (α := β)
    let loc := p.push (.key "value")
    match value with
    | none => .fail loc .missing "Field required"
    | some j => ((if strict then c.decodeStrict else c.decode) loc j).map ctor

def schema (key : String) (vs : List (Variant α)) : Json :=
  let branches := vs.map fun v =>
    let props := [(key, Json.mkObj [("const", .str v.tag)])] ++
      v.payload.toList.map (fun s => ("value", s))
    JsonSchema.object v.tag props (props.map Prod.fst) true
  Json.mkObj [("oneOf", .arr branches.toArray),
    ("discriminator", Json.mkObj [("propertyName", .str key)])]

def pack (key tag : String) (value : Option Json) : Json :=
  Json.mkObj ((key, .str tag) :: value.toList.map (fun j => ("value", j)))

def dispatch (key tag : String) (strict : Bool) (p : Path) (value : Option Json) :
    List (Variant α) → Validated α
  | [] => .fail (p.push (.key key)) .enum "Unknown union tag" (Json.str tag)
  | v :: vs => if tag = v.tag then v.read strict p value else dispatch key tag strict p value vs

def decode (key : String) (vs : List (Variant α)) (strict : Bool) (p : Path) : Json → Validated α
  | .obj kvs =>
    match Model.objLookup kvs key with
    | none => .fail (p.push (.key key)) .missing "Field required"
    | some (.str tag) => dispatch key tag strict p (Model.objLookup kvs "value") vs
    | some j => .fail (p.push (.key key)) .stringType "Expected a string tag" j
  | j => .fail p .modelType "Input should be a valid object" j

theorem decode_pack (key : String) (h : key ≠ "value") (vs : List (Variant α))
    (strict : Bool) (p : Path) (tag : String) (value : Option Json) :
    decode key vs strict p (pack key tag value) = dispatch key tag strict p value vs := by
  cases value with
  | none =>
    simp [pack, decode, Json.mkObj, Model.objLookup]
    rw [Std.TreeMap.Raw.getElem?_insert_self (by exact .empty),
      Std.TreeMap.Raw.getElem?_insert (by exact .empty)]
    simp [Std.LawfulEqCmp.compare_eq_iff_eq, h]
  | some j =>
    let pairs : List (String × Json) := [(key, .str tag), ("value", j)]
    have get := Model.objLookup_mkObj pairs (by simp [pairs, h])
    have ht : Model.objLookup (.ofList pairs compare) key = some (.str tag) :=
      get (key, .str tag) (by simp [pairs])
    have hv : Model.objLookup (.ofList pairs compare) "value" = some j :=
      get ("value", j) (by simp [pairs])
    change decode _ _ _ _ (.obj (.ofList pairs compare)) = _
    simp only [decode, ht, hv]

theorem read_encode [DefaultCodec β] [LawfulDefaultCodec β] (tag : String) (ctor : β → α)
    (x : β) (strict : Bool) (p : Path) :
    (unary tag ctor).read strict p (some (DefaultCodec.codec.encode x)) = .ok (ctor x) := by
  cases strict <;> simp [unary, Codec.Lawful.roundTrip, Codec.LawfulStrict.roundTripStrict,
    Validated.map]

end Tagged

/-- Derive a tagged codec for a nonrecursive inductive with zero or one argument
per constructor. Optional arguments set the discriminator and constructor aliases. -/
syntax "derive_tagged " ident (" (" &"discriminator" " := " str ")")?
  (" [" (ident " => " str),* "]")? : command

open Elab Command Lean.Parser.Term in
elab_rules : command
  | `(derive_tagged $t:ident $[(discriminator := $disc)]? $[[$[$names:ident => $tags],*]]?) => do
    let key := disc.getD (Syntax.mkStrLit "type")
    if key.getString == "value" then
      throwErrorAt key "discriminator conflicts with payload field 'value'"
    let typeName ← resolveGlobalConstNoOverload t
    let .inductInfo info ← getConstInfo typeName | throwErrorAt t "expected an inductive type"
    unless info.numParams == 0 && info.numIndices == 0 && !info.isRec && !info.ctors.isEmpty do
      throwErrorAt t "expected a nonempty, nonrecursive inductive without parameters or indices"
    let mut aliases := #[]
    for n in names.getD #[], tag in tags.getD #[] do
      unless info.ctors.contains (typeName ++ n.getId) do
        throwErrorAt n "unknown constructor for {t}"
      if aliases.any (fun (k, _) => k == n.getId) then
        throwErrorAt n "duplicate constructor alias"
      aliases := aliases.push (n.getId, tag)
    let mut variants := #[]
    let mut alts : Array (TSyntax ``matchAlt) := #[]
    let mut proofs := #[]
    let mut used := #[]
    for name in info.ctors do
      let .ctorInfo ci ← getConstInfo name | throwErrorAt t "expected constructor"
      let ctor := mkIdent (t.getId ++ Name.mkSimple name.getString!)
      let tag := (aliases.toList.lookup (Name.mkSimple name.getString!)).getD (Syntax.mkStrLit name.getString!)
      if used.contains tag.getString then throwErrorAt tag "duplicate union tag {tag}"
      used := used.push tag.getString
      match ci.numFields with
      | 0 =>
        variants := variants.push (← `(Tagged.constant $tag $ctor))
        alts := alts.push (← `(matchAltExpr| | $ctor:ident => Tagged.pack $key $tag none))
        proofs := proofs.push (← `(tactic| next => rfl))
      | 1 =>
        variants := variants.push (← `(Tagged.unary $tag $ctor))
        alts := alts.push (← `(matchAltExpr| | $ctor:ident x =>
          Tagged.pack $key $tag (some (DefaultCodec.codec.encode x))))
        proofs := proofs.push (← `(tactic| next x => exact Tagged.read_encode $tag $ctor x strict p))
      | _ => throwErrorAt t "{name} needs a single payload model for multiple fields"
    let mk (s : Name) := mkIdent (t.getId ++ s)
    let codec := mk `codec
    let adapter := mk `adapter
    let roundTrip := mk `decode_encode
    let title := Syntax.mkStrLit t.getId.toString
    elabCommand (← `(section
      def $(mk `variants) : List (Tagged.Variant $t) := [$variants,*]
      def $codec : Codec $t where
        encode a := match a with $alts:matchAlt*
        decode := Tagged.decode $key $(mk `variants) false
        decodeStrict := Tagged.decode $key $(mk `variants) true
        jsonSchema := Tagged.schema $key $(mk `variants)
      theorem $roundTrip (a : $t) (strict : Bool) (p : Path) :
          Tagged.decode $key $(mk `variants) strict p (($codec).encode a) = .ok a := by
        cases a <;> simp only [$codec:ident, Tagged.decode_pack $key (by decide)]
        $proofs:tactic*
      instance $(mk `lawful):ident : Codec.Lawful $codec := ⟨fun a => $roundTrip a false⟩
      instance $(mk `lawfulStrict):ident : Codec.LawfulStrict $codec := ⟨fun a => $roundTrip a true⟩
      instance $(mk `nonNull):ident : Codec.NonNull $codec where
        encode_ne_null a := by cases a <;> intro h <;> exact Json.noConfusion h
      instance $(mk `defaultCodec):ident : DefaultCodec $t := ⟨$codec⟩
      instance $(mk `lawfulDefault):ident : LawfulDefaultCodec $t :=
        ⟨$(mk `lawful), $(mk `lawfulStrict)⟩
      instance $(mk `nonNullDefault):ident : NonNullDefaultCodec $t := ⟨$(mk `nonNull)⟩
      abbrev $adapter : TypeAdapter $t := { codec := $codec, title := $title }
      def $(mk `validate) := ($adapter).validate
      def $(mk `validateJson) (s : String) (opts : JsonInputOptions := {}) :=
        (($adapter).withInput opts).validateJson s
      def $(mk `dumpJsonValue) := ($adapter).dumpJsonValue
      def $(mk `dumpJson) := ($adapter).dumpJson
      def $(mk `jsonSchema) := ($adapter).jsonSchema
      def $(mk `jsonSchemaString) := ($adapter).jsonSchemaString
      instance $(mk `toJsonInst):ident : Lean.ToJson $t := ⟨$(mk `dumpJsonValue)⟩
      instance $(mk `fromJsonInst):ident : Lean.FromJson $t :=
        ⟨fun j => ($(mk `validate) j).mapError toString⟩
      theorem $(mk `validate_dumpJsonValue) (a : $t) :
          $(mk `validate) ($(mk `dumpJsonValue) a) = .ok a :=
        ($adapter).validate_dumpJsonValue a
      theorem $(mk `fromJson_toJson) (a : $t) :
          Lean.fromJson? (Lean.toJson a) = .ok a := by
        change ($(mk `validate) ($(mk `dumpJsonValue) a)).mapError toString = _
        rw [$(mk `validate_dumpJsonValue):ident]
        rfl
      end))

end Leandantic
