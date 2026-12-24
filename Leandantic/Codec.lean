import Leandantic.Validated
import Leandantic.JsonSchema

/-!
# Field codecs

A `Codec α` knows how to *validate* (decode, with structured errors) a JSON value
into an `α`, how to *dump* (encode) an `α` back to JSON, how to decode strictly
without coercion (`decodeStrict` / `Codec.strict`), and how to describe itself
as a JSON Schema (`jsonSchema`).

`Codec.Lawful c` is the round-trip law `c.decode p (c.encode a) = .ok a`; every
built-in codec has proved `Lawful` and `LawfulStrict` instances, and the
instances compose.
-/

namespace Leandantic
open Lean

structure Codec (α : Type) where
  decode : Path → Json → Validated α
  encode : α → Json
  decodeStrict : Path → Json → Validated α := decode
  jsonSchema : Json := .obj {}

/-- Round-trip law: dumping a value and validating it again gives the value back. -/
class Codec.Lawful {α : Type} (c : Codec α) : Prop where
  roundTrip : ∀ (a : α) (p : Path), c.decode p (c.encode a) = .ok a

/-- Strict round-trip law: dumping a value and strictly validating it gives the value back. -/
class Codec.LawfulStrict {α : Type} (c : Codec α) : Prop where
  roundTripStrict : ∀ (a : α) (p : Path), c.decodeStrict p (c.encode a) = .ok a

/-- The codec never dumps `null` (needed to make `Option` lossless). -/
class Codec.NonNull {α : Type} (c : Codec α) : Prop where
  encode_ne_null : ∀ (a : α), c.encode a ≠ .null

namespace Codec

/-- Switch a codec to strict mode: disables lax coercions (such as `"24"` -> `24`,
`24.0` -> `24`, `"true"` -> `true`) while keeping encoding and JSON Schema unchanged. -/
def strict (c : Codec α) : Codec α where
  decode := c.decodeStrict
  encode := c.encode
  decodeStrict := c.decodeStrict
  jsonSchema := c.jsonSchema

instance {c : Codec α} [LawfulStrict c] : Lawful c.strict :=
  ⟨LawfulStrict.roundTripStrict (c := c)⟩

instance {c : Codec α} [LawfulStrict c] : LawfulStrict c.strict :=
  ⟨LawfulStrict.roundTripStrict (c := c)⟩

instance {c : Codec α} [NonNull c] : NonNull c.strict :=
  ⟨NonNull.encode_ne_null (c := c)⟩

/-! ## Primitive codecs -/

/-- Strict string. -/
def string : Codec String where
  decode p j := match j with
    | .str s => .ok s
    | j => .fail p .stringType "Input should be a valid string" j
  encode s := .str s
  jsonSchema := JsonSchema.string

instance : Lawful string := ⟨fun _ _ => rfl⟩
instance : LawfulStrict string := ⟨fun _ _ => rfl⟩
instance : NonNull string := ⟨fun _ h => Json.noConfusion h⟩

/-- Maximum digits accepted when coercing a quoted integer. A constant-time
UTF-8 length bound runs before Lean builds the arbitrary-size integer. -/
def maxCoercionDigits : Nat := 4096

/-- Byte-length check; the integer parsers then require ASCII digits. -/
def canCoerceInteger (s : String) (signed : Bool := false) : Bool :=
  s.utf8ByteSize ≤ maxCoercionDigits + if signed && s.startsWith "-" then 1 else 0

/-- Pre-parse classification for quoted integer coercion. -/
inductive IntegerCoercionCheck where
  | withinLimit
  | tooManyDigits
  | invalidLargeInput
  deriving DecidableEq, Repr

private def isAsciiDigitList : List Char → Bool
  | [] => false
  | cs => cs.all Char.isDigit

/-- Classify a string before arbitrary-precision integer parsing so oversized
non-numeric strings report an ordinary parse failure without retaining the
payload, while genuine digit strings over the cap report the digit-limit error. -/
def checkIntegerCoercion (s : String) (signed : Bool := false) : IntegerCoercionCheck :=
  let hasMinus := signed && s.startsWith "-"
  if s.utf8ByteSize ≤ maxCoercionDigits + (if hasMinus then 1 else 0) then
    .withinLimit
  else
    let digits := if hasMinus then s.toList.tail else s.toList
    if isAsciiDigitList digits then .tooManyDigits else .invalidLargeInput

/-- Parse a nonempty string of ASCII digits. Signs, whitespace, underscores and
other Unicode digits are rejected. -/
def asciiNat? (s : String) : Option Nat :=
  if isAsciiDigitList s.toList then s.toNat? else none

/-- Parse ASCII digits with an optional leading minus sign. -/
def asciiInt? (s : String) : Option Int :=
  if isAsciiDigitList (if s.startsWith "-" then s.toList.tail else s.toList) then s.toInt? else none

/-- Convert a nonnegative decimal mantissa and scale exactly. Reject a nonzero
fraction early when the scale is much larger than the mantissa's bit length. -/
def decimalNat? (m scale : Nat) : Option Nat :=
  if m = 0 then some 0
  else if m.log2 < scale then none
  else if m % 10 ^ scale = 0 then some (m / 10 ^ scale)
  else none

/-- Even the fast rejection path keeps every exact natural number. -/
theorem decimalNat?_iff (m scale n : Nat) :
    decimalNat? m scale = some n ↔ m = n * 10 ^ scale := by
  have pos : 0 < 10 ^ scale := Nat.pow_pos (by decide)
  unfold decimalNat?
  split
  · subst m
    simp [eq_comm (a := 0), Nat.mul_eq_zero]
  next hm =>
    split
    next small =>
      have lt := Nat.lt_of_lt_of_le ((Nat.log2_lt hm).mp small)
        (Nat.pow_le_pow_left (by decide : 2 ≤ 10) scale)
      simp only [reduceCtorEq, false_iff]
      intro eq
      have h := Nat.mul_mod_left n (10 ^ scale)
      rw [← eq, Nat.mod_eq_of_lt lt] at h
      exact hm h
    · split
      next h =>
        simp only [Option.some.injEq]
        constructor
        · rintro rfl
          exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)).symm
        · intro eq
          rw [eq, Nat.mul_div_cancel _ pos]
      next h =>
        simp only [reduceCtorEq, false_iff]
        rintro rfl
        exact h (Nat.mul_mod_left _ _)

/-- Adding any number of trailing zeros leaves the decoded value unchanged. -/
theorem decimalNat?_trailingZeros (n scale : Nat) :
    decimalNat? (n * 10 ^ scale) scale = some n :=
  (decimalNat?_iff _ _ _).mpr rfl

/-- Convert a signed decimal mantissa and scale exactly. -/
def decimalInt? (m : Int) (scale : Nat) : Option Int :=
  match m with
  | .ofNat n => (decimalNat? n scale).map Int.ofNat
  | .negSucc n => (decimalNat? (n + 1) scale).map fun k => -Int.ofNat k

/-- Signed conversion succeeds with exactly the mathematical value. -/
theorem decimalInt?_iff (m : Int) (scale : Nat) (n : Int) :
    decimalInt? m scale = some n ↔ m = n * 10 ^ scale := by
  have pos : 0 < 10 ^ scale := Nat.pow_pos (by decide)
  have cast : ((10 : Int) ^ scale) = ((10 ^ scale : Nat) : Int) := by simp
  have ipos : (0 : Int) < ((10 ^ scale : Nat) : Int) := by omega
  rw [cast]
  cases m with
  | ofNat k =>
    simp only [decimalInt?, Option.map_eq_some_iff, decimalNat?_iff]
    constructor
    · rintro ⟨a, rfl, rfl⟩
      simp
    · intro h
      have hn : 0 ≤ n := by
        apply Int.le_of_not_gt
        intro neg
        have := Int.mul_neg_of_neg_of_pos neg ipos
        simp only [Int.ofNat_eq_natCast] at h
        omega
      obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      refine ⟨a, ?_, rfl⟩
      simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul] at h
      exact Int.ofNat.inj h
  | negSucc k =>
    simp only [decimalInt?, Option.map_eq_some_iff, decimalNat?_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Int.negSucc_eq, Int.ofNat_eq_natCast, Int.neg_mul, ← Int.natCast_mul, ← ha]
      simp
    · intro h
      have hn : n ≤ 0 := by
        apply Int.le_of_not_gt
        intro hp
        have := Int.mul_pos hp ipos
        omega
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg_of_nonpos hn)
      have hn' : n = -(a : Int) := by omega
      subst hn'
      refine ⟨a, ?_, rfl⟩
      rw [Int.negSucc_eq, Int.neg_mul, ← Int.natCast_mul] at h
      omega

/-- Adding any number of trailing zeros leaves the signed value unchanged. -/
theorem decimalInt?_trailingZeros (n : Int) (scale : Nat) :
    decimalInt? (n * 10 ^ scale) scale = some n :=
  (decimalInt?_iff _ _ _).mpr rfl

/-- Natural number, *lax* like Pydantic: accepts `24`, `24.0` and `"24"`.
In strict mode (`Codec.nat.strict` / `Codec.strictNat`), only non-negative
integer JSON numbers with zero decimal exponent are accepted. -/
def nat : Codec Nat where
  decode p j := match j with
    | .num ⟨.ofNat m, 0⟩ => .ok m
    | .num ⟨.ofNat m, e + 1⟩ =>
      match decimalNat? m (e + 1) with
      | some n => .ok n
      | none => .fail p .natType "Input should be a valid natural number, got a fractional number" j
    | .num _ => .fail p .natType "Input should be a valid natural number, got a negative number" j
    | .str s =>
      match checkIntegerCoercion s with
      | .tooManyDigits =>
        .fail p .natParsing s!"Input should be a valid natural number, quoted value exceeds {maxCoercionDigits} digits"
      | .invalidLargeInput =>
        .fail p .natParsing
          "Input should be a valid natural number, unable to parse string as a natural number"
      | .withinLimit =>
        match asciiNat? s with
        | some m => .ok m
        | none => .fail p .natParsing
            "Input should be a valid natural number, unable to parse string as a natural number" j
    | j => .fail p .natType "Input should be a valid natural number" j
  decodeStrict p j := match j with
    | .num ⟨.ofNat m, 0⟩ => .ok m
    | .num ⟨.ofNat _, _ + 1⟩ =>
      .fail p .natType "Input should be a valid natural number without a fractional part or exponent" j
    | .num _ => .fail p .natType "Input should be a valid natural number, got a negative number" j
    | j => .fail p .natType "Input should be a valid natural number" j
  encode n := .num ⟨.ofNat n, 0⟩
  jsonSchema := JsonSchema.nat

/-- A nonnegative JSON number decodes to precisely its mathematical value
when that value is a natural number, regardless of its stored scale. -/
theorem nat_decode_decimal_iff (p : Path) (m scale n : Nat) :
    nat.decode p (.num ⟨.ofNat m, scale⟩) = .ok n ↔ m = n * 10 ^ scale := by
  cases scale with
  | zero => simp [nat]
  | succ e =>
    rw [← decimalNat?_iff]
    cases h : decimalNat? m (e + 1) <;> simp [nat, h, Validated.fail]

/-- Strict natural number: rejects strings (`"24"`) and float notation (`24.0`). -/
abbrev strictNat : Codec Nat := nat.strict

instance : Lawful nat := ⟨fun _ _ => rfl⟩
instance : LawfulStrict nat := ⟨fun _ _ => rfl⟩
instance : NonNull nat := ⟨fun _ h => Json.noConfusion h⟩

/-- Boolean; also accepts the strings `"true"` / `"false"`.
In strict mode (`Codec.bool.strict` / `Codec.strictBool`), only JSON booleans are accepted. -/
def bool : Codec Bool where
  decode p j := match j with
    | .bool b => .ok b
    | .str "true" => .ok true
    | .str "false" => .ok false
    | .str _ => .fail p .boolParsing "Input should be a valid boolean, unable to interpret input" j
    | j => .fail p .boolType "Input should be a valid boolean" j
  decodeStrict p j := match j with
    | .bool b => .ok b
    | j => .fail p .boolType "Input should be a valid boolean" j
  encode b := .bool b
  jsonSchema := JsonSchema.bool

/-- Strict boolean: rejects string booleans (`"true"`, `"false"`). -/
abbrev strictBool : Codec Bool := bool.strict

instance : Lawful bool := ⟨fun _ _ => rfl⟩
instance : LawfulStrict bool := ⟨fun _ _ => rfl⟩
instance : NonNull bool := ⟨fun _ h => Json.noConfusion h⟩

/-! ## Constraints: refinement into a subtype

A constrained codec produces `{a // P a}`: the constraint is not just checked,
it is carried as a *proof* in the validated value. -/

/-- Require a decidable predicate. Without an explicit `code`, failures report
`ErrorCode.valueError`; pass the message as `(msg := ...)` in that case. -/
def refine (c : Codec α) (P : α → Prop) [DecidablePred P] (code : ErrorCode := .valueError)
    (msg : α → String) (schemaMod : Json → Json := id) : Codec {a // P a} where
  decode p j := match c.decode p j with
    | .ok a => if h : P a then .ok ⟨a, h⟩ else .fail p code (msg a) j
    | .err e => .err e
  decodeStrict p j := match c.decodeStrict p j with
    | .ok a => if h : P a then .ok ⟨a, h⟩ else .fail p code (msg a) j
    | .err e => .err e
  encode v := c.encode v.val
  jsonSchema := schemaMod c.jsonSchema

instance {c : Codec α} {P : α → Prop} [DecidablePred P] {code : ErrorCode} {msg : α → String}
    {schemaMod : Json → Json} [Lawful c] : Lawful (c.refine P code msg schemaMod) where
  roundTrip a p := by
    simp only [refine, Lawful.roundTrip, a.property, dite_true]

instance {c : Codec α} {P : α → Prop} [DecidablePred P] {code : ErrorCode} {msg : α → String}
    {schemaMod : Json → Json} [LawfulStrict c] : LawfulStrict (c.refine P code msg schemaMod) where
  roundTripStrict a p := by
    simp only [refine, LawfulStrict.roundTripStrict, a.property, dite_true]

instance {c : Codec α} {P : α → Prop} [DecidablePred P] {code : ErrorCode} {msg : α → String}
    {schemaMod : Json → Json} [NonNull c] : NonNull (c.refine P code msg schemaMod) :=
  ⟨fun a => NonNull.encode_ne_null (c := c) a.val⟩

/-- Underlying natural number of a primitive or repeatedly refined value. -/
class NatValue (α : Type) where
  get : α → Nat

instance : NatValue Nat := ⟨id⟩
instance [NatValue α] {P : α → Prop} : NatValue (Subtype P) := ⟨fun a => NatValue.get a.val⟩

/-- Underlying string of a primitive or repeatedly refined value. -/
class StringValue (α : Type) where
  get : α → String

instance : StringValue String := ⟨id⟩
instance [StringValue α] {P : α → Prop} : StringValue (Subtype P) := ⟨fun a => StringValue.get a.val⟩

/-- Underlying integer of a primitive or repeatedly refined value. -/
class IntValue (α : Type) where
  get : α → Int

instance : IntValue Int := ⟨id⟩
instance [IntValue α] {P : α → Prop} : IntValue (Subtype P) := ⟨fun a => IntValue.get a.val⟩

/-- Number of items in a list or a repeatedly refined list. -/
class ItemCount (α : Type) where
  get : α → Nat

instance : ItemCount (List α) := ⟨List.length⟩
instance [ItemCount α] {P : α → Prop} : ItemCount (Subtype P) := ⟨fun a => ItemCount.get a.val⟩

/-- `lo ≤ x` (Pydantic's `ge`). -/
abbrev atLeast (c : Codec α) [NatValue α] (lo : Nat) : Codec {n : α // lo ≤ NatValue.get n} :=
  c.refine (lo ≤ NatValue.get ·) .greaterThanEqual (fun _ => s!"Input should be greater than or equal to {lo}")
    (JsonSchema.withMinimum lo)

/-- `x ≤ hi` (Pydantic's `le`). -/
abbrev atMost (c : Codec α) [NatValue α] (hi : Nat) : Codec {n : α // NatValue.get n ≤ hi} :=
  c.refine (NatValue.get · ≤ hi) .lessThanEqual (fun _ => s!"Input should be less than or equal to {hi}")
    (JsonSchema.withMaximum hi)

/-- `lo ≤ x` for signed integers. -/
abbrev intAtLeast (c : Codec α) [IntValue α] (lo : Int) : Codec {n : α // lo ≤ IntValue.get n} :=
  c.refine (lo ≤ IntValue.get ·) .greaterThanEqual (fun _ => s!"Input should be greater than or equal to {lo}")
    (JsonSchema.withMinimum lo)

/-- `x ≤ hi` for signed integers. -/
abbrev intAtMost (c : Codec α) [IntValue α] (hi : Int) : Codec {n : α // IntValue.get n ≤ hi} :=
  c.refine (IntValue.get · ≤ hi) .lessThanEqual (fun _ => s!"Input should be less than or equal to {hi}")
    (JsonSchema.withMaximum hi)

/-- At least `n` list items. -/
abbrev minItems (c : Codec α) [ItemCount α] (n : Nat) : Codec {xs : α // n ≤ ItemCount.get xs} :=
  c.refine (n ≤ ItemCount.get ·) .listTooShort
    (fun _ => s!"List should have at least {n} item{if n == 1 then "" else "s"}")
    (JsonSchema.withMinItems n)

/-- At most `n` list items. -/
abbrev maxItems (c : Codec α) [ItemCount α] (n : Nat) : Codec {xs : α // ItemCount.get xs ≤ n} :=
  c.refine (ItemCount.get · ≤ n) .listTooLong
    (fun _ => s!"List should have at most {n} item{if n == 1 then "" else "s"}")
    (JsonSchema.withMaxItems n)

/-- `n ≤ s.length` (Pydantic's `min_length`). -/
abbrev minLength (c : Codec α) [StringValue α] (n : Nat) : Codec {s : α // n ≤ (StringValue.get s).length} :=
  c.refine (fun s => n ≤ (StringValue.get s).length) .stringTooShort
    (fun _ => s!"String should have at least {n} character{if n == 1 then "" else "s"}")
    (JsonSchema.withMinLength n)

/-- `s.length ≤ n` (Pydantic's `max_length`). -/
abbrev maxLength (c : Codec α) [StringValue α] (n : Nat) : Codec {s : α // (StringValue.get s).length ≤ n} :=
  c.refine (fun s => (StringValue.get s).length ≤ n) .stringTooLong
    (fun _ => s!"String should have at most {n} character{if n == 1 then "" else "s"}")
    (JsonSchema.withMaxLength n)

section
variable {α : Type} {P Q : α → Prop} {c : Codec {x : Subtype P // Q x.val}}

/-- Keep both proofs on the original value while preserving the two refinements'
distinct diagnostics, strict decoding behavior and schema. -/
def combineRefinements (Q : α → Prop) (c : Codec {x : Subtype P // Q x.val}) :
    Codec {x : α // P x ∧ Q x} where
  decode p j := (c.decode p j).map fun x => ⟨x.val.val, x.val.property, x.property⟩
  decodeStrict p j := (c.decodeStrict p j).map fun x => ⟨x.val.val, x.val.property, x.property⟩
  encode x := c.encode ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  jsonSchema := c.jsonSchema

instance [Lawful c] : Lawful (combineRefinements Q c) where
  roundTrip x p := by simp only [combineRefinements, Lawful.roundTrip, Validated.map]

instance [LawfulStrict c] : LawfulStrict (combineRefinements Q c) where
  roundTripStrict x p := by simp only [combineRefinements, LawfulStrict.roundTripStrict, Validated.map]

instance [NonNull c] : NonNull (combineRefinements Q c) :=
  ⟨fun x => NonNull.encode_ne_null (c := c) ⟨⟨x.val, x.property.1⟩, x.property.2⟩⟩
end

/-- Inclusive natural-number bounds, with both proofs in a single subtype. -/
abbrev natRange (lo hi : Nat) : Codec {n : Nat // lo ≤ n ∧ n ≤ hi} :=
  combineRefinements (· ≤ hi) ((nat.atLeast lo).atMost hi)

/-- Inclusive string-length bounds, measured in Unicode scalar values. -/
abbrev lengthRange (lo hi : Nat) : Codec {s : String // lo ≤ s.length ∧ s.length ≤ hi} :=
  combineRefinements (fun (s : String) => s.length ≤ hi) ((string.minLength lo).maxLength hi)

/-! ## Lists -/

def decodeList (c : Codec α) (p : Path) : Nat → List Json → Validated (List α)
  | _, [] => .ok []
  | i, x :: xs => Validated.map2 List.cons (c.decode (p.push (.index i)) x) (decodeList c p (i + 1) xs)

/-! ### Tail-recursive list decoding

`decodeList` is the specification (used in the proofs). At run time the compiler uses
`decodeListImpl` instead (`@[csimp]`, proved equal): it is tail-recursive, so long lists
do not grow the stack, and it appends each element's errors to one accumulator array
(amortised linear) instead of re-copying nested `e1 ++ e2` arrays. Order is unchanged. -/

/-- One accumulator step: the same case split as `Validated.seq`. -/
def stepAcc : Validated (Array α) → Validated α → Validated (Array α)
  | .ok vs, .ok a => .ok (vs.push a)
  | .ok _, .err e => .err e
  | .err es, .ok _ => .err es
  | .err es, .err e => .err (es ++ e)

/-- Combine an accumulator with the result for the rest of the list. -/
def finishAcc : Validated (Array α) → Validated (List α) → Validated (List α)
  | .ok vs, .ok l => .ok (vs.toList ++ l)
  | .ok _, .err e => .err e
  | .err es, .ok _ => .err es
  | .err es, .err e => .err (es ++ e)

def decodeListTR (c : Codec α) (p : Path) : Nat → List Json → Validated (Array α) → Validated (List α)
  | _, [], .ok vs => .ok vs.toList
  | _, [], .err es => .err es
  | i, x :: xs, acc => decodeListTR c p (i + 1) xs (stepAcc acc (c.decode (p.push (.index i)) x))

theorem decodeListTR_eq (c : Codec α) (p : Path) :
    ∀ (xs : List Json) (i : Nat) (acc : Validated (Array α)),
      decodeListTR c p i xs acc = finishAcc acc (decodeList c p i xs)
  | [], i, acc => by cases acc <;> simp [decodeListTR, decodeList, finishAcc]
  | x :: xs, i, acc => by
    rw [decodeListTR, decodeListTR_eq c p xs (i + 1)]
    simp only [decodeList]
    generalize c.decode (p.push (.index i)) x = d
    generalize decodeList c p (i + 1) xs = r
    cases acc <;> cases d <;> cases r <;>
      simp [stepAcc, finishAcc, Validated.map2, Validated.map, Validated.seq, Array.append_assoc]

def decodeListImpl (c : Codec α) (p : Path) (i : Nat) (xs : List Json) : Validated (List α) :=
  decodeListTR c p i xs (.ok #[])

@[csimp] theorem decodeList_eq_impl : @decodeList = @decodeListImpl := by
  funext α c p i xs
  rw [decodeListImpl, decodeListTR_eq]
  generalize decodeList c p i xs = r
  cases r <;> simp [finishAcc]

/-- Homogeneous list; every bad element is reported with its index. -/
def list (c : Codec α) : Codec (List α) where
  decode p j := match j with
    | .arr xs => decodeList c p 0 xs.toList
    | j => .fail p .listType "Input should be a valid list" j
  decodeStrict p j := match j with
    | .arr xs => decodeList c.strict p 0 xs.toList
    | j => .fail p .listType "Input should be a valid list" j
  encode l := .arr (l.map c.encode).toArray
  jsonSchema := JsonSchema.array c.jsonSchema

theorem decodeList_map (c : Codec α) [Lawful c] (p : Path) :
    ∀ (l : List α) (i : Nat), decodeList c p i (l.map c.encode) = .ok l
  | [], _ => rfl
  | a :: l, i => by
    simp only [List.map_cons, decodeList, Lawful.roundTrip, decodeList_map c p l (i + 1)]
    rfl

instance {c : Codec α} [Lawful c] : Lawful (list c) where
  roundTrip l p := by
    show decodeList c p 0 (l.map c.encode).toArray.toList = .ok l
    rw [List.toList_toArray]
    exact decodeList_map c p l 0

instance {c : Codec α} [LawfulStrict c] : LawfulStrict (list c) where
  roundTripStrict l p := by
    show decodeList c.strict p 0 (l.map c.strict.encode).toArray.toList = .ok l
    rw [List.toList_toArray]
    exact decodeList_map c.strict p l 0

instance {c : Codec α} : NonNull (list c) := ⟨fun _ h => Json.noConfusion h⟩

/-- Inclusive item-count bounds on a list, with both proofs in a single subtype. -/
abbrev itemsRange (c : Codec α) (lo hi : Nat) : Codec {xs : List α // lo ≤ xs.length ∧ xs.length ≤ hi} :=
  combineRefinements (fun (xs : List α) => xs.length ≤ hi) (((list c).minItems lo).maxItems hi)


/-! ## Optional values -/

/-- `null` ↦ `none`; anything else is validated by the inner codec. -/
def option (c : Codec α) : Codec (Option α) where
  decode p j := match j with
    | .null => .ok none
    | j => (c.decode p j).map some
  decodeStrict p j := match j with
    | .null => .ok none
    | j => (c.decodeStrict p j).map some
  encode
    | none => .null
    | some a => c.encode a
  jsonSchema := JsonSchema.nullable c.jsonSchema

instance {c : Codec α} [Lawful c] [NonNull c] : Lawful (option c) where
  roundTrip o p := by
    cases o with
    | none => rfl
    | some a =>
      have rt := Lawful.roundTrip (c := c) a p
      have hne := NonNull.encode_ne_null (c := c) a
      show (match c.encode a with
        | .null => .ok none
        | j => (c.decode p j).map some) = Validated.ok (some a)
      revert rt hne
      generalize c.encode a = j
      intro rt hne
      cases j <;> simp_all [Validated.map]

instance {c : Codec α} [LawfulStrict c] [NonNull c] : LawfulStrict (option c) where
  roundTripStrict o p := by
    cases o with
    | none => rfl
    | some a =>
      have rt := LawfulStrict.roundTripStrict (c := c) a p
      have hne := NonNull.encode_ne_null (c := c) a
      show (match c.encode a with
        | .null => .ok none
        | j => (c.decodeStrict p j).map some) = Validated.ok (some a)
      revert rt hne
      generalize c.encode a = j
      intro rt hne
      cases j <;> simp_all [Validated.map]

end Codec

end Leandantic
