import Leandantic.VerifiedJson.Text
import Leandantic.Model

/-!
# Verified JSON string round-trip subset

The ordinary JSON path uses a partial parser and renderer and configurable
input limits. This module proves a separate string round trip with a total
parser and printer.

This module provides a **total** JSON AST (`VJson`), printer (`print`), and
parser (`parse`) covering the fragment of `Lean.Json` values produced by
Leandantic models:
- `null`
- `Bool` (`true`, `false`)
- all exact `JsonNumber` values, using signed integers for scale zero and
  `mantissa` followed by `e-` and the positive scale otherwise. The representation
  preserves trailing zeros and requires no expansion of powers of ten.
  Input also accepts ordinary fixed-point decimals like `-0.0100`.
  Leading zeros in whole parts and exponents, negative zero, zero exponents,
  positive exponents and mixed fraction/exponent notation are outside this subset.
- strings over `SafeChar` (Unicode scalar values from U+0020 plus `\n`, `\r`, `\t`, with standard
  JSON escaping for `\"`, `\\`, `\n`, `\r`, `\t`; the parser rejects raw unescaped
  control characters `< 0x20` in both string values and object keys)
- arrays of `VJson`
- objects (`List (String × VJson)`) with `SafeString` keys

Main proved results:
- `parseStringChars_printStringChars`: exact string escaping/unescaping round-trip.
- `parseNatChars_printNatChars`: exact base-10 natural number printing/parsing round-trip.
- `parse_print`: for every `v : VJson` with `v.Supported`, `parse (print v) = some v`.
- `parseJson_print`: for every `v : VJson` with `v.Supported`, `parseJson (print v) = some v.toJson`.
- `validateVerified_of_dumpJsonValue`: for any `LawfulModel α` and `a : α`, if `v : VJson`
  satisfies `v.Supported` and `v.toJson = Model.dumpJsonValue a`, then
  `validateVerified (print v) = .ok a`.
-/

namespace Leandantic.VerifiedJson
open Lean

/-! ### Verified JSON AST, printer, parser, and exact round-trip theorem -/

/-- A total, structurally-inductive JSON AST covering the Leandantic model subset. -/
inductive VJson where
  | null
  | bool (b : Bool)
  | nat (n : Nat)
  /-- Negative integer `-(n + 1)`. -/
  | neg (n : Nat)
  /-- Exact `mantissa × 10^-(scale + 1)`, preserving the positive decimal scale. -/
  | decimal (mantissa : Int) (scale : Nat)
  | str (s : String)
  | arr (xs : List VJson)
  | obj (kvs : List (String × VJson))
  deriving Repr

/-- Convert `VJson` into `Lean.Json`. -/
def VJson.toJson : VJson → Json
  | .null => .null
  | .bool b => .bool b
  | .nat n => .num ⟨Int.ofNat n, 0⟩
  | .neg n => .num ⟨Int.negSucc n, 0⟩
  | .decimal m k => .num ⟨m, k + 1⟩
  | .str s => .str s
  | .arr xs => .arr (toJsonList xs).toArray
  | .obj kvs => Json.mkObj (toJsonEntries kvs)
where
  toJsonList : List VJson → List Json
    | [] => []
    | x :: xs => x.toJson :: toJsonList xs
  toJsonEntries : List (String × VJson) → List (String × Json)
    | [] => []
    | (k, v) :: kvs => (k, v.toJson) :: toJsonEntries kvs

mutual
def VJson.toJsonImpl : VJson → Json
  | .null => .null
  | .bool b => .bool b
  | .nat n => .num ⟨Int.ofNat n, 0⟩
  | .neg n => .num ⟨Int.negSucc n, 0⟩
  | .decimal m k => .num ⟨m, k + 1⟩
  | .str s => .str s
  | .arr xs => .arr (toJsonListTR xs []).toArray
  | .obj kvs => Json.mkObj (toJsonEntriesTR kvs [])

def toJsonListTR : List VJson → List Json → List Json
  | [], acc => acc.reverse
  | x :: xs, acc => toJsonListTR xs (x.toJsonImpl :: acc)

def toJsonEntriesTR : List (String × VJson) → List (String × Json) → List (String × Json)
  | [], acc => acc.reverse
  | (k, v) :: kvs, acc => toJsonEntriesTR kvs ((k, v.toJsonImpl) :: acc)
end

mutual
theorem VJson.toJsonImpl_eq : ∀ (v : VJson), v.toJsonImpl = v.toJson
  | .null | .bool _ | .nat _ | .neg _ | .decimal _ _ | .str _ => rfl
  | .arr xs => by simp [VJson.toJsonImpl, VJson.toJson, toJsonListTR_eq xs []]
  | .obj kvs => by simp [VJson.toJsonImpl, VJson.toJson, toJsonEntriesTR_eq kvs []]

theorem toJsonListTR_eq :
    ∀ (xs : List VJson) (acc : List Json),
      toJsonListTR xs acc = acc.reverse ++ VJson.toJson.toJsonList xs
  | [], acc => by simp [toJsonListTR, VJson.toJson.toJsonList]
  | x :: xs, acc => by
    rw [toJsonListTR, toJsonListTR_eq xs, VJson.toJsonImpl_eq x]
    simp [VJson.toJson.toJsonList, List.append_assoc]

theorem toJsonEntriesTR_eq :
    ∀ (kvs : List (String × VJson)) (acc : List (String × Json)),
      toJsonEntriesTR kvs acc = acc.reverse ++ VJson.toJson.toJsonEntries kvs
  | [], acc => by simp [toJsonEntriesTR, VJson.toJson.toJsonEntries]
  | (k, v) :: kvs, acc => by
    rw [toJsonEntriesTR, toJsonEntriesTR_eq kvs, VJson.toJsonImpl_eq v]
    simp [VJson.toJson.toJsonEntries, List.append_assoc]
end

def toJsonListImpl (xs : List VJson) : List Json :=
  toJsonListTR xs []

def toJsonEntriesImpl (kvs : List (String × VJson)) : List (String × Json) :=
  toJsonEntriesTR kvs []

@[csimp] theorem VJson.toJson_eq_impl : @VJson.toJson = @VJson.toJsonImpl := by
  funext v
  exact (VJson.toJsonImpl_eq v).symm

@[csimp] theorem VJson.toJsonList_eq_impl : @VJson.toJson.toJsonList = @toJsonListImpl := by
  funext xs
  simp [toJsonListImpl, toJsonListTR_eq]

@[csimp] theorem VJson.toJsonEntries_eq_impl : @VJson.toJson.toJsonEntries = @toJsonEntriesImpl := by
  funext kvs
  simp [toJsonEntriesImpl, toJsonEntriesTR_eq]

/-- Every string and object key inside `v` consists of `SafeChar`s. -/
def VJson.Supported : VJson → Prop
  | .null => True
  | .bool _ => True
  | .nat _ | .neg _ | .decimal _ _ => True
  | .str s => SafeString s
  | .arr xs => supportedList xs
  | .obj kvs => supportedEntries kvs
where
  supportedList : List VJson → Prop
    | [] => True
    | x :: xs => x.Supported ∧ supportedList xs
  supportedEntries : List (String × VJson) → Prop
    | [] => True
    | (k, v) :: kvs => SafeString k ∧ v.Supported ∧ supportedEntries kvs

/-- Decidable check for `VJson.Supported`. -/
def VJson.isSupported : VJson → Bool
  | .null => true
  | .bool _ => true
  | .nat _ | .neg _ | .decimal _ _ => true
  | .str s => isSafeString s
  | .arr xs => isSupportedList xs
  | .obj kvs => isSupportedEntries kvs
where
  isSupportedList : List VJson → Bool
    | [] => true
    | x :: xs => x.isSupported && isSupportedList xs
  isSupportedEntries : List (String × VJson) → Bool
    | [] => true
    | (k, v) :: kvs => isSafeString k && v.isSupported && isSupportedEntries kvs

/-- Embed a Lean JSON number without normalizing its mantissa or exponent. -/
def VJson.ofNumber : JsonNumber → VJson
  | ⟨.ofNat n, 0⟩ => .nat n
  | ⟨.negSucc n, 0⟩ => .neg n
  | ⟨m, k + 1⟩ => .decimal m k

@[simp] theorem VJson.toJson_ofNumber (n : JsonNumber) :
    (ofNumber n).toJson = .num n := by
  rcases n with ⟨(_ | _), (_ | _)⟩ <;> rfl

@[simp] theorem VJson.supported_ofNumber (n : JsonNumber) :
    (ofNumber n).Supported := by
  rcases n with ⟨(_ | _), (_ | _)⟩ <;> trivial

private def printIntChars : Int → List Char
  | .ofNat n => printNatChars n
  | .negSucc n => '-' :: printNatChars (n + 1)

/-- Consume fractional digits while counting decimal places, without scanning the
    rest of the document or computing a power of ten. -/
private def parseFraction (negative : Bool) (whole : Nat) (cs : List Char) :
    Option (VJson × List Char) :=
  match digits whole 0 cs with
  | (_, 0, _) => none
  | (m, k + 1, rest) =>
    if negative && m == 0 then none
    else some (.decimal (if negative then -(m : Int) else m) k, rest)
where
  digits (m scale : Nat) : List Char → Nat × Nat × List Char
    | [] => (m, scale, [])
    | c :: tail =>
      match digitVal? c with
      | none => (m, scale, c :: tail)
      | some d => digits (m * 10 + d) (scale + 1) tail

private def parseNumberTail (m : Int) (cs : List Char) : Option (VJson × List Char) :=
  if cs.head? = some 'e' then
    match cs.tail with
    | '-' :: ds =>
      match parseNatChars ds with
      | some (k + 1, rest) => some (.decimal m k, rest)
      | _ => none
    | _ => none
  else if cs.head? = some '.' then
    parseFraction (m < 0) m.natAbs cs.tail
  else some (VJson.ofNumber ⟨m, 0⟩, cs)

private def parseNumberChars (c : Char) (cs : List Char) : Option (VJson × List Char) :=
  if c = '-' then
    match parseNatChars cs with
    | some (n + 1, rest) => parseNumberTail (.negSucc n) rest
    | some (0, '.' :: ds) => parseFraction true 0 ds
    | _ => none
  else
    match parseNatChars (c :: cs) with
    | some (n, rest) => parseNumberTail (.ofNat n) rest
    | none => none

/-- Total verified JSON printer (compact, no whitespace). -/
def printChars : VJson → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .nat n => printNatChars n
  | .neg n => printIntChars (.negSucc n)
  | .decimal m k => printIntChars m ++ 'e' :: '-' :: printNatChars (k + 1)
  | .str s => printStringChars s
  | .arr xs => '[' :: printArrChars xs ++ [']']
  | .obj kvs => '{' :: printObjChars kvs ++ ['}']
where
  printArrChars : List VJson → List Char
    | [] => []
    | [x] => printChars x
    | x :: y :: rest => printChars x ++ ',' :: printArrChars (y :: rest)
  printObjChars : List (String × VJson) → List Char
    | [] => []
    | [(k, v)] => printStringChars k ++ ':' :: printChars v
    | (k, v) :: p :: rest =>
      printStringChars k ++ ':' :: printChars v ++ ',' :: printObjChars (p :: rest)

mutual
def printCharsAcc : VJson → List Char → List Char
  | .null, acc => 'l' :: 'l' :: 'u' :: 'n' :: acc
  | .bool true, acc => 'e' :: 'u' :: 'r' :: 't' :: acc
  | .bool false, acc => 'e' :: 's' :: 'l' :: 'a' :: 'f' :: acc
  | .nat n, acc => (printNatChars n).reverseAux acc
  | .neg n, acc => (printIntChars (.negSucc n)).reverseAux acc
  | .decimal m k, acc =>
    (printNatChars (k + 1)).reverseAux ('-' :: 'e' :: (printIntChars m).reverseAux acc)
  | .str s, acc => (printStringChars s).reverseAux acc
  | .arr xs, acc => ']' :: printArrCharsTR xs ('[' :: acc)
  | .obj kvs, acc => '}' :: printObjCharsTR kvs ('{' :: acc)

def printArrCharsTR : List VJson → List Char → List Char
  | [], acc => acc
  | [x], acc => printCharsAcc x acc
  | x :: y :: rest, acc => printArrCharsTR (y :: rest) (',' :: printCharsAcc x acc)

def printObjCharsTR : List (String × VJson) → List Char → List Char
  | [], acc => acc
  | [(k, v)], acc => printCharsAcc v (':' :: (printStringChars k).reverseAux acc)
  | (k, v) :: p :: rest, acc =>
    printObjCharsTR (p :: rest) (',' :: printCharsAcc v (':' :: (printStringChars k).reverseAux acc))
end

mutual
theorem printCharsAcc_eq :
    ∀ (v : VJson) (acc : List Char), printCharsAcc v acc = (printChars v).reverse ++ acc
  | .null, acc => rfl
  | .bool true, acc => rfl
  | .bool false, acc => rfl
  | .nat n, acc => by simp [printCharsAcc, printChars, List.reverseAux_eq]
  | .neg n, acc => by simp [printCharsAcc, printChars, List.reverseAux_eq]
  | .decimal m k, acc => by
    simp [printCharsAcc, printChars, List.reverseAux_eq, List.reverse_append, List.append_assoc]
  | .str s, acc => by simp [printCharsAcc, printChars, List.reverseAux_eq]
  | .arr xs, acc => by
    simp [printCharsAcc, printChars, printArrCharsTR_eq xs ('[' :: acc),
      List.reverse_append, List.append_assoc]
  | .obj kvs, acc => by
    simp [printCharsAcc, printChars, printObjCharsTR_eq kvs ('{' :: acc),
      List.reverse_append, List.append_assoc]

theorem printArrCharsTR_eq :
    ∀ (xs : List VJson) (acc : List Char),
      printArrCharsTR xs acc = (printChars.printArrChars xs).reverse ++ acc
  | [], acc => by simp [printArrCharsTR, printChars.printArrChars]
  | [x], acc => by simp [printArrCharsTR, printChars.printArrChars, printCharsAcc_eq x acc]
  | x :: y :: rest, acc => by
    rw [printArrCharsTR, printArrCharsTR_eq (y :: rest), printCharsAcc_eq x]
    simp [printChars.printArrChars, List.reverse_append, List.append_assoc]

theorem printObjCharsTR_eq :
    ∀ (kvs : List (String × VJson)) (acc : List Char),
      printObjCharsTR kvs acc = (printChars.printObjChars kvs).reverse ++ acc
  | [], acc => by simp [printObjCharsTR, printChars.printObjChars]
  | [(k, v)], acc => by
    simp [printObjCharsTR, printChars.printObjChars, printCharsAcc_eq v,
      List.reverseAux_eq, List.reverse_append, List.append_assoc]
  | (k, v) :: p :: rest, acc => by
    rw [printObjCharsTR, printObjCharsTR_eq (p :: rest), printCharsAcc_eq v]
    simp [printChars.printObjChars, List.reverseAux_eq, List.reverse_append, List.append_assoc]
end

def printCharsImpl (v : VJson) : List Char :=
  (printCharsAcc v []).reverse

def printArrCharsImpl (xs : List VJson) : List Char :=
  (printArrCharsTR xs []).reverse

def printObjCharsImpl (kvs : List (String × VJson)) : List Char :=
  (printObjCharsTR kvs []).reverse

@[csimp] theorem printChars_eq_impl : @printChars = @printCharsImpl := by
  funext v
  simp [printCharsImpl, printCharsAcc_eq]

@[csimp] theorem printArrChars_eq_impl : @printChars.printArrChars = @printArrCharsImpl := by
  funext xs
  simp [printArrCharsImpl, printArrCharsTR_eq]

@[csimp] theorem printObjChars_eq_impl : @printChars.printObjChars = @printObjCharsImpl := by
  funext kvs
  simp [printObjCharsImpl, printObjCharsTR_eq]

/-- Total, fuel-bounded verified JSON parser. -/
def parseFuel : Nat → List Char → Option (VJson × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
    match cs with
    | [] => none
    | c :: rest =>
      if c = 'n' then
        match rest with
        | 'u' :: 'l' :: 'l' :: r => some (.null, r)
        | _ => none
      else if c = 't' then
        match rest with
        | 'r' :: 'u' :: 'e' :: r => some (.bool true, r)
        | _ => none
      else if c = 'f' then
        match rest with
        | 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, r)
        | _ => none
      else if c = '"' then
        match parseStringChars (c :: rest) with
        | some (s, r) => some (.str s, r)
        | none => none
      else if c = '[' then
        match rest with
        | ']' :: r => some (.arr [], r)
        | _ => parseArrFuel fuel [] rest
      else if c = '{' then
        match rest with
        | '}' :: r => some (.obj [], r)
        | _ => parseObjFuel fuel [] rest
      else parseNumberChars c rest
where
  parseArrFuel : Nat → List VJson → List Char → Option (VJson × List Char)
    | 0, _, _ => none
    | fuel + 1, acc, cs =>
      match parseFuel fuel cs with
      | none => none
      | some (v, ']' :: rest) => some (.arr (acc.reverse ++ [v]), rest)
      | some (v, ',' :: rest) => parseArrFuel fuel (v :: acc) rest
      | some (_, _) => none

  parseObjFuel : Nat → List (String × VJson) → List Char → Option (VJson × List Char)
    | 0, _, _ => none
    | fuel + 1, acc, cs =>
      match parseStringChars cs with
      | none => none
      | some (k, ':' :: rest) =>
        match parseFuel fuel rest with
        | none => none
        | some (v, '}' :: rest') => some (.obj (acc.reverse ++ [(k, v)]), rest')
        | some (v, ',' :: rest') => parseObjFuel fuel ((k, v) :: acc) rest'
        | some (_, _) => none
      | some (_, _) => none

/-- Print a `VJson` value to a `String`. -/
def print (v : VJson) : String :=
  String.ofList (printChars v)

/-- Parse a `String` using the verified parser, requiring all input to be consumed. -/
def parse (s : String) : Option VJson :=
  let cs := s.toList
  match parseFuel (cs.length + 1) cs with
  | some (v, []) => some v
  | _ => none

/-- Parse a `String` directly to `Lean.Json` using the verified parser. -/
def parseJson (s : String) : Option Json :=
  (parse s).map VJson.toJson

/-- Parse with the verified parser, then run `validate`. Text outside the verified
subset is reported as `json_invalid` under `title`. -/
def validateWith (title : String) (validate : Json → Except ValidationError α) (s : String) :
    Except ValidationError α :=
  match parseJson s with
  | none => .error ⟨title, #[{
      loc := #[], code := .jsonInvalid, msg := "Invalid JSON for the verified subset" }]⟩
  | some j => validate j

/-- Validate a JSON string with the verified parser and a Leandantic `Model`. -/
def validateVerified {α : Type} [Model α] (s : String) : Except ValidationError α :=
  validateWith (Model.name α) Model.validate s

/-! ### Fuel bound and round-trip proof -/

private theorem digit_not_special {c : Char} {d : Nat} (hd : digitVal? c = some d) :
    c ≠ 'n' ∧ c ≠ 't' ∧ c ≠ 'f' ∧ c ≠ '"' ∧ c ≠ '[' ∧ c ≠ '{' ∧ c ≠ ']' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (intro heq; subst heq; cases hd)

private theorem printIntChars_head (m : Int) :
    ∃ c cs, printIntChars m = c :: cs ∧ c ≠ ']' := by
  cases m with
  | ofNat n =>
    obtain ⟨c, cs, hcc, d, hd⟩ := printNatChars_first_digit n
    exact ⟨c, cs, hcc, (digit_not_special hd).2.2.2.2.2.2⟩
  | negSucc n => exact ⟨'-', _, rfl, by decide⟩

private theorem parseFuel_printIntChars (m : Int) (rest : List Char) (fuel : Nat)
    (hrest : ∀ c, rest.head? = some c → digitVal? c = none)
    (hfuel : (printIntChars m).length ≤ fuel) :
    parseFuel fuel (printIntChars m ++ rest) = parseNumberTail m rest := by
  cases fuel with
  | zero =>
    obtain ⟨c, cs, hcc, _⟩ := printIntChars_head m
    simp [hcc] at hfuel
  | succ fuel =>
    cases m with
    | ofNat n =>
      obtain ⟨c, cs, hcc, d, hd⟩ := printNatChars_first_digit n
      have ⟨hn, ht, hf, hq, hb, ho, _⟩ := digit_not_special hd
      have hminus : c ≠ '-' := by intro heq; subst heq; cases hd
      have hparse := parseNatChars_printNatChars n rest hrest
      simp only [printIntChars]
      rw [hcc] at hparse ⊢
      simp only [List.cons_append, parseFuel, hn, ht, hf, hq, hb, ho, ↓reduceIte,
        parseNumberChars, hminus]
      rw [← List.cons_append, hparse]
    | negSucc n =>
      simp [printIntChars, parseFuel, parseNumberChars, parseNatChars_printNatChars _ rest hrest]

/-- A suffix that cannot extend an integer token with digits, an exponent, or a fraction. -/
def NumberBoundary (rest : List Char) : Prop :=
  ∀ c, rest.head? = some c → digitVal? c = none ∧ c ≠ 'e' ∧ c ≠ '.'

private theorem parseFuel_printInteger (m : Int) (rest : List Char) (fuel : Nat)
    (hrest : NumberBoundary rest) (hfuel : (printIntChars m).length ≤ fuel) :
    parseFuel fuel (printIntChars m ++ rest) = some (VJson.ofNumber ⟨m, 0⟩, rest) := by
  rw [parseFuel_printIntChars m rest fuel (fun c h => (hrest c h).1) hfuel]
  have he : rest.head? ≠ some 'e' := fun h => (hrest 'e' h).2.1 rfl
  have hp : rest.head? ≠ some '.' := fun h => (hrest '.' h).2.2 rfl
  simp [parseNumberTail, he, hp]

private theorem printChars_head_not_rbracket (u : VJson) :
    ∃ c cs, printChars u = c :: cs ∧ c ≠ ']' := by
  cases u with
  | null => exact ⟨'n', ['u', 'l', 'l'], rfl, by decide⟩
  | bool b =>
    cases b
    · exact ⟨'f', ['a', 'l', 's', 'e'], rfl, by decide⟩
    · exact ⟨'t', ['r', 'u', 'e'], rfl, by decide⟩
  | nat n => exact printIntChars_head (.ofNat n)
  | neg n => exact printIntChars_head (.negSucc n)
  | decimal m k =>
    obtain ⟨c, cs, hcc, hc⟩ := printIntChars_head m
    exact ⟨c, cs ++ 'e' :: '-' :: printNatChars (k + 1), by simp [printChars, hcc], hc⟩
  | str s => exact ⟨'"', escapeChars s.toList ++ ['"'], rfl, by decide⟩
  | arr xs => exact ⟨'[', printChars.printArrChars xs ++ [']'], rfl, by decide⟩
  | obj kvs => exact ⟨'{', printChars.printObjChars kvs ++ ['}'], rfl, by decide⟩

private theorem printArrChars_head_not_rbracket (x : VJson) (tl : List VJson) :
    ∃ c cs, printChars.printArrChars (x :: tl) = c :: cs ∧ c ≠ ']' := by
  obtain ⟨c, cs, hx, hne⟩ := printChars_head_not_rbracket x
  cases tl with
  | nil => exact ⟨c, cs, hx, hne⟩
  | cons y ys =>
    refine ⟨c, cs ++ ',' :: printChars.printArrChars (y :: ys), ?_, hne⟩
    simp [printChars.printArrChars, hx]

private theorem supportedList_mem {xs : List VJson} (h : VJson.Supported.supportedList xs) :
    ∀ x ∈ xs, x.Supported := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

private theorem supportedEntries_mem {kvs : List (String × VJson)}
    (h : VJson.Supported.supportedEntries kvs) :
    ∀ kv ∈ kvs, SafeString kv.1 ∧ kv.2.Supported := by
  induction kvs with
  | nil => intro kv hkv; cases hkv
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    intro kv hkv
    simp only [List.mem_cons] at hkv
    rcases hkv with rfl | hkv
    · exact ⟨h.1, h.2.1⟩
    · exact ih h.2.2 kv hkv

private theorem parseArrFuel_printArrChars
    (xs : List VJson) (acc : List VJson) (rest : List Char) (fuel : Nat)
    (hxs : xs ≠ [])
    (ih : ∀ x ∈ xs, ∀ r f, NumberBoundary r →
      (printChars x).length ≤ f → parseFuel f (printChars x ++ r) = some (x, r))
    (hfuel : (printChars.printArrChars xs).length + 1 ≤ fuel) :
    parseFuel.parseArrFuel fuel acc (printChars.printArrChars xs ++ ']' :: rest) =
      some (.arr (acc.reverse ++ xs), rest) := by
  induction xs generalizing acc fuel with
  | nil => exact absurd rfl hxs
  | cons x tl ihtl =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases tl with
      | nil =>
        have hx := ih x (by simp) (']' :: rest) fuel (by intro c hc; cases hc; decide) (by
          simp only [printChars.printArrChars] at hfuel; omega)
        simp only [printChars.printArrChars, parseFuel.parseArrFuel, hx]
      | cons y ys =>
        have hx := ih x (by simp) (',' :: (printChars.printArrChars (y :: ys) ++ ']' :: rest)) fuel
          (by intro c hc; cases hc; decide) (by
            simp only [printChars.printArrChars, List.length_append, List.length_cons] at hfuel
            omega)
        simp only [printChars.printArrChars, List.append_assoc, List.cons_append,
          parseFuel.parseArrFuel, hx]
        have hrec := ihtl (x :: acc) fuel (by simp)
          (fun z hz => ih z (by simp [hz]))
          (by
            simp only [printChars.printArrChars, List.length_append, List.length_cons] at hfuel
            omega)
        simpa [List.reverse_cons, List.append_assoc] using hrec

private theorem parseObjFuel_printObjChars
    (kvs : List (String × VJson)) (acc : List (String × VJson)) (rest : List Char) (fuel : Nat)
    (hkvs : kvs ≠ [])
    (hkeys : ∀ kv ∈ kvs, SafeString kv.1)
    (ih : ∀ kv ∈ kvs, ∀ r f, NumberBoundary r →
      (printChars kv.2).length ≤ f → parseFuel f (printChars kv.2 ++ r) = some (kv.2, r))
    (hfuel : (printChars.printObjChars kvs).length + 1 ≤ fuel) :
    parseFuel.parseObjFuel fuel acc (printChars.printObjChars kvs ++ '}' :: rest) =
      some (.obj (acc.reverse ++ kvs), rest) := by
  induction kvs generalizing acc fuel with
  | nil => exact absurd rfl hkvs
  | cons kv tl ihtl =>
    rcases kv with ⟨k, v⟩
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hk : SafeString k := hkeys (k, v) (by simp)
      cases tl with
      | nil =>
        have hv : parseFuel fuel (printChars v ++ '}' :: rest) = some (v, '}' :: rest) :=
          ih (k, v) (by simp) ('}' :: rest) fuel (by intro c hc; cases hc; decide) (by
            dsimp only
            simp only [printChars.printObjChars, printStringChars, List.length_append,
              List.length_cons] at hfuel
            omega)
        simp only [printChars.printObjChars, List.append_assoc, List.cons_append,
          parseFuel.parseObjFuel]
        rw [parseStringChars_printStringChars k (':' :: (printChars v ++ '}' :: rest)) hk]
        simp only [hv]
      | cons p ps =>
        have hv : parseFuel fuel (printChars v ++ ',' :: (printChars.printObjChars (p :: ps) ++ '}' :: rest)) =
            some (v, ',' :: (printChars.printObjChars (p :: ps) ++ '}' :: rest)) :=
          ih (k, v) (by simp) (',' :: (printChars.printObjChars (p :: ps) ++ '}' :: rest)) fuel
            (by intro c hc; cases hc; decide) (by
              dsimp only
              simp only [printChars.printObjChars, printStringChars, List.length_append,
                List.length_cons] at hfuel
              omega)
        simp only [printChars.printObjChars, List.append_assoc, List.cons_append,
          parseFuel.parseObjFuel]
        rw [parseStringChars_printStringChars k
          (':' :: (printChars v ++ ',' :: (printChars.printObjChars (p :: ps) ++ '}' :: rest))) hk]
        simp only [hv]
        have hrec := ihtl ((k, v) :: acc) fuel (by simp)
          (fun z hz => hkeys z (by simp [hz]))
          (fun z hz => ih z (by simp [hz]))
          (by
            simp only [printChars.printObjChars, printStringChars, List.length_append,
              List.length_cons] at hfuel
            omega)
        simpa [List.reverse_cons, List.append_assoc] using hrec

/-- Streaming round-trip with a suffix that cannot extend a number token. -/
theorem parseFuel_printChars (v : VJson) (hsup : v.Supported)
    (rest : List Char) (fuel : Nat)
    (hrest : NumberBoundary rest)
    (hfuel : (printChars v).length ≤ fuel) :
    parseFuel fuel (printChars v ++ rest) = some (v, rest) := by
  match v with
  | .null =>
    cases fuel with
    | zero => simp [printChars] at hfuel
    | succ fuel => simp [printChars, parseFuel]
  | .bool b =>
    cases fuel with
    | zero => cases b <;> simp [printChars] at hfuel
    | succ fuel => cases b <;> simp [printChars, parseFuel]
  | .nat n => exact parseFuel_printInteger (.ofNat n) rest fuel hrest hfuel
  | .neg n => exact parseFuel_printInteger (.negSucc n) rest fuel hrest hfuel
  | .decimal m k =>
    simp only [printChars, List.length_append] at hfuel
    simp only [printChars, List.append_assoc, List.cons_append]
    rw [parseFuel_printIntChars m _ fuel (by intro c hc; cases hc; rfl) (by omega)]
    simp [parseNumberTail, parseNatChars_printNatChars _ rest (fun c h => (hrest c h).1)]
  | .str s =>
    cases fuel with
    | zero => simp [printChars, printStringChars] at hfuel
    | succ fuel =>
      have hs : SafeString s := hsup
      have hparse := parseStringChars_printStringChars s rest hs
      simp only [printChars, printStringChars, List.cons_append, parseFuel]
      simp only [show ('"' : Char) ≠ 'n' by decide, show ('"' : Char) ≠ 't' by decide,
        show ('"' : Char) ≠ 'f' by decide, ↓reduceIte]
      rw [← List.cons_append]
      simp only [printStringChars, List.cons_append, List.append_assoc] at hparse
      simp only [List.cons_append, List.append_assoc]
      rw [hparse]
  | .arr xs =>
    cases fuel with
    | zero => simp [printChars] at hfuel
    | succ fuel =>
      cases xs with
      | nil => simp [printChars, printChars.printArrChars, parseFuel]
      | cons x tl =>
        have hmem := supportedList_mem hsup
        obtain ⟨a, as, hpa, ha⟩ := printArrChars_head_not_rbracket x tl
        simp only [printChars, List.cons_append, List.append_assoc, parseFuel]
        simp only [show ('[' : Char) ≠ 'n' by decide, show ('[' : Char) ≠ 't' by decide,
          show ('[' : Char) ≠ 'f' by decide, show ('[' : Char) ≠ '"' by decide, ↓reduceIte]
        have hnot : ∀ r, printChars.printArrChars (x :: tl) ++ ']' :: rest ≠ ']' :: r := by
          intro r heq
          rw [hpa] at heq
          simp only [List.cons_append, List.cons.injEq] at heq
          exact ha heq.1
        split
        · exact absurd ‹_› (hnot _)
        · have hrec := parseArrFuel_printArrChars (x :: tl) [] rest fuel (by simp)
            (fun z hz r f hr hf => parseFuel_printChars z (hmem z hz) r f hr hf)
            (by
              simp only [printChars, List.length_cons, List.length_append] at hfuel
              omega)
          simpa using hrec
  | .obj kvs =>
    cases fuel with
    | zero => simp [printChars] at hfuel
    | succ fuel =>
      cases kvs with
      | nil => simp [printChars, printChars.printObjChars, parseFuel]
      | cons kv tl =>
        cases kv with
        | mk k val =>
          have hmem := supportedEntries_mem hsup
          have hhead : ∃ as, printChars.printObjChars ((k, val) :: tl) = '"' :: as := by
            cases tl <;> simp [printChars.printObjChars, printStringChars]
          obtain ⟨as, has⟩ := hhead
          simp only [printChars, List.cons_append, List.append_assoc, parseFuel]
          simp only [show ('{' : Char) ≠ 'n' by decide, show ('{' : Char) ≠ 't' by decide,
            show ('{' : Char) ≠ 'f' by decide, show ('{' : Char) ≠ '"' by decide,
            show ('{' : Char) ≠ '[' by decide, ↓reduceIte]
          have hnot : ∀ r, printChars.printObjChars ((k, val) :: tl) ++ '}' :: rest ≠ '}' :: r := by
            intro r heq
            rw [has] at heq
            simp only [List.cons_append, List.cons.injEq] at heq
            exact absurd heq.1 (by decide)
          split
          · exact absurd ‹_› (hnot _)
          · have hrec := parseObjFuel_printObjChars ((k, val) :: tl) [] rest fuel (by simp)
              (fun z hz => (hmem z hz).1)
              (fun z hz r f hr hf => parseFuel_printChars z.2 (hmem z hz).2 r f hr hf)
              (by
                simp only [printChars, List.length_cons, List.length_append] at hfuel
                omega)
            simpa using hrec
termination_by sizeOf v
decreasing_by
  · subst ‹xs = _›; have := List.sizeOf_lt_of_mem hz; decreasing_tactic
  · subst ‹kvs = _›; subst ‹kv = _›
    have h1 := List.sizeOf_lt_of_mem hz
    have h2 : sizeOf z.2 < sizeOf z := by cases z; simp; omega
    simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at h1
    simp only [VJson.obj.sizeOf_spec, List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
    omega

/-- Exact string-level round-trip theorem for the verified JSON subset. -/
theorem parse_print (v : VJson) (h : v.Supported) :
    parse (print v) = some v := by
  simp only [parse, print, String.toList_ofList]
  have hp := parseFuel_printChars v h [] ((printChars v).length + 1)
    (by intro c hc; cases hc) (by omega)
  simp only [List.append_nil] at hp
  rw [hp]

/-- Exact string-to-`Lean.Json` round-trip theorem for the verified JSON subset. -/
theorem parseJson_print (v : VJson) (h : v.Supported) :
    parseJson (print v) = some v.toJson := by
  simp [parseJson, parse_print v h]

/-- Every Lean JSON number survives exact serialization, including its decimal scale. -/
@[simp] theorem parseJson_print_ofNumber (n : JsonNumber) :
    parseJson (print (VJson.ofNumber n)) = some (.num n) := by
  rw [parseJson_print _ (VJson.supported_ofNumber n), VJson.toJson_ofNumber]

/-- End-to-end string-level validation round-trip for any `LawfulModel` whose
    `dumpJsonValue a` is represented by a `Supported` `VJson`. -/
theorem validateVerified_of_dumpJsonValue {α : Type} [Model α] [LawfulModel α]
    (a : α) (v : VJson) (hsup : v.Supported) (heq : v.toJson = Model.dumpJsonValue a) :
    validateVerified (α := α) (print v) = .ok a := by
  simp only [validateVerified, validateWith, parseJson_print v hsup, heq]
  exact Model.validate_dumpJsonValue a

end Leandantic.VerifiedJson
