import Lean.Data.Json
import Leandantic.Model

/-!
# Verified JSON string round-trip subset

`Lean.Json.parse` (`Lean.Json.Parser.anyCore`) and `Lean.Json.compress` (`Lean.Json.render`)
are `partial` in Lean 4.35.0, so the kernel cannot unfold them to prove an unconditional
string-level round-trip theorem for `Model.validateJson (Model.dumpJson a)` without adding
an axiom.

This module provides a **total** JSON AST (`VJson`), printer (`print`), and
parser (`parse`) with **no new axioms** (only Lean's standard axioms `propext`,
`Classical.choice`, and `Quot.sound`), covering the fragment of `Lean.Json` values
produced by Leandantic models:
- `null`
- `Bool` (`true`, `false`)
- non-negative integers (`Nat`, corresponding to `Json.num ⟨Int.ofNat n, 0⟩`,
  rejecting RFC 8259 leading zeros such as `01`)
- strings over `SafeChar` (printable ASCII `0x20..0x7E` plus `\n`, `\r`, `\t`, with standard
  JSON escaping for `\"`, `\\`, `\n`, `\r`, `\t`; the parser rejects raw unescaped
  control characters `< 0x20` in both string values and object keys)
- arrays of `VJson`
- objects (`List (String × VJson)`) with `SafeString` keys

Main proved results (zero `sorry`, no new axioms, zero `native_decide`):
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

/-- Characters supported by the verified JSON string codec:
    printable ASCII (`0x20`–`0x7E`) plus `\n`, `\r`, `\t`. -/
def SafeChar (c : Char) : Prop :=
  (' ' ≤ c ∧ c ≤ '~') ∨ c = '\n' ∨ c = '\r' ∨ c = '\t'

/-- A string whose characters are all `SafeChar`. -/
def SafeString (s : String) : Prop :=
  ∀ c ∈ s.toList, SafeChar c

/-- Decidable check for `SafeChar`. -/
def isSafeChar (c : Char) : Bool :=
  (' ' ≤ c && c ≤ '~') || c == '\n' || c == '\r' || c == '\t'

theorem isSafeChar_iff (c : Char) : isSafeChar c = true ↔ SafeChar c := by
  simp only [isSafeChar, SafeChar, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- Decidable check for `SafeString`. -/
def isSafeString (s : String) : Bool :=
  s.toList.all isSafeChar

theorem isSafeString_iff (s : String) : isSafeString s = true ↔ SafeString s := by
  simp [isSafeString, SafeString, List.all_eq_true, isSafeChar_iff]

/-! ### Verified string escaping / unescaping -/

def escapeChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r']
  else if c = '\t' then ['\\', 't']
  else [c]

def escapeChars : List Char → List Char
  | [] => []
  | c :: cs => escapeChar c ++ escapeChars cs

def printStringChars (s : String) : List Char :=
  '"' :: escapeChars s.toList ++ ['"']

def parseStringBody : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: rest => some ([], rest)
  | '\\' :: c :: rest =>
    let decoded? : Option Char :=
      if c = '"' then some '"'
      else if c = '\\' then some '\\'
      else if c = 'n' then some '\n'
      else if c = 'r' then some '\r'
      else if c = 't' then some '\t'
      else none
    match decoded? with
    | none => none
    | some d =>
      match parseStringBody rest with
      | none => none
      | some (cs, rest') => some (d :: cs, rest')
  | '\\' :: [] => none
  | c :: rest =>
    if ' ' ≤ c then
      match parseStringBody rest with
      | none => none
      | some (cs, rest') => some (c :: cs, rest')
    else none

def parseStringChars : List Char → Option (String × List Char)
  | '"' :: rest =>
    match parseStringBody rest with
    | some (cs, rest') => some (String.ofList cs, rest')
    | none => none
  | _ => none

theorem parseStringBody_escapeChars (cs rest : List Char)
    (h : ∀ c ∈ cs, SafeChar c) :
    parseStringBody (escapeChars cs ++ '"' :: rest) = some (cs, rest) := by
  induction cs with
  | nil =>
    simp [escapeChars, parseStringBody]
  | cons c cs ih =>
    have hcs : ∀ x ∈ cs, SafeChar x := fun x hx => h x (by simp [hx])
    have ih' := ih hcs
    simp only [escapeChars, List.append_assoc]
    by_cases h1 : c = '"'
    · subst h1; simp [escapeChar, parseStringBody, ih']
    · by_cases h2 : c = '\\'
      · subst h2; simp [escapeChar, parseStringBody, ih']
      · by_cases h3 : c = '\n'
        · subst h3; simp [escapeChar, parseStringBody, ih']
        · by_cases h4 : c = '\r'
          · subst h4; simp [escapeChar, parseStringBody, ih']
          · by_cases h5 : c = '\t'
            · subst h5; simp [escapeChar, parseStringBody, ih']
            · have hsafe : SafeChar c := h c (by simp)
              have hge : ' ' ≤ c := by
                rcases hsafe with ⟨hlo, _⟩ | h' | h' | h'
                · exact hlo
                · exact absurd h' h3
                · exact absurd h' h4
                · exact absurd h' h5
              simp [escapeChar, h1, h2, h3, h4, h5, parseStringBody, hge, ih']

theorem parseStringChars_printStringChars (s : String) (rest : List Char)
    (h : SafeString s) :
    parseStringChars (printStringChars s ++ rest) = some (s, rest) := by
  simp only [printStringChars, List.cons_append, List.append_assoc, List.nil_append,
    parseStringChars]
  rw [parseStringBody_escapeChars s.toList rest h]
  simp [String.ofList_toList]

/-! ### Verified natural-number printing / parsing -/

def digitChar (d : Nat) : Char :=
  Char.ofNat ('0'.toNat + d)

def digitVal? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none

def printNatPos (n : Nat) : List Char :=
  if n < 10 then [digitChar n]
  else printNatPos (n / 10) ++ [digitChar (n % 10)]
termination_by n

def printNatChars (n : Nat) : List Char :=
  printNatPos n

def parseNatAcc (acc : Nat) : List Char → Nat × List Char
  | [] => (acc, [])
  | c :: cs =>
    match digitVal? c with
    | some d => parseNatAcc (acc * 10 + d) cs
    | none => (acc, c :: cs)

def parseNatChars : List Char → Option (Nat × List Char)
  | [] => none
  | c :: cs =>
    if c = '0' then
      match cs with
      | c' :: _ => if (digitVal? c').isSome then none else some (0, cs)
      | [] => some (0, [])
    else
      match digitVal? c with
      | some d => some (parseNatAcc d cs)
      | none => none

private theorem digitVal?_digitChar {d : Nat} (hd : d < 10) :
    digitVal? (digitChar d) = some d := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d
  all_goals first | rfl | omega

private theorem parseNatAcc_append (acc : Nat) (ds rest : List Char)
    (hds : ∀ c ∈ ds, ∃ d, digitVal? c = some d) :
    parseNatAcc acc (ds ++ rest) =
      parseNatAcc (parseNatAcc acc ds).1 rest := by
  induction ds generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨d, hd⟩ := hds c (by simp)
    simp only [List.cons_append, parseNatAcc, hd]
    exact ih (acc * 10 + d) (fun x hx => hds x (by simp [hx]))

private theorem printNatPos_all_digits (n : Nat) :
    ∀ c ∈ printNatPos n, ∃ d, digitVal? c = some d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold printNatPos
    split
    · next h =>
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact ⟨n, digitVal?_digitChar h⟩
    · next h =>
      intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | hc
      · exact ih (n / 10) (by omega) c hc
      · subst hc
        exact ⟨n % 10, digitVal?_digitChar (Nat.mod_lt n (by omega))⟩

private theorem parseNatAcc_printNatPos (acc n : Nat) (hacc : acc = 0 ∨ 0 < n) :
    (parseNatAcc acc (printNatPos n)).1 =
      acc * 10 ^ (printNatPos n).length + n := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    unfold printNatPos
    split
    · next h =>
      simp [parseNatAcc, digitVal?_digitChar h]
    · next h =>
      have hdiv_lt : n / 10 < n := by omega
      have hdiv_pos : 0 < n / 10 := by omega
      rw [parseNatAcc_append acc (printNatPos (n / 10)) [digitChar (n % 10)]
        (printNatPos_all_digits (n / 10))]
      rw [ih (n / 10) hdiv_lt acc (Or.inr hdiv_pos)]
      simp only [parseNatAcc, digitVal?_digitChar (Nat.mod_lt n (by omega)),
        List.length_append, List.length_singleton, Nat.pow_succ]
      rw [Nat.add_mul, Nat.mul_assoc]
      omega

private theorem printNatPos_head_ne_zero {n : Nat} (hn : 0 < n) :
    (printNatPos n).head? ≠ some '0' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold printNatPos
    split
    · next h =>
      rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
      all_goals first | omega | decide
    · next h =>
      have hdiv_pos : 0 < n / 10 := by omega
      have hdiv_lt : n / 10 < n := by omega
      have hne : printNatPos (n / 10) ≠ [] := by
        unfold printNatPos; split <;> simp
      have hhd := ih (n / 10) hdiv_lt hdiv_pos
      cases hp : printNatPos (n / 10) with
      | nil => exact absurd hp hne
      | cons c cs =>
        rw [hp] at hhd
        simpa [List.cons_append] using hhd

theorem parseNatChars_printNatChars (n : Nat) (rest : List Char)
    (hrest : ∀ c, rest.head? = some c → digitVal? c = none) :
    parseNatChars (printNatChars n ++ rest) = some (n, rest) := by
  cases n with
  | zero =>
    have h0 : printNatChars 0 = ['0'] := by unfold printNatChars printNatPos; rfl
    rw [h0]
    cases rest with
    | nil => rfl
    | cons r rs =>
      have hr : digitVal? r = none := hrest r rfl
      simp [parseNatChars, hr]
  | succ m =>
    have hne : printNatPos (m + 1) ≠ [] := by
      unfold printNatPos
      split <;> simp
    have hnz : (printNatPos (m + 1)).head? ≠ some '0' :=
      printNatPos_head_ne_zero (Nat.succ_pos m)
    cases hcons : printNatPos (m + 1) with
    | nil => exact absurd hcons hne
    | cons c cs =>
      rw [hcons] at hnz
      have hc0 : c ≠ '0' := by
        intro heq; apply hnz; simp [heq]
      have hc : ∃ d, digitVal? c = some d :=
        printNatPos_all_digits (m + 1) c (by rw [hcons]; simp)
      obtain ⟨d, hd⟩ := hc
      have hcs : ∀ x ∈ cs, ∃ d', digitVal? x = some d' :=
        fun x hx => printNatPos_all_digits (m + 1) x (by rw [hcons]; simp [hx])
      simp only [printNatChars, hcons, List.cons_append, parseNatChars, hc0, ↓reduceIte, hd]
      rw [parseNatAcc_append d cs rest hcs]
      have hval : (parseNatAcc d cs).1 = m + 1 := by
        have h0 := parseNatAcc_printNatPos 0 (m + 1) (Or.inl rfl)
        rw [hcons] at h0
        simp only [parseNatAcc, hd, Nat.zero_mul, Nat.zero_add] at h0
        exact h0
      rw [hval]
      cases rest with
      | nil => simp [parseNatAcc]
      | cons r rs =>
        have hr : digitVal? r = none := hrest r rfl
        simp [parseNatAcc, hr]

/-! ### Verified JSON AST, printer, parser, and exact round-trip theorem -/

/-- A total, structurally-inductive JSON AST covering the Leandantic model subset. -/
inductive VJson where
  | null
  | bool (b : Bool)
  | nat (n : Nat)
  | str (s : String)
  | arr (xs : List VJson)
  | obj (kvs : List (String × VJson))
  deriving Repr

/-- Convert `VJson` into `Lean.Json`. -/
def VJson.toJson : VJson → Json
  | .null => .null
  | .bool b => .bool b
  | .nat n => .num ⟨Int.ofNat n, 0⟩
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

/-- Every string and object key inside `v` consists of `SafeChar`s. -/
def VJson.Supported : VJson → Prop
  | .null => True
  | .bool _ => True
  | .nat _ => True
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
  | .nat _ => true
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

/-- Total verified JSON printer (compact, no whitespace). -/
def printChars : VJson → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .nat n => printNatChars n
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
      else
        match parseNatChars (c :: rest) with
        | some (n, r) => some (.nat n, r)
        | none => none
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

/-- Validate a JSON string with the verified parser and a Leandantic `Model`. -/
def validateVerified {α : Type} [Model α] (s : String) : Except ValidationError α :=
  match parseJson s with
  | none =>
    .error ⟨Model.name (α := α), #[ErrorDetail.mk #[] .jsonInvalid "Invalid JSON (verified subset)" none]⟩
  | some j => Model.validate j

/-! ### Fuel bound and round-trip proof -/

private theorem printNatChars_first_digit (n : Nat) :
    ∃ c cs, printNatChars n = c :: cs ∧ ∃ d, digitVal? c = some d := by
  have hne : printNatPos n ≠ [] := by
    unfold printNatPos; split <;> simp
  cases h : printNatPos n with
  | nil => exact absurd h hne
  | cons c cs =>
    exact ⟨c, cs, h, printNatPos_all_digits n c (by rw [h]; simp)⟩

private theorem digit_not_special {c : Char} {d : Nat} (hd : digitVal? c = some d) :
    c ≠ 'n' ∧ c ≠ 't' ∧ c ≠ 'f' ∧ c ≠ '"' ∧ c ≠ '[' ∧ c ≠ '{' ∧ c ≠ ']' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (intro heq; subst heq; cases hd)

private theorem printChars_head_not_rbracket (u : VJson) :
    ∃ c cs, printChars u = c :: cs ∧ c ≠ ']' := by
  cases u with
  | null => exact ⟨'n', ['u', 'l', 'l'], rfl, by decide⟩
  | bool b =>
    cases b
    · exact ⟨'f', ['a', 'l', 's', 'e'], rfl, by decide⟩
    · exact ⟨'t', ['r', 'u', 'e'], rfl, by decide⟩
  | nat n =>
    obtain ⟨c, cs, hcc, d, hd⟩ := printNatChars_first_digit n
    exact ⟨c, cs, hcc, (digit_not_special hd).2.2.2.2.2.2⟩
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
    (ih : ∀ x ∈ xs, ∀ r f, (∀ c, r.head? = some c → digitVal? c = none) →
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
        have hx := ih x (by simp) (']' :: rest) fuel (by intro c hc; cases hc; rfl) (by
          simp only [printChars.printArrChars] at hfuel; omega)
        simp only [printChars.printArrChars, parseFuel.parseArrFuel, hx]
      | cons y ys =>
        have hx := ih x (by simp) (',' :: (printChars.printArrChars (y :: ys) ++ ']' :: rest)) fuel
          (by intro c hc; cases hc; rfl) (by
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
    (ih : ∀ kv ∈ kvs, ∀ r f, (∀ c, r.head? = some c → digitVal? c = none) →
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
          ih (k, v) (by simp) ('}' :: rest) fuel (by intro c hc; cases hc; rfl) (by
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
            (by intro c hc; cases hc; rfl) (by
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

/-- Main streaming round-trip theorem: `parseFuel` inverts `printChars` for any `Supported` `VJson`. -/
theorem parseFuel_printChars (v : VJson) (hsup : v.Supported)
    (rest : List Char) (fuel : Nat)
    (hrest : ∀ c, rest.head? = some c → digitVal? c = none)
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
  | .nat n =>
    cases fuel with
    | zero =>
      obtain ⟨c, cs, hcc, _⟩ := printNatChars_first_digit n
      simp [printChars, hcc] at hfuel
    | succ fuel =>
      obtain ⟨c, cs, hcc, d, hd⟩ := printNatChars_first_digit n
      have ⟨hn, ht, hf, hq, hb, ho, _⟩ := digit_not_special hd
      have hparse := parseNatChars_printNatChars n rest hrest
      simp only [printChars]
      rw [hcc] at hparse ⊢
      simp only [List.cons_append, parseFuel, hn, ht, hf, hq, hb, ho, ↓reduceIte]
      rw [← List.cons_append, hparse]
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

/-- End-to-end string-level validation round-trip for any `LawfulModel` whose
    `dumpJsonValue a` is represented by a `Supported` `VJson`. Zero axioms beyond
    standard Lean (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem validateVerified_of_dumpJsonValue {α : Type} [Model α] [LawfulModel α]
    (a : α) (v : VJson) (hsup : v.Supported) (heq : v.toJson = Model.dumpJsonValue a) :
    validateVerified (α := α) (print v) = .ok a := by
  simp only [validateVerified, parseJson_print v hsup, heq]
  exact Model.validate_dumpJsonValue a

end Leandantic.VerifiedJson
