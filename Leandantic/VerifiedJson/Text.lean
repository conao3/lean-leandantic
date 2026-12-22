import Lean.Data.Json

/-! Total string and natural-number token codecs and their round-trip laws. -/

namespace Leandantic.VerifiedJson
open Lean

/-- Characters supported by the verified JSON string codec:
    Unicode scalar values from U+0020 plus `\n`, `\r`, `\t`. -/
def SafeChar (c : Char) : Prop :=
  ' ' ≤ c ∨ c = '\n' ∨ c = '\r' ∨ c = '\t'

/-- A string whose characters are all `SafeChar`. -/
def SafeString (s : String) : Prop :=
  ∀ c ∈ s.toList, SafeChar c

/-- Decidable check for `SafeChar`. -/
def isSafeChar (c : Char) : Bool :=
  (' ' ≤ c) || c == '\n' || c == '\r' || c == '\t'

theorem isSafeChar_iff (c : Char) : isSafeChar c = true ↔ SafeChar c := by
  simp only [isSafeChar, SafeChar, Bool.or_eq_true,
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

def escapeCharsTR : List Char → List Char → List Char
  | [], acc => acc.reverse
  | c :: cs, acc => escapeCharsTR cs ((escapeChar c).reverseAux acc)

theorem escapeCharsTR_eq :
    ∀ (cs acc : List Char), escapeCharsTR cs acc = acc.reverse ++ escapeChars cs
  | [], acc => by simp [escapeCharsTR, escapeChars]
  | c :: cs, acc => by
    rw [escapeCharsTR, escapeCharsTR_eq cs, List.reverseAux_eq, List.reverse_append,
      List.reverse_reverse, List.append_assoc]
    rfl

def escapeCharsImpl (cs : List Char) : List Char :=
  escapeCharsTR cs []

@[csimp] theorem escapeChars_eq_impl : @escapeChars = @escapeCharsImpl := by
  funext cs
  simp [escapeCharsImpl, escapeCharsTR_eq]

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

def parseStringBodyTR : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | '"' :: rest, acc => some (acc.reverse, rest)
  | '\\' :: c :: rest, acc =>
    let decoded? : Option Char :=
      if c = '"' then some '"'
      else if c = '\\' then some '\\'
      else if c = 'n' then some '\n'
      else if c = 'r' then some '\r'
      else if c = 't' then some '\t'
      else none
    match decoded? with
    | none => none
    | some d => parseStringBodyTR rest (d :: acc)
  | '\\' :: [], _ => none
  | c :: rest, acc =>
    if ' ' ≤ c then parseStringBodyTR rest (c :: acc)
    else none

theorem parseStringBodyTR_eq (cs acc : List Char) :
    parseStringBodyTR cs acc =
      (parseStringBody cs).map fun (out, rest) => (acc.reverse ++ out, rest) := by
  induction cs, acc using parseStringBodyTR.induct with
  | case1 _ => rfl
  | case2 rest acc => simp [parseStringBodyTR, parseStringBody]
  | case3 c rest acc decoded? hdec =>
    have hdec' : (if c = '"' then some '"'
      else if c = '\\' then some '\\'
      else if c = 'n' then some '\n'
      else if c = 'r' then some '\r'
      else if c = 't' then some '\t'
      else none) = none := hdec
    simp [parseStringBodyTR, parseStringBody, hdec']
  | case4 c rest acc decoded? d hdec ih =>
    have hdec' : (if c = '"' then some '"'
      else if c = '\\' then some '\\'
      else if c = 'n' then some '\n'
      else if c = 'r' then some '\r'
      else if c = 't' then some '\t'
      else none) = some d := hdec
    simp only [parseStringBodyTR, parseStringBody, hdec', ih]
    cases parseStringBody rest <;> simp [List.append_assoc]
  | case5 _ => rfl
  | case6 c rest acc _ _ _ hge ih =>
    simp only [parseStringBodyTR, parseStringBody, hge, ↓reduceIte, ih]
    cases parseStringBody rest <;> simp [List.append_assoc]
  | case7 c rest acc _ _ _ hge =>
    simp [parseStringBodyTR, parseStringBody, hge]

def parseStringBodyImpl (cs : List Char) : Option (List Char × List Char) :=
  parseStringBodyTR cs []

@[csimp] theorem parseStringBody_eq_impl : @parseStringBody = @parseStringBodyImpl := by
  funext cs
  rw [parseStringBodyImpl, parseStringBodyTR_eq]
  cases parseStringBody cs <;> rfl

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
                rcases hsafe with hlo | h' | h' | h'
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

def printNatPosTR (n : Nat) (acc : List Char) : List Char :=
  if n < 10 then digitChar n :: acc
  else printNatPosTR (n / 10) (digitChar (n % 10) :: acc)
termination_by n

theorem printNatPosTR_eq (n : Nat) :
    ∀ (acc : List Char), printNatPosTR n acc = printNatPos n ++ acc := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc
    unfold printNatPosTR printNatPos
    split
    · rfl
    · rw [ih (n / 10) (by omega), List.append_assoc]
      rfl

def printNatPosImpl (n : Nat) : List Char :=
  printNatPosTR n []

@[csimp] theorem printNatPos_eq_impl : @printNatPos = @printNatPosImpl := by
  funext n
  simp [printNatPosImpl, printNatPosTR_eq]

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

theorem printNatChars_first_digit (n : Nat) :
    ∃ c cs, printNatChars n = c :: cs ∧ ∃ d, digitVal? c = some d := by
  have hne : printNatPos n ≠ [] := by
    unfold printNatPos; split <;> simp
  cases h : printNatPos n with
  | nil => exact absurd h hne
  | cons c cs =>
    exact ⟨c, cs, h, printNatPos_all_digits n c (by rw [h]; simp)⟩

end Leandantic.VerifiedJson
