import Leandantic.Limits

/-! Runtime JSON output preserving both components of a Lean.JsonNumber. -/
namespace Leandantic.JsonOutput
open Lean

/-- Lean's default formatting drops trailing zeros and can emit invalid scaled
zeros. Write ordinary fixed-point money amounts directly. For large scales,
use an exponent, keeping both parts within the default input limits whenever
possible. An arbitrary scale must never allocate that many padding zeros. -/
def number (n : JsonNumber) : String :=
  if n.exponent == 0 then toString n.mantissa
  else
    let limits : JsonLimits := {}
    let places :=
      if n.exponent ≤ 16 then n.exponent
      else if n.exponent < limits.maxMantissaDigits + limits.maxExponent then
        n.exponent - limits.maxExponent
      else 0
    let suffix := if places == n.exponent then "" else "e-" ++ toString (n.exponent - places)
    if places == 0 then toString n.mantissa ++ suffix
    else
      let ds := (toString n.mantissa.natAbs).toList
      let sign := if n.mantissa < 0 then "-" else ""
      if ds.length ≤ places then
        let zeros := String.ofList (List.replicate (places - ds.length) '0')
        sign ++ "0." ++ zeros ++ String.ofList ds ++ suffix
      else
        let split := ds.length - places
        sign ++ String.ofList (ds.take split) ++ "." ++ String.ofList (ds.drop split) ++ suffix

/-! ### Independent decimal specifications and limit-safety theorems -/

/-- Fold base-ten ASCII digit values from left to right. -/
def foldDigits (acc : Nat) (cs : List Char) : Nat :=
  cs.foldl (fun a c => a * 10 + (c.toNat - 48)) acc

private def splitAtChar (sep : Char) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | c :: cs =>
    if c = sep then ([], some cs)
    else
      let (pre, suf) := splitAtChar sep cs
      (c :: pre, suf)

private def validIntDigits (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all Char.isDigit && (cs.head? != some '0' || cs.length == 1)

private def validPosDigits (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all Char.isDigit && cs.head? != some '0'

/-- Independent RFC-8259-style decimal parser for tokens emitted by `JsonOutput.number`,
recovering both exact mantissa and decimal exponent while rejecting malformed syntax,
empty integer or fractional parts, redundant `-0`, and zero exponents (`e-0`). -/
def parseDecimal (s : String) : Option JsonNumber :=
  let (neg, rest0) := match s.toList with
    | '-' :: cs => (true, cs)
    | cs => (false, cs)
  let (mantChars, expPart?) := splitAtChar 'e' rest0
  let expVal? : Option Nat := match expPart? with
    | none => some 0
    | some ('-' :: expDigits) =>
      if validPosDigits expDigits then some (foldDigits 0 expDigits) else none
    | some _ => none
  match expVal? with
  | none => none
  | some expVal =>
    let (intDigits, fracPart?) := splitAtChar '.' mantChars
    if !validIntDigits intDigits then none
    else
      let fracDigits? : Option (List Char) := match fracPart? with
        | none => some []
        | some fd => if !fd.isEmpty && fd.all Char.isDigit then some fd else none
      match fracDigits? with
      | none => none
      | some fracDigits =>
        let mag := foldDigits 0 (intDigits ++ fracDigits)
        let scale := fracDigits.length + expVal
        if neg then
          if 0 < mag then some ⟨-Int.ofNat mag, scale⟩ else none
        else
          some ⟨Int.ofNat mag, scale⟩

private def digits10 (n : Nat) : List Char :=
  if n < 10 then [Nat.digitChar n]
  else digits10 (n / 10) ++ [Nat.digitChar (n % 10)]
termination_by n

private theorem digitChar_isDigit {d : Nat} (hd : d < 10) :
    (Nat.digitChar d).isDigit = true := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d
  all_goals first | decide | omega

private theorem digitChar_val {d : Nat} (hd : d < 10) :
    (Nat.digitChar d).toNat - 48 = d := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d
  all_goals first | decide | omega

private theorem digitChar_ne_zero {d : Nat} (h0 : 0 < d) (hd : d < 10) :
    Nat.digitChar d ≠ '0' := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d
  all_goals first | decide | omega

private theorem toDigitsCore_eq_digits10 :
    ∀ (fuel n : Nat) (acc : List Char),
      n < fuel → Nat.toDigitsCore 10 fuel n acc = digits10 n ++ acc
  | 0, _, _, h => by omega
  | fuel + 1, n, acc, h => by
    rw [Nat.toDigitsCore]
    by_cases h10 : n < 10
    · have hdiv : n / 10 = 0 := by omega
      have hmod : n % 10 = n := Nat.mod_eq_of_lt h10
      simp only [hdiv, hmod, ↓reduceIte]
      conv => rhs; lhs; unfold digits10
      simp [h10]
    · have hdiv_ne : n / 10 ≠ 0 := by omega
      have hdiv_lt : n / 10 < fuel := by omega
      simp only [hdiv_ne, ↓reduceIte]
      change Nat.toDigitsCore 10 fuel (n / 10) ((n % 10).digitChar :: acc) = digits10 n ++ acc
      rw [toDigitsCore_eq_digits10 fuel (n / 10) ((n % 10).digitChar :: acc) hdiv_lt]
      conv => rhs; lhs; unfold digits10
      simp [h10, List.append_assoc]

private theorem nat_toDigits_eq (n : Nat) :
    Nat.toDigits 10 n = digits10 n := by
  rw [Nat.toDigits, toDigitsCore_eq_digits10 (n + 1) n [] (by omega), List.append_nil]

private theorem nat_repr_toList (n : Nat) :
    (Nat.repr n).toList = digits10 n := by
  change (String.ofList (Nat.toDigits 10 n)).toList = digits10 n
  rw [nat_toDigits_eq, String.toList_ofList]

private theorem nat_toString_toList (n : Nat) :
    (toString n).toList = digits10 n :=
  nat_repr_toList n

private theorem int_repr_toList (m : Int) :
    (Int.repr m).toList = (if m < 0 then ['-'] else []) ++ digits10 m.natAbs := by
  cases m with
  | ofNat k =>
    have h1 : Int.repr (Int.ofNat k) = Nat.repr k := rfl
    rw [h1, nat_repr_toList, Int.ofNat_eq_natCast]
    have hlt : ¬ ((k : Int) < 0) := by omega
    simp [hlt]
  | negSucc k =>
    have hlt : Int.negSucc k < 0 := Int.negSucc_lt_zero k
    simp only [hlt, ↓reduceIte, List.singleton_append, Int.natAbs_negSucc]
    change ("-" ++ String.ofList (Nat.toDigits 10 (k + 1))).toList = '-' :: digits10 (k + 1)
    simp [String.toList_append, nat_toDigits_eq]

private theorem int_toString_toList (m : Int) :
    (toString m).toList = (if m < 0 then ['-'] else []) ++ digits10 m.natAbs :=
  int_repr_toList m

private theorem digits10_ne_nil (n : Nat) : digits10 n ≠ [] := by
  unfold digits10
  split <;> simp

private theorem digits10_all_isDigit (n : Nat) :
    ∀ c ∈ digits10 n, c.isDigit = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold digits10
    split
    · next h =>
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact digitChar_isDigit h
    · next h =>
      intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact ih (n / 10) (by omega) c hc
      · exact digitChar_isDigit (Nat.mod_lt n (by omega))

private theorem digits10_zero : digits10 0 = ['0'] := by
  unfold digits10; rfl

private theorem digits10_head_ne_zero {n : Nat} (hn : 0 < n) :
    (digits10 n).head? ≠ some '0' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold digits10
    split
    · next h =>
      simp only [List.head?_cons, ne_eq, Option.some.injEq]
      exact digitChar_ne_zero hn h
    · next h =>
      have hne := digits10_ne_nil (n / 10)
      have hhd := ih (n / 10) (by omega) (by omega)
      cases hd : digits10 (n / 10) with
      | nil => exact absurd hd hne
      | cons c cs =>
        rw [hd] at hhd
        simpa [List.cons_append] using hhd

private theorem digits10_pos_of_length_gt_one {n : Nat} (h : 1 < (digits10 n).length) :
    0 < n := by
  cases n with
  | zero => rw [digits10_zero] at h; contradiction
  | succ k => omega

private theorem isDigit_ne_e {c : Char} (h : c.isDigit = true) : c ≠ 'e' := by
  rintro rfl; contradiction

private theorem isDigit_ne_dot {c : Char} (h : c.isDigit = true) : c ≠ '.' := by
  rintro rfl; contradiction

private theorem isDigit_ne_minus {c : Char} (h : c.isDigit = true) : c ≠ '-' := by
  rintro rfl; contradiction

private theorem isDigit_ascii {c : Char} (h : c.isDigit = true) : c.toNat ≤ 127 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.le_trans (show c.toNat ≤ '9'.toNat from h.2) (by decide)

private theorem foldDigits_append (acc : Nat) (xs ys : List Char) :
    foldDigits acc (xs ++ ys) = foldDigits (foldDigits acc xs) ys := by
  simp [foldDigits, List.foldl_append]

private theorem foldDigits_cons (acc : Nat) (c : Char) (cs : List Char) :
    foldDigits acc (c :: cs) = foldDigits (acc * 10 + (c.toNat - 48)) cs := by
  simp only [foldDigits, List.foldl_cons]

private theorem foldDigits_replicate_zero (k : Nat) :
    foldDigits 0 (List.replicate k '0') = 0 := by
  have hz : '0'.toNat - 48 = 0 := by decide
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, foldDigits_cons, hz]
    exact ih

private theorem foldDigits_digits10 (acc n : Nat) :
    foldDigits acc (digits10 n) = acc * 10 ^ (digits10 n).length + n := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    unfold digits10
    split
    · next h =>
      simp only [foldDigits, List.foldl_cons, List.foldl_nil, digitChar_val h,
        List.length_singleton, Nat.pow_one]
    · next h =>
      rw [foldDigits_append, ih (n / 10) (by omega) acc]
      simp only [foldDigits, List.foldl_cons, List.foldl_nil,
        digitChar_val (Nat.mod_lt n (by omega)),
        List.length_append, List.length_singleton, Nat.pow_succ]
      rw [Nat.add_mul, Nat.mul_assoc]
      omega

private theorem foldDigits_zero_digits10 (n : Nat) :
    foldDigits 0 (digits10 n) = n := by
  simpa using foldDigits_digits10 0 n

private theorem foldDigits_mono (acc : Nat) (cs : List Char) :
    acc ≤ foldDigits acc cs := by
  induction cs generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons c cs ih =>
    rw [foldDigits_cons]
    exact Nat.le_trans (by omega) (ih _)

private theorem splitAtChar_of_not_mem {sep : Char} {xs : List Char} (h : sep ∉ xs) :
    splitAtChar sep xs = (xs, none) := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have hne : c ≠ sep := fun heq => h (by simp [heq])
    have hcs : sep ∉ cs := fun hm => h (by simp [hm])
    simp [splitAtChar, hne, ih hcs]

private theorem splitAtChar_append_sep {sep : Char} {xs ys : List Char} (h : sep ∉ xs) :
    splitAtChar sep (xs ++ sep :: ys) = (xs, some ys) := by
  induction xs with
  | nil => simp [splitAtChar]
  | cons c cs ih =>
    have hne : c ≠ sep := fun heq => h (by simp [heq])
    have hcs : sep ∉ cs := fun hm => h (by simp [hm])
    simp [splitAtChar, hne, ih hcs]

private theorem validIntDigits_digits10 (n : Nat) :
    validIntDigits (digits10 n) = true := by
  cases n with
  | zero => rw [digits10_zero]; rfl
  | succ k =>
    unfold validIntDigits
    have hne : (digits10 (k + 1)).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (digits10_ne_nil (k + 1))
    have hall : (digits10 (k + 1)).all Char.isDigit = true :=
      List.all_eq_true.mpr (digits10_all_isDigit (k + 1))
    have hhd : ((digits10 (k + 1)).head? != some '0') = true :=
      bne_iff_ne.mpr (digits10_head_ne_zero (by omega))
    simp [hne, hall, hhd]

private theorem validPosDigits_digits10 {n : Nat} (hn : 0 < n) :
    validPosDigits (digits10 n) = true := by
  unfold validPosDigits
  have hne : (digits10 n).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (digits10_ne_nil n)
  have hall : (digits10 n).all Char.isDigit = true :=
    List.all_eq_true.mpr (digits10_all_isDigit n)
  have hhd : ((digits10 n).head? != some '0') = true :=
    bne_iff_ne.mpr (digits10_head_ne_zero hn)
  simp [hne, hall, hhd]

private theorem validIntDigits_take_digits10 {n split : Nat}
    (hpos : 0 < n) (hs1 : 1 ≤ split) (hs2 : split ≤ (digits10 n).length) :
    validIntDigits ((digits10 n).take split) = true := by
  unfold validIntDigits
  have hlen : ((digits10 n).take split).length = split :=
    List.length_take_of_le hs2
  have hne : ((digits10 n).take split).isEmpty = false := by
    cases ht : (digits10 n).take split with
    | nil => rw [ht] at hlen; simp at hlen; omega
    | cons _ _ => rfl
  have hall : ((digits10 n).take split).all Char.isDigit = true :=
    List.all_eq_true.mpr fun c hc =>
      digits10_all_isDigit n c (List.mem_of_mem_take hc)
  have hhd : (((digits10 n).take split).head? != some '0') = true := by
    apply bne_iff_ne.mpr
    rcases split with _ | k
    · omega
    · cases hd : digits10 n with
      | nil => exact absurd hd (digits10_ne_nil n)
      | cons c cs =>
        have h0 := digits10_head_ne_zero hpos
        rw [hd] at h0
        simpa using h0
  simp [hne, hall, hhd]

private theorem strip_sign_split (m : Int) (body : List Char)
    (hbody_nonempty : body ≠ []) (hbody_no_minus : body.head? ≠ some '-') :
    (match ((if m < 0 then ['-'] else []) ++ body) with
     | '-' :: cs => (true, cs)
     | cs => (false, cs)) = (decide (m < 0), body) := by
  by_cases hm : m < 0
  · simp [hm]
  · simp only [hm, ↓reduceIte, List.nil_append, decide_false]
    cases body with
    | nil => exact absurd rfl hbody_nonempty
    | cons c cs =>
      have hc : c ≠ '-' := by
        intro heq; apply hbody_no_minus; simp [heq]
      cases cs <;> simp [hc]

private theorem parseDecimal_of_parts (m : Int) (intDigits fracDigits : List Char) (exp : Nat)
    (hint : validIntDigits intDigits = true)
    (hfrac : fracDigits = [] ∨ (!fracDigits.isEmpty && fracDigits.all Char.isDigit) = true)
    (hval : foldDigits 0 (intDigits ++ fracDigits) = m.natAbs) :
    let signChars := if m < 0 then ['-'] else []
    let mantChars := if fracDigits.isEmpty then intDigits else intDigits ++ '.' :: fracDigits
    let expChars := if exp = 0 then [] else 'e' :: '-' :: digits10 exp
    parseDecimal (String.ofList (signChars ++ mantChars ++ expChars)) =
      some ⟨m, fracDigits.length + exp⟩ := by
  dsimp only
  have hint_all : ∀ c ∈ intDigits, c.isDigit = true := by
    unfold validIntDigits at hint
    simp only [Bool.and_eq_true] at hint
    exact List.all_eq_true.mp hint.1.2
  have hint_ne : intDigits ≠ [] := by
    unfold validIntDigits at hint
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hint
    exact List.isEmpty_eq_false_iff.mp hint.1.1
  have hfrac_all : ∀ c ∈ fracDigits, c.isDigit = true := by
    rcases hfrac with rfl | hf
    · intro _ h; simp at h
    · simp only [Bool.and_eq_true] at hf
      exact List.all_eq_true.mp hf.2
  have hmant_ne : (if fracDigits.isEmpty then intDigits else intDigits ++ '.' :: fracDigits) ≠ [] := by
    split
    · exact hint_ne
    · intro h
      cases intDigits with
      | nil => exact hint_ne rfl
      | cons _ _ => simp at h
  let body := (if fracDigits.isEmpty then intDigits else intDigits ++ '.' :: fracDigits) ++
    (if exp = 0 then [] else 'e' :: '-' :: digits10 exp)
  have hbody_ne : body ≠ [] := by
    intro h
    have := List.append_eq_nil_iff.mp h
    exact hmant_ne this.1
  have hbody_no_minus : body.head? ≠ some '-' := by
    cases hi : intDigits with
    | nil => exact absurd hi hint_ne
    | cons c cs =>
      have hc : c ≠ '-' := isDigit_ne_minus (hint_all c (by rw [hi]; simp))
      dsimp only [body]
      rw [hi]
      split <;> simp [List.cons_append, hc]
  have hmant_no_e : 'e' ∉ (if fracDigits.isEmpty then intDigits else intDigits ++ '.' :: fracDigits) := by
    intro he
    split at he
    · exact isDigit_ne_e (hint_all 'e' he) rfl
    · simp only [List.mem_append, List.mem_cons] at he
      rcases he with he | he | he
      · exact isDigit_ne_e (hint_all 'e' he) rfl
      · contradiction
      · exact isDigit_ne_e (hfrac_all 'e' he) rfl
  have hint_no_dot : '.' ∉ intDigits := fun hd => isDigit_ne_dot (hint_all '.' hd) rfl
  unfold parseDecimal
  rw [String.toList_ofList, List.append_assoc]
  rw [strip_sign_split m body hbody_ne hbody_no_minus]
  dsimp only [body]
  have hexp_split :
      (let (mant, expPart?) := splitAtChar 'e'
        ((if fracDigits.isEmpty then intDigits else intDigits ++ '.' :: fracDigits) ++
          if exp = 0 then [] else 'e' :: '-' :: digits10 exp)
       let expVal? : Option Nat := match expPart? with
         | none => some 0
         | some ('-' :: expDigits) =>
           if validPosDigits expDigits then some (foldDigits 0 expDigits) else none
         | some _ => none
       (mant, expVal?)) =
      (if fracDigits.isEmpty then intDigits else intDigits ++ '.' :: fracDigits, some exp) := by
    by_cases he0 : exp = 0
    · subst he0
      simp only [↓reduceIte, List.append_nil]
      rw [splitAtChar_of_not_mem hmant_no_e]
    · have hexp_pos : 0 < exp := by omega
      simp only [he0, ↓reduceIte]
      rw [splitAtChar_append_sep hmant_no_e]
      simp [validPosDigits_digits10 hexp_pos, foldDigits_zero_digits10]
  have hmant_split :
      (let (idig, fpart?) := splitAtChar '.'
        (if fracDigits.isEmpty then intDigits else intDigits ++ '.' :: fracDigits)
       let fd? : Option (List Char) := match fpart? with
         | none => some []
         | some fd => if !fd.isEmpty && fd.all Char.isDigit then some fd else none
       (idig, fd?)) = (intDigits, some fracDigits) := by
    rcases hfrac with rfl | hf
    · simp only [List.isEmpty_nil, ↓reduceIte]
      rw [splitAtChar_of_not_mem hint_no_dot]
    · have hne_f : fracDigits.isEmpty = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
        exact hf.1
      simp only [hne_f, Bool.false_eq_true, ↓reduceIte]
      rw [splitAtChar_append_sep hint_no_dot]
      simp [hf]
  rcases h1 : splitAtChar 'e'
    ((if fracDigits.isEmpty then intDigits else intDigits ++ '.' :: fracDigits) ++
      if exp = 0 then [] else 'e' :: '-' :: digits10 exp) with ⟨mant1, expPart1⟩
  rw [h1] at hexp_split
  dsimp only at hexp_split
  injection hexp_split with hmant_eq hexp_eq
  rw [hexp_eq]
  dsimp only
  subst hmant_eq
  rcases h2 : splitAtChar '.'
    (if fracDigits.isEmpty then intDigits else intDigits ++ '.' :: fracDigits) with ⟨idig2, fpart2⟩
  rw [h2] at hmant_split
  dsimp only at hmant_split
  injection hmant_split with hidig_eq hfd_eq
  subst hidig_eq
  simp only [hint, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hfd_eq]
  dsimp only
  rw [hval]
  cases m with
  | ofNat k =>
    have hlt : ¬ (Int.ofNat k < 0) := by
      rw [Int.ofNat_eq_natCast]; omega
    have hna : (Int.ofNat k).natAbs = k := rfl
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hna]
  | negSucc k =>
    have hlt : Int.negSucc k < 0 := Int.negSucc_lt_zero k
    have hpos : 0 < k + 1 := by omega
    have hneg : -Int.ofNat (k + 1) = Int.negSucc k := rfl
    simp only [hlt, decide_true, ↓reduceIte, Int.natAbs_negSucc, hpos, hneg]

/-- Integer JSON numbers (`exponent = 0`) format directly as `toString n.mantissa`. -/
theorem number_exponent_zero (m : Int) :
    number ⟨m, 0⟩ = toString m := by
  simp [number]

/-- `JsonOutput.number` preserves both `mantissa` and `exponent` for every `JsonNumber`. -/
theorem parseDecimal_number (n : JsonNumber) :
    parseDecimal (number n) = some n := by
  rcases n with ⟨m, e⟩
  unfold number
  dsimp only
  by_cases he0 : e == 0
  · have he : e = 0 := beq_iff_eq.mp he0
    subst he
    simp only [beq_self_eq_true, ↓reduceIte]
    have hs : toString m =
        String.ofList ((if m < 0 then ['-'] else []) ++ digits10 m.natAbs ++ []) := by
      rw [List.append_nil, ← int_toString_toList m, String.ofList_toList]
    rw [hs]
    simpa using parseDecimal_of_parts m (digits10 m.natAbs) [] 0
      (validIntDigits_digits10 m.natAbs) (Or.inl rfl)
      (by simpa using foldDigits_zero_digits10 m.natAbs)
  · have he0_f : (e == 0) = false := Bool.eq_false_iff.mpr he0
    simp only [he0_f, Bool.false_eq_true, ↓reduceIte]
    have he_pos : 0 < e := by
      have : e ≠ 0 := beq_eq_false_iff_ne.mp he0_f
      omega
    let limits : JsonLimits := {}
    let places :=
      if e ≤ 16 then e
      else if e < limits.maxMantissaDigits + limits.maxExponent then e - limits.maxExponent
      else 0
    have hplaces_le : places ≤ e := by
      dsimp only [places, limits]; split <;> (try split) <;> omega
    by_cases hp0 : places == 0
    · have hp : places = 0 := beq_iff_eq.mp hp0
      have hpe' : ((0 : Nat) == e) = false := beq_eq_false_iff_ne.mpr (by omega)
      change parseDecimal (
        let suffix := if places == e then "" else "e-" ++ toString (e - places)
        if places == 0 then toString m ++ suffix
        else
          let ds := (toString m.natAbs).toList
          let sign := if m < 0 then "-" else ""
          if ds.length ≤ places then
            let zeros := String.ofList (List.replicate (places - ds.length) '0')
            sign ++ "0." ++ zeros ++ String.ofList ds ++ suffix
          else
            let split := ds.length - places
            sign ++ String.ofList (ds.take split) ++ "." ++ String.ofList (ds.drop split) ++ suffix
      ) = some ⟨m, e⟩
      simp only [hp, hpe', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Nat.sub_zero]
      have hs : toString m ++ ("e-" ++ toString e) =
          String.ofList ((if m < 0 then ['-'] else []) ++ digits10 m.natAbs ++
            ('e' :: '-' :: digits10 e)) := by
        calc toString m ++ ("e-" ++ toString e)
          _ = String.ofList (toString m ++ ("e-" ++ toString e)).toList :=
              String.ofList_toList.symm
          _ = String.ofList ((if m < 0 then ['-'] else []) ++ digits10 m.natAbs ++
                ('e' :: '-' :: digits10 e)) := by
              congr 1
              rw [String.toList_append, String.toList_append, int_toString_toList,
                nat_toString_toList]
              rfl
      rw [hs]
      have hmain := parseDecimal_of_parts m (digits10 m.natAbs) [] e
        (validIntDigits_digits10 m.natAbs) (Or.inl rfl)
        (by simpa using foldDigits_zero_digits10 m.natAbs)
      dsimp only at hmain
      have he_ne : e ≠ 0 := by omega
      simpa [he_ne] using hmain
    · have hp0_f : (places == 0) = false := Bool.eq_false_iff.mpr hp0
      have hp_pos : 0 < places := by
        have : places ≠ 0 := beq_eq_false_iff_ne.mp hp0_f
        omega
      change parseDecimal (
        let suffix := if places == e then "" else "e-" ++ toString (e - places)
        if places == 0 then toString m ++ suffix
        else
          let ds := (toString m.natAbs).toList
          let sign := if m < 0 then "-" else ""
          if ds.length ≤ places then
            let zeros := String.ofList (List.replicate (places - ds.length) '0')
            sign ++ "0." ++ zeros ++ String.ofList ds ++ suffix
          else
            let split := ds.length - places
            sign ++ String.ofList (ds.take split) ++ "." ++ String.ofList (ds.drop split) ++ suffix
      ) = some ⟨m, e⟩
      dsimp only
      simp only [hp0_f, Bool.false_eq_true, ↓reduceIte]
      have hsuf_chars :
          (if places == e then "" else "e-" ++ toString (e - places)).toList =
            (if e - places = 0 then [] else 'e' :: '-' :: digits10 (e - places)) := by
        by_cases hpe : places == e
        · have heq : places = e := beq_iff_eq.mp hpe
          have hsub : e - places = 0 := by omega
          simp [hpe, hsub]
        · have hpe_f : (places == e) = false := Bool.eq_false_iff.mpr hpe
          have hne : places ≠ e := beq_eq_false_iff_ne.mp hpe_f
          have hsub : e - places ≠ 0 := by omega
          simp only [hpe_f, Bool.false_eq_true, ↓reduceIte, hsub]
          rw [String.toList_append, nat_toString_toList]
          rfl
      by_cases hle : (toString m.natAbs).toList.length ≤ places
      · simp only [hle, ↓reduceIte]
        rw [nat_toString_toList] at hle ⊢
        let frac := List.replicate (places - (digits10 m.natAbs).length) '0' ++ digits10 m.natAbs
        have hfrac_len : frac.length = places := by
          simp only [frac, List.length_append, List.length_replicate]
          omega
        have hfrac_ne : frac.isEmpty = false := by
          cases hf : frac with
          | nil => rw [hf] at hfrac_len; simp at hfrac_len; omega
          | cons _ _ => rfl
        have hfrac_all : frac.all Char.isDigit = true := by
          apply List.all_eq_true.mpr
          intro c hc
          simp only [frac, List.mem_append, List.mem_replicate] at hc
          rcases hc with ⟨_, rfl⟩ | hc
          · rfl
          · exact digits10_all_isDigit m.natAbs c hc
        have hfold : foldDigits 0 (['0'] ++ frac) = m.natAbs := by
          have hz : '0' :: frac =
              List.replicate (places - (digits10 m.natAbs).length + 1) '0' ++ digits10 m.natAbs := by
            simp [frac, List.replicate_succ]
          change foldDigits 0 ('0' :: frac) = m.natAbs
          rw [hz, foldDigits_append, foldDigits_replicate_zero, foldDigits_zero_digits10]
        have hstr :
            ((if m < 0 then "-" else "") ++ "0." ++
              String.ofList (List.replicate (places - (digits10 m.natAbs).length) '0') ++
              String.ofList (digits10 m.natAbs) ++
              if places == e then "" else "e-" ++ toString (e - places)) =
            String.ofList ((if m < 0 then ['-'] else []) ++
              (if frac.isEmpty then ['0'] else ['0'] ++ '.' :: frac) ++
              (if e - places = 0 then [] else 'e' :: '-' :: digits10 (e - places))) := by
          calc _ = String.ofList (((if m < 0 then "-" else "") ++ "0." ++
              String.ofList (List.replicate (places - (digits10 m.natAbs).length) '0') ++
              String.ofList (digits10 m.natAbs) ++
              if places == e then "" else "e-" ++ toString (e - places)).toList) :=
              String.ofList_toList.symm
            _ = _ := by
              congr 1
              simp only [hfrac_ne, Bool.false_eq_true, ↓reduceIte, String.toList_append,
                String.toList_ofList, hsuf_chars, frac, List.append_assoc, List.cons_append]
              by_cases hm : m < 0 <;> simp [hm]
        rw [hstr]
        have hmain := parseDecimal_of_parts m ['0'] frac (e - places)
          (by rfl) (Or.inr (by simp [hfrac_ne, hfrac_all])) hfold
        dsimp only at hmain
        rw [hmain]
        congr 1
        simp only [hfrac_len]
        have : places + (e - places) = e := by omega
        rw [this]
      · simp only [hle, ↓reduceIte]
        rw [nat_toString_toList] at hle ⊢
        have hgt : places < (digits10 m.natAbs).length := by omega
        have hsplit_pos : 1 ≤ (digits10 m.natAbs).length - places := by omega
        have hsplit_le : (digits10 m.natAbs).length - places ≤ (digits10 m.natAbs).length := by omega
        have hm_pos : 0 < m.natAbs := digits10_pos_of_length_gt_one (by omega)
        let intPart := (digits10 m.natAbs).take ((digits10 m.natAbs).length - places)
        let frac := (digits10 m.natAbs).drop ((digits10 m.natAbs).length - places)
        have hfrac_len : frac.length = places := by
          simp only [frac, List.length_drop]
          omega
        have hfrac_ne : frac.isEmpty = false := by
          cases hf : frac with
          | nil => rw [hf] at hfrac_len; simp at hfrac_len; omega
          | cons _ _ => rfl
        have hfrac_all : frac.all Char.isDigit = true :=
          List.all_eq_true.mpr fun c hc =>
            digits10_all_isDigit m.natAbs c (List.mem_of_mem_drop hc)
        have hfold : foldDigits 0 (intPart ++ frac) = m.natAbs := by
          simp only [intPart, frac, List.take_append_drop]
          exact foldDigits_zero_digits10 m.natAbs
        have hint_ok : validIntDigits intPart = true :=
          validIntDigits_take_digits10 hm_pos hsplit_pos hsplit_le
        have hstr :
            ((if m < 0 then "-" else "") ++ String.ofList intPart ++ "." ++
              String.ofList frac ++
              if places == e then "" else "e-" ++ toString (e - places)) =
            String.ofList ((if m < 0 then ['-'] else []) ++
              (if frac.isEmpty then intPart else intPart ++ '.' :: frac) ++
              (if e - places = 0 then [] else 'e' :: '-' :: digits10 (e - places))) := by
          calc _ = String.ofList (((if m < 0 then "-" else "") ++ String.ofList intPart ++ "." ++
              String.ofList frac ++
              if places == e then "" else "e-" ++ toString (e - places)).toList) :=
              String.ofList_toList.symm
            _ = _ := by
              congr 1
              simp only [hfrac_ne, Bool.false_eq_true, ↓reduceIte, String.toList_append,
                String.toList_ofList, hsuf_chars, List.append_assoc, List.cons_append]
              by_cases hm : m < 0 <;> simp [hm]
        rw [hstr]
        have hmain := parseDecimal_of_parts m intPart frac (e - places)
          hint_ok (Or.inr (by simp [hfrac_ne, hfrac_all])) hfold
        dsimp only at hmain
        rw [hmain]
        congr 1
        simp only [hfrac_len]
        have : places + (e - places) = e := by omega
        rw [this]

private theorem not_mem_e_toString_int (m : Int) : 'e' ∉ (toString m).toList := by
  rw [int_toString_toList]
  intro h
  simp only [List.mem_append] at h
  rcases h with h | h
  · by_cases hm : m < 0 <;> simp [hm] at h
  · exact isDigit_ne_e (digits10_all_isDigit m.natAbs 'e' h) rfl

private theorem not_mem_dot_toString_int (m : Int) : '.' ∉ (toString m).toList := by
  rw [int_toString_toList]
  intro h
  simp only [List.mem_append] at h
  rcases h with h | h
  · by_cases hm : m < 0 <;> simp [hm] at h
  · exact isDigit_ne_dot (digits10_all_isDigit m.natAbs '.' h) rfl

private theorem not_mem_dot_toString_nat (k : Nat) : '.' ∉ (toString k).toList := by
  rw [nat_toString_toList]
  intro h
  exact isDigit_ne_dot (digits10_all_isDigit k '.' h) rfl

private theorem not_mem_e_digits10 (k : Nat) : 'e' ∉ digits10 k := by
  intro h
  exact isDigit_ne_e (digits10_all_isDigit k 'e' h) rfl

/-- `JsonOutput.number` emits scientific notation (`e-...`) iff `16 < n.exponent`. -/
theorem number_has_exponent_iff (n : JsonNumber) :
    'e' ∈ (number n).toList ↔ 16 < n.exponent := by
  rcases n with ⟨m, e⟩
  unfold number
  dsimp only
  by_cases he0 : e == 0
  · have he : e = 0 := beq_iff_eq.mp he0
    subst he
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨fun h => absurd h (not_mem_e_toString_int m), fun h => by omega⟩
  · have he0_f : (e == 0) = false := Bool.eq_false_iff.mpr he0
    simp only [he0_f, Bool.false_eq_true, ↓reduceIte]
    have he_pos : 0 < e := by
      have : e ≠ 0 := beq_eq_false_iff_ne.mp he0_f
      omega
    by_cases h16 : e ≤ 16
    · simp only [h16, ↓reduceIte, beq_self_eq_true, he0_f, Bool.false_eq_true, String.append_empty]
      constructor
      · intro hmem
        exfalso
        rw [nat_toString_toList] at hmem
        split at hmem
        · simp only [String.toList_append, String.toList_ofList, List.mem_append,
            List.mem_replicate] at hmem
          rcases hmem with ((h | h) | h) | h
          · by_cases hm : m < 0 <;> simp [hm] at h
          · simp at h
          · exact absurd h.2 (by decide)
          · exact not_mem_e_digits10 m.natAbs h
        · simp only [String.toList_append, String.toList_ofList, List.mem_append] at hmem
          rcases hmem with ((h | h) | h) | h
          · by_cases hm : m < 0 <;> simp [hm] at h
          · exact not_mem_e_digits10 m.natAbs (List.mem_of_mem_take h)
          · simp at h
          · exact not_mem_e_digits10 m.natAbs (List.mem_of_mem_drop h)
      · intro hgt; omega
    · have hgt : 16 < e := by omega
      simp only [h16, ↓reduceIte]
      let places := if e < 4096 + 400 then e - 400 else 0
      have hpe : (places == e) = false := by
        apply beq_eq_false_iff_ne.mpr
        dsimp only [places]; split <;> omega
      change 'e' ∈ (
        let suffix := if places == e then "" else "e-" ++ toString (e - places)
        if places == 0 then toString m ++ suffix
        else
          let ds := (toString m.natAbs).toList
          let sign := if m < 0 then "-" else ""
          if ds.length ≤ places then
            let zeros := String.ofList (List.replicate (places - ds.length) '0')
            sign ++ "0." ++ zeros ++ String.ofList ds ++ suffix
          else
            let split := ds.length - places
            sign ++ String.ofList (ds.take split) ++ "." ++ String.ofList (ds.drop split) ++ suffix
      ).toList ↔ 16 < e
      dsimp only
      rw [hpe]
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro _; exact hgt
      · intro _
        split
        · simp [String.toList_append]
        · split <;> simp [String.toList_append]

/-- `JsonOutput.number` emits a decimal point (`.`) iff `1 ≤ n.exponent ≤ 16`
or `400 < n.exponent < 4496`. -/
theorem number_has_dot_iff (n : JsonNumber) :
    '.' ∈ (number n).toList ↔
      (1 ≤ n.exponent ∧ n.exponent ≤ 16) ∨ (400 < n.exponent ∧ n.exponent < 4496) := by
  rcases n with ⟨m, e⟩
  unfold number
  dsimp only
  by_cases he0 : e == 0
  · have he : e = 0 := beq_iff_eq.mp he0
    subst he
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨fun h => absurd h (not_mem_dot_toString_int m), fun h => by omega⟩
  · have he0_f : (e == 0) = false := Bool.eq_false_iff.mpr he0
    simp only [he0_f, Bool.false_eq_true, ↓reduceIte]
    have he_pos : 0 < e := by
      have : e ≠ 0 := beq_eq_false_iff_ne.mp he0_f
      omega
    by_cases h16 : e ≤ 16
    · simp only [h16, ↓reduceIte, beq_self_eq_true, he0_f, Bool.false_eq_true]
      constructor
      · intro _; exact Or.inl ⟨by omega, trivial⟩
      · intro _
        split <;> simp [String.toList_append]
    · by_cases h400 : e ≤ 400
      · have hlt : e < 4096 + 400 := by omega
        have hsub : e - 400 = 0 := by omega
        have hpe : ((0 : Nat) == e) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [h16, ↓reduceIte]
        change '.' ∈ (
          let places := if e < 4096 + 400 then e - 400 else 0
          let suffix := if places == e then "" else "e-" ++ toString (e - places)
          if places == 0 then toString m ++ suffix
          else
            let ds := (toString m.natAbs).toList
            let sign := if m < 0 then "-" else ""
            if ds.length ≤ places then
              let zeros := String.ofList (List.replicate (places - ds.length) '0')
              sign ++ "0." ++ zeros ++ String.ofList ds ++ suffix
            else
              let split := ds.length - places
              sign ++ String.ofList (ds.take split) ++ "." ++ String.ofList (ds.drop split) ++ suffix
        ).toList ↔ _
        simp only [hlt, ↓reduceIte, hsub, hpe, Bool.false_eq_true, beq_self_eq_true, Nat.sub_zero]
        constructor
        · intro hmem
          exfalso
          rw [String.toList_append, String.toList_append] at hmem
          simp only [List.mem_append] at hmem
          rcases hmem with h | h | h
          · exact not_mem_dot_toString_int m h
          · simp at h
          · exact not_mem_dot_toString_nat e h
        · rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact False.elim h
          · omega
      · by_cases h4496 : e < 4496
        · have hlt : e < 4096 + 400 := h4496
          have hp0 : ((e - 400) == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp only [h16, ↓reduceIte]
          change '.' ∈ (
            let places := if e < 4096 + 400 then e - 400 else 0
            let suffix := if places == e then "" else "e-" ++ toString (e - places)
            if places == 0 then toString m ++ suffix
            else
              let ds := (toString m.natAbs).toList
              let sign := if m < 0 then "-" else ""
              if ds.length ≤ places then
                let zeros := String.ofList (List.replicate (places - ds.length) '0')
                sign ++ "0." ++ zeros ++ String.ofList ds ++ suffix
              else
                let split := ds.length - places
                sign ++ String.ofList (ds.take split) ++ "." ++ String.ofList (ds.drop split) ++ suffix
          ).toList ↔ _
          simp only [hlt, ↓reduceIte, hp0, Bool.false_eq_true]
          constructor
          · intro _; exact Or.inr ⟨by omega, trivial⟩
          · intro _
            split <;> simp [String.toList_append]
        · have hlt : ¬ (e < 4096 + 400) := h4496
          have hpe : ((0 : Nat) == e) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp only [h16, ↓reduceIte]
          change '.' ∈ (
            let places := if e < 4096 + 400 then e - 400 else 0
            let suffix := if places == e then "" else "e-" ++ toString (e - places)
            if places == 0 then toString m ++ suffix
            else
              let ds := (toString m.natAbs).toList
              let sign := if m < 0 then "-" else ""
              if ds.length ≤ places then
                let zeros := String.ofList (List.replicate (places - ds.length) '0')
                sign ++ "0." ++ zeros ++ String.ofList ds ++ suffix
              else
                let split := ds.length - places
                sign ++ String.ofList (ds.take split) ++ "." ++ String.ofList (ds.drop split) ++ suffix
          ).toList ↔ _
          simp only [hlt, ↓reduceIte, hpe, Bool.false_eq_true, beq_self_eq_true, Nat.sub_zero]
          constructor
          · intro hmem
            exfalso
            rw [String.toList_append, String.toList_append] at hmem
            simp only [List.mem_append] at hmem
            rcases hmem with h | h | h
            · exact not_mem_dot_toString_int m h
            · simp at h
            · exact not_mem_dot_toString_nat e h
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact False.elim h

/-! ### `JsonLimits.scan` acceptance for bounded `JsonNumber` outputs -/

private theorem utf8ByteSize_of_ascii {s : String} (h : ∀ c ∈ s.toList, c.toNat ≤ 127) :
    s.utf8ByteSize = s.toList.length := by
  have hs : s = String.ofList s.toList := String.ofList_toList.symm
  conv => lhs; rw [hs]
  rw [← String.size_toByteArray, String.toByteArray_ofList]
  simp only [List.utf8Encode, List.size_toByteArray]
  have haux : ∀ (cs : List Char), (∀ c ∈ cs, c.toNat ≤ 127) →
      (cs.flatMap String.utf8EncodeChar).length = cs.length := by
    intro cs hcs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have hc : c.toNat ≤ 127 := hcs c (by simp)
      have hr := ih (fun x hx => hcs x (by simp [hx]))
      simp [String.utf8EncodeChar, hc, hr]
  exact haux s.toList h

private abbrev ScanState :=
  Option (Option ErrorDetail) × Bool × Bool × Nat × Bool × Bool × Bool × Nat × Nat × Nat

private def mkScanState (prevDigit inExp expStart : Bool) (expVal md off : Nat) : ScanState :=
  (none, false, false, 0, prevDigit, inExp, expStart, expVal, md, off)

private theorem scan_forIn_digits {F : Char → ScanState → Id (ForInStep ScanState)}
    (lim : JsonLimits)
    (hstep : ∀ (c : Char) (prev : Bool) (ev md off : Nat),
      c.isDigit = true → md + 1 ≤ lim.maxMantissaDigits →
      F c (mkScanState prev false false ev md off) =
        pure (ForInStep.yield (mkScanState true false false ev (md + 1) (off + 1))))
    (ds rest : List Char) (prev : Bool) (ev md off : Nat)
    (hne : ds ≠ [])
    (hall : ∀ c ∈ ds, c.isDigit = true)
    (hmd : md + ds.length ≤ lim.maxMantissaDigits) :
    forIn (m := Id) (ds ++ rest) (mkScanState prev false false ev md off) F =
      forIn (m := Id) rest (mkScanState true false false ev (md + ds.length) (off + ds.length)) F := by
  induction ds generalizing prev md off with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    have hc : c.isDigit = true := hall c (by simp)
    have hmd1 : md + 1 ≤ lim.maxMantissaDigits := by simp at hmd; omega
    rw [List.cons_append, List.forIn_cons, hstep c prev ev md off hc hmd1]
    dsimp only [pure, bind]
    cases cs with
    | nil =>
      simp
    | cons c' cs' =>
      have hcs_ne : c' :: cs' ≠ [] := by simp
      have hcs_all : ∀ x ∈ c' :: cs', x.isDigit = true :=
        fun x hx => hall x (List.mem_cons_of_mem c hx)
      have hcs_md : (md + 1) + (c' :: cs').length ≤ lim.maxMantissaDigits := by
        simp at hmd ⊢; omega
      rw [ih true (md + 1) (off + 1) hcs_ne hcs_all hcs_md]
      have h1 : md + 1 + (c' :: cs').length = md + (c :: c' :: cs').length := by simp; omega
      have h2 : off + 1 + (c' :: cs').length = off + (c :: c' :: cs').length := by simp; omega
      rw [h1, h2]

private theorem scan_forIn_expDigits {F : Char → ScanState → Id (ForInStep ScanState)}
    (lim : JsonLimits)
    (hstep : ∀ (c : Char) (prev expStart : Bool) (ev off : Nat),
      c.isDigit = true → ev * 10 + (c.toNat - 48) ≤ lim.maxExponent →
      F c (mkScanState prev true expStart ev 0 off) =
        pure (ForInStep.yield (mkScanState prev true false (ev * 10 + (c.toNat - 48)) 0 (off + 1))))
    (ds : List Char) (prev expStart : Bool) (ev off : Nat)
    (hall : ∀ c ∈ ds, c.isDigit = true)
    (hbound : foldDigits ev ds ≤ lim.maxExponent) :
    ∃ (prev' expStart' : Bool) (ev' off' : Nat),
      forIn (m := Id) ds (mkScanState prev true expStart ev 0 off) F =
        pure (mkScanState prev' true expStart' ev' 0 off') := by
  induction ds generalizing prev expStart ev off with
  | nil =>
    exact ⟨prev, expStart, ev, off, rfl⟩
  | cons c cs ih =>
    have hc : c.isDigit = true := hall c (by simp)
    rw [foldDigits_cons] at hbound
    have hnext : ev * 10 + (c.toNat - 48) ≤ lim.maxExponent :=
      Nat.le_trans (foldDigits_mono _ cs) hbound
    rw [List.forIn_cons, hstep c prev expStart ev off hc hnext]
    dsimp only [pure, bind]
    exact ih prev false (ev * 10 + (c.toNat - 48)) (off + 1)
      (fun x hx => hall x (List.mem_cons_of_mem c hx)) hbound

private theorem scan_structured_token (s : String)
    (signDigits intDigits fracDigits expDigits : List Char)
    (hs : s.toList = signDigits ++ intDigits ++
      (if fracDigits.isEmpty then [] else '.' :: fracDigits) ++
      (if expDigits.isEmpty then [] else 'e' :: '-' :: expDigits))
    (hsign : signDigits = [] ∨ signDigits = ['-'])
    (hint_ne : intDigits ≠ [])
    (hint_dig : ∀ c ∈ intDigits, c.isDigit = true)
    (hfrac_dig : ∀ c ∈ fracDigits, c.isDigit = true)
    (hexp_dig : ∀ c ∈ expDigits, c.isDigit = true)
    (hmd_bound : intDigits.length + fracDigits.length ≤ 4096)
    (hexp_bound : foldDigits 0 expDigits ≤ 400)
    (hexp_len : expDigits.length ≤ 3) :
    JsonLimits.scan {} s = none := by
  have hascii : ∀ c ∈ s.toList, c.toNat ≤ 127 := by
    rw [hs]
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with ((hc | hc) | hc) | hc
    · rcases hsign with rfl | rfl
      · simp at hc
      · simp at hc; subst hc; decide
    · exact isDigit_ascii (hint_dig c hc)
    · split at hc
      · simp at hc
      · simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · decide
        · exact isDigit_ascii (hfrac_dig c hc)
    · split at hc
      · simp at hc
      · simp only [List.mem_cons] at hc
        rcases hc with rfl | rfl | hc
        · decide
        · decide
        · exact isDigit_ascii (hexp_dig c hc)
  have hsign_len : signDigits.length ≤ 1 := by rcases hsign with rfl | rfl <;> simp
  have hfrac_part_len : (if fracDigits.isEmpty then ([] : List Char) else '.' :: fracDigits).length ≤
      fracDigits.length + 1 := by split <;> simp
  have hexp_part_len : (if expDigits.isEmpty then ([] : List Char) else 'e' :: '-' :: expDigits).length ≤
      expDigits.length + 2 := by split <;> simp
  have hbytes : ¬ (s.utf8ByteSize > ({} : JsonLimits).maxBytes) := by
    rw [utf8ByteSize_of_ascii hascii, hs]
    simp only [List.length_append]
    change ¬ (_ > 8 * 1024 * 1024)
    omega
  unfold JsonLimits.scan
  simp only [hbytes, ↓reduceIte, String.forIn_eq_forIn_toList]
  rw [hs]
  simp only [List.append_assoc]
  generalize hF_def : (fun (c : Char) (__s : ScanState) => _) = F
  have hF_digit : ∀ (c : Char) (prev : Bool) (ev md off : Nat),
      c.isDigit = true → md + 1 ≤ ({} : JsonLimits).maxMantissaDigits →
      F c (mkScanState prev false false ev md off) =
        pure (ForInStep.yield (mkScanState true false false ev (md + 1) (off + 1))) := by
    intro c prev ev md off hc hmd1
    rw [← hF_def]
    have h1 : ¬ (md + 1 > 4096) := by change md + 1 ≤ 4096 at hmd1; omega
    have hnq : (c == '"') = false := beq_eq_false_iff_ne.mpr (by rintro rfl; contradiction)
    have hnb : (c == '[' || c == '{') = false := by
      simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨by rintro rfl; contradiction, by rintro rfl; contradiction⟩
    have hnc : (c == ']' || c == '}') = false := by
      simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨by rintro rfl; contradiction, by rintro rfl; contradiction⟩
    have hne_e : ((c == 'e' || c == 'E') && prev) = false := by
      have : (c == 'e' || c == 'E') = false := by
        simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨isDigit_ne_e hc, by rintro rfl; contradiction⟩
      simp [this]
    simp [mkScanState, hc, h1, hnq, hnb, hnc, hne_e]
  have hF_minus_init :
      F '-' (mkScanState false false false 0 0 0) =
        pure (ForInStep.yield (mkScanState false false false 0 0 1)) := by
    rw [← hF_def]; rfl
  have hF_dot : ∀ (ev md off : Nat),
      F '.' (mkScanState true false false ev md off) =
        pure (ForInStep.yield (mkScanState false false false ev md (off + 1))) := by
    intro ev md off; rw [← hF_def]; rfl
  have hF_e : ∀ (ev md off : Nat),
      F 'e' (mkScanState true false false ev md off) =
        pure (ForInStep.yield (mkScanState false true true 0 0 (off + 1))) := by
    intro ev md off; rw [← hF_def]; rfl
  have hF_exp_minus : ∀ (off : Nat),
      F '-' (mkScanState false true true 0 0 off) =
        pure (ForInStep.yield (mkScanState false true false 0 0 (off + 1))) := by
    intro off; rw [← hF_def]; rfl
  have hF_exp_digit : ∀ (c : Char) (prev expStart : Bool) (ev off : Nat),
      c.isDigit = true → ev * 10 + (c.toNat - 48) ≤ ({} : JsonLimits).maxExponent →
      F c (mkScanState prev true expStart ev 0 off) =
        pure (ForInStep.yield
          (mkScanState prev true false (ev * 10 + (c.toNat - 48)) 0 (off + 1))) := by
    intro c prev expStart ev off hc hev
    rw [← hF_def]
    change ev * 10 + (c.toNat - 48) ≤ 400 at hev
    have h48 : '0'.toNat = 48 := by decide
    dsimp only [mkScanState]
    simp only [hc, ↓reduceIte, Bool.false_eq_true, h48]
    have hmin : min (ev * 10 + (c.toNat - 48)) (400 + 1) =
        ev * 10 + (c.toNat - 48) := Nat.min_eq_left (by omega)
    have hgt : ¬ (ev * 10 + (c.toNat - 48) > 400) := by omega
    rw [hmin]
    simp only [hgt, ↓reduceIte]
  suffices hrun : ∃ (p ie es : Bool) (ev md off : Nat),
      forIn (m := Id)
        (signDigits ++ (intDigits ++ ((if fracDigits.isEmpty then [] else '.' :: fracDigits) ++
          if expDigits.isEmpty then [] else 'e' :: '-' :: expDigits)))
        (mkScanState false false false 0 0 0) F =
      pure (mkScanState p ie es ev md off) by
    rcases hrun with ⟨p, ie, es, ev, md, off, hfor⟩
    dsimp only [mkScanState] at hfor
    rw [hfor]
    rfl
  have hsign_step : ∃ off0 : Nat,
      forIn (m := Id)
        (signDigits ++ (intDigits ++ ((if fracDigits.isEmpty then [] else '.' :: fracDigits) ++
          if expDigits.isEmpty then [] else 'e' :: '-' :: expDigits)))
        (mkScanState false false false 0 0 0) F =
      forIn (m := Id)
        (intDigits ++ ((if fracDigits.isEmpty then [] else '.' :: fracDigits) ++
          if expDigits.isEmpty then [] else 'e' :: '-' :: expDigits))
        (mkScanState false false false 0 0 off0) F := by
    rcases hsign with rfl | rfl
    · exact ⟨0, rfl⟩
    · refine ⟨1, ?_⟩
      rw [List.singleton_append, List.forIn_cons, hF_minus_init]
      rfl
  rcases hsign_step with ⟨off0, hs0⟩
  rw [hs0]
  rw [scan_forIn_digits {} hF_digit intDigits _ false 0 0 off0 hint_ne hint_dig (by change 0 + intDigits.length ≤ 4096; omega)]
  have hfrac_step : ∃ (md1 off1 : Nat),
      md1 ≤ 4096 ∧
      forIn (m := Id)
        ((if fracDigits.isEmpty then [] else '.' :: fracDigits) ++
          if expDigits.isEmpty then [] else 'e' :: '-' :: expDigits)
        (mkScanState true false false 0 (0 + intDigits.length) (off0 + intDigits.length)) F =
      forIn (m := Id)
        (if expDigits.isEmpty then [] else 'e' :: '-' :: expDigits)
        (mkScanState true false false 0 md1 off1) F := by
    cases hf : fracDigits with
    | nil =>
      exact ⟨0 + intDigits.length, off0 + intDigits.length, by omega, rfl⟩
    | cons fc fcs =>
      refine ⟨0 + intDigits.length + (fc :: fcs).length,
        off0 + intDigits.length + 1 + (fc :: fcs).length, by rw [hf] at hmd_bound; omega, ?_⟩
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      rw [List.forIn_cons, hF_dot]
      dsimp only [pure, bind]
      rw [← List.cons_append]
      exact scan_forIn_digits {} hF_digit (fc :: fcs) _ false 0 (0 + intDigits.length)
        (off0 + intDigits.length + 1) (by simp)
        (fun x hx => hfrac_dig x (by rw [hf]; exact hx))
        (by change 0 + intDigits.length + (fc :: fcs).length ≤ 4096; rw [hf] at hmd_bound; omega)
  rcases hfrac_step with ⟨md1, off1, _, hf1⟩
  rw [hf1]
  cases he : expDigits with
  | nil =>
    exact ⟨true, false, false, 0, md1, off1, rfl⟩
  | cons ec ecs =>
    obtain ⟨p', es', ev', off', hexp_for⟩ :=
      scan_forIn_expDigits {} hF_exp_digit (ec :: ecs) false false 0 (off1 + 1 + 1)
        (fun x hx => hexp_dig x (by rw [he]; exact hx))
        (by rw [← he]; exact hexp_bound)
    refine ⟨p', true, es', ev', 0, off', ?_⟩
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [List.forIn_cons, hF_e]
    dsimp only [pure, bind]
    rw [List.forIn_cons, hF_exp_minus]
    dsimp only [pure, bind]
    exact hexp_for

private theorem digits10_length_le_three {k : Nat} (hk : k ≤ 400) :
    (digits10 k).length ≤ 3 := by
  unfold digits10
  split
  · simp
  · unfold digits10
    split
    · simp
    · unfold digits10
      have hdiv2 : k / 10 / 10 < 10 := by omega
      simp [hdiv2]

/-- Every `JsonNumber` within the 4,096-digit mantissa bound and `< 4,496` exponent bound
formats to a token accepted by `JsonLimits.scan {}`. -/
theorem scan_number_eq_none (n : JsonNumber)
    (hm : (toString n.mantissa.natAbs).length ≤ 4096)
    (he : n.exponent < 4496) :
    JsonLimits.scan {} (number n) = none := by
  rcases n with ⟨m, e⟩
  dsimp only at hm he
  have hds_len : (digits10 m.natAbs).length ≤ 4096 := by
    have : (toString m.natAbs).toList.length = (toString m.natAbs).length := rfl
    rw [← nat_toString_toList, this]
    exact hm
  unfold number
  dsimp only
  let signDigits : List Char := if m < 0 then ['-'] else []
  have hsign : signDigits = [] ∨ signDigits = ['-'] := by
    dsimp only [signDigits]; by_cases h : m < 0 <;> simp [h]
  by_cases he0 : e == 0
  · simp only [he0, ↓reduceIte]
    exact scan_structured_token (toString m) signDigits (digits10 m.natAbs) [] []
      (by
        rw [int_toString_toList]
        simp [signDigits])
      hsign (digits10_ne_nil _) (digits10_all_isDigit _)
      (by intro _ h; simp at h) (by intro _ h; simp at h)
      (by simpa using hds_len) (by decide) (by decide)
  · have he0_f : (e == 0) = false := Bool.eq_false_iff.mpr he0
    simp only [he0_f, Bool.false_eq_true, ↓reduceIte]
    have he_pos : 0 < e := by
      have : e ≠ 0 := beq_eq_false_iff_ne.mp he0_f
      omega
    by_cases h16 : e ≤ 16
    · simp only [h16, ↓reduceIte, beq_self_eq_true, he0_f, Bool.false_eq_true, String.append_empty]
      by_cases hle : (toString m.natAbs).toList.length ≤ e
      · simp only [hle, ↓reduceIte]
        rw [nat_toString_toList] at hle
        let frac := List.replicate (e - (digits10 m.natAbs).length) '0' ++ digits10 m.natAbs
        have hfrac_len : frac.length = e := by
          simp only [frac, List.length_append, List.length_replicate]; omega
        have hfrac_ne : frac.isEmpty = false := by
          cases hf : frac with
          | nil => rw [hf] at hfrac_len; simp at hfrac_len; omega
          | cons _ _ => rfl
        have hfrac_dig : ∀ c ∈ frac, c.isDigit = true := by
          intro c hc
          simp only [frac, List.mem_append, List.mem_replicate] at hc
          rcases hc with ⟨_, rfl⟩ | hc
          · rfl
          · exact digits10_all_isDigit m.natAbs c hc
        apply scan_structured_token _ signDigits ['0'] frac []
        · rw [nat_toString_toList]
          simp only [hfrac_ne, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, List.append_nil,
            String.toList_append, String.toList_ofList, frac, signDigits]
          by_cases h : m < 0 <;> simp [h]
        · exact hsign
        · simp
        · intro c hc; simp at hc; subst hc; rfl
        · exact hfrac_dig
        · intro _ h; simp at h
        · simp only [List.length_singleton, hfrac_len]; omega
        · decide
        · decide
      · simp only [hle, ↓reduceIte]
        rw [nat_toString_toList] at hle
        have hgt : e < (digits10 m.natAbs).length := by omega
        let intPart := (digits10 m.natAbs).take ((digits10 m.natAbs).length - e)
        let frac := (digits10 m.natAbs).drop ((digits10 m.natAbs).length - e)
        have hint_len : intPart.length = (digits10 m.natAbs).length - e :=
          List.length_take_of_le (by omega)
        have hfrac_len : frac.length = e := by simp only [frac, List.length_drop]; omega
        have hint_ne : intPart ≠ [] := by
          intro h; rw [h] at hint_len; simp at hint_len; omega
        have hfrac_ne : frac.isEmpty = false := by
          cases hf : frac with
          | nil => rw [hf] at hfrac_len; simp at hfrac_len; omega
          | cons _ _ => rfl
        apply scan_structured_token _ signDigits intPart frac []
        · rw [nat_toString_toList]
          simp only [hfrac_ne, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, List.append_nil,
            String.toList_append, String.toList_ofList, intPart, frac, signDigits]
          by_cases h : m < 0 <;> simp [h]
        · exact hsign
        · exact hint_ne
        · intro c hc; exact digits10_all_isDigit m.natAbs c (List.mem_of_mem_take hc)
        · intro c hc; exact digits10_all_isDigit m.natAbs c (List.mem_of_mem_drop hc)
        · intro _ h; simp at h
        · rw [hint_len, hfrac_len]; omega
        · decide
        · decide
    · have hlt4496 : e < 4096 + 400 := he
      simp only [h16, ↓reduceIte]
      change JsonLimits.scan {} (
        let places := if e < 4096 + 400 then e - 400 else 0
        let suffix := if places == e then "" else "e-" ++ toString (e - places)
        if places == 0 then toString m ++ suffix
        else
          let ds := (toString m.natAbs).toList
          let sign := if m < 0 then "-" else ""
          if ds.length ≤ places then
            let zeros := String.ofList (List.replicate (places - ds.length) '0')
            sign ++ "0." ++ zeros ++ String.ofList ds ++ suffix
          else
            let split := ds.length - places
            sign ++ String.ofList (ds.take split) ++ "." ++ String.ofList (ds.drop split) ++ suffix
      ) = none
      simp only [hlt4496, ↓reduceIte]
      have hpe : ((e - 400) == e) = false := beq_eq_false_iff_ne.mpr (by omega)
      rw [hpe]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h400 : e ≤ 400
      · have hsub0 : e - 400 = 0 := by omega
        rw [hsub0]
        simp only [beq_self_eq_true, ↓reduceIte, Nat.sub_zero]
        have hexp_ne : (digits10 e).isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr (digits10_ne_nil e)
        apply scan_structured_token _ signDigits (digits10 m.natAbs) [] (digits10 e)
        · rw [String.toList_append, String.toList_append, int_toString_toList, nat_toString_toList]
          simp [hexp_ne, signDigits, List.append_assoc]
        · exact hsign
        · exact digits10_ne_nil _
        · exact digits10_all_isDigit _
        · intro _ h; simp at h
        · exact digits10_all_isDigit _
        · simpa using hds_len
        · rw [foldDigits_zero_digits10]; exact h400
        · exact digits10_length_le_three h400
      · have hp_ne : ((e - 400) == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hrem400 : e - (e - 400) = 400 := by omega
        simp only [hp_ne, Bool.false_eq_true, ↓reduceIte, hrem400]
        have hexp_ne : (digits10 400).isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr (digits10_ne_nil 400)
        have hp_pos : 1 ≤ e - 400 := by omega
        have hp_max : e - 400 ≤ 4095 := by omega
        by_cases hle : (toString m.natAbs).toList.length ≤ e - 400
        · simp only [hle, ↓reduceIte]
          rw [nat_toString_toList] at hle
          let frac := List.replicate ((e - 400) - (digits10 m.natAbs).length) '0' ++ digits10 m.natAbs
          have hfrac_len : frac.length = e - 400 := by
            simp only [frac, List.length_append, List.length_replicate]; omega
          have hfrac_ne : frac.isEmpty = false := by
            cases hf : frac with
            | nil => rw [hf] at hfrac_len; simp at hfrac_len; omega
            | cons _ _ => rfl
          have hfrac_dig : ∀ c ∈ frac, c.isDigit = true := by
            intro c hc
            simp only [frac, List.mem_append, List.mem_replicate] at hc
            rcases hc with ⟨_, rfl⟩ | hc
            · rfl
            · exact digits10_all_isDigit m.natAbs c hc
          apply scan_structured_token _ signDigits ['0'] frac (digits10 400)
          · rw [nat_toString_toList]
            simp only [hfrac_ne, hexp_ne, Bool.false_eq_true, ↓reduceIte, String.toList_append,
              String.toList_ofList, frac, signDigits]
            rw [nat_toString_toList 400]
            by_cases h : m < 0 <;> simp [h]
          · exact hsign
          · simp
          · intro c hc; simp at hc; subst hc; rfl
          · exact hfrac_dig
          · exact digits10_all_isDigit 400
          · simp only [List.length_singleton, hfrac_len]; omega
          · rw [foldDigits_zero_digits10]; decide
          · exact digits10_length_le_three (by decide)
        · simp only [hle, ↓reduceIte]
          rw [nat_toString_toList] at hle
          have hgt : e - 400 < (digits10 m.natAbs).length := by omega
          let intPart := (digits10 m.natAbs).take ((digits10 m.natAbs).length - (e - 400))
          let frac := (digits10 m.natAbs).drop ((digits10 m.natAbs).length - (e - 400))
          have hint_len : intPart.length = (digits10 m.natAbs).length - (e - 400) :=
            List.length_take_of_le (by omega)
          have hfrac_len : frac.length = e - 400 := by simp only [frac, List.length_drop]; omega
          have hint_ne : intPart ≠ [] := by
            intro h; rw [h] at hint_len; simp at hint_len; omega
          have hfrac_ne : frac.isEmpty = false := by
            cases hf : frac with
            | nil => rw [hf] at hfrac_len; simp at hfrac_len; omega
            | cons _ _ => rfl
          apply scan_structured_token _ signDigits intPart frac (digits10 400)
          · rw [nat_toString_toList]
            simp only [hfrac_ne, hexp_ne, Bool.false_eq_true, ↓reduceIte, String.toList_append,
              String.toList_ofList, intPart, frac, signDigits]
            rw [nat_toString_toList 400]
            by_cases h : m < 0 <;> simp [h]
          · exact hsign
          · exact hint_ne
          · intro c hc; exact digits10_all_isDigit m.natAbs c (List.mem_of_mem_take hc)
          · intro c hc; exact digits10_all_isDigit m.natAbs c (List.mem_of_mem_drop hc)
          · exact digits10_all_isDigit 400
          · rw [hint_len, hfrac_len]; omega
          · rw [foldDigits_zero_digits10]; decide
          · exact digits10_length_le_three (by decide)

private def newline (pretty : Bool) (depth : Nat) (s : String) : String :=
  if pretty then s.push '\n' ++ String.ofList (List.replicate (depth * 2) ' ') else s

/-- Reuse Lean's string escaping and traverse objects in sorted key order. -/
private partial def write (pretty : Bool) (depth : Nat) (acc : String) (j : Json) : String := Id.run do
  match j with
  | .null => return acc ++ "null"
  | .bool b => return acc ++ toString b
  | .str s => return Json.renderString s acc
  | .num n => return acc ++ number n
  | .arr xs =>
    if xs.isEmpty then return acc ++ "[]"
    let mut out := acc.push '['
    for h : i in [:xs.size] do
      if i > 0 then out := out.push ','
      out := write pretty (depth + 1) (newline pretty (depth + 1) out) xs[i]
    return (newline pretty depth out).push ']'
  | .obj kvs =>
    if kvs.isEmpty then return acc ++ "{}"
    let mut out := acc.push '{'
    let mut first := true
    for (k, v) in kvs do
      if !first then out := out.push ','
      first := false
      out := Json.renderString k (newline pretty (depth + 1) out)
      out := write pretty (depth + 1) (out ++ if pretty then ": " else ":") v
    return (newline pretty depth out).push '}'

def render (j : Json) (pretty := false) : String := write pretty 0 "" j

end Leandantic.JsonOutput
