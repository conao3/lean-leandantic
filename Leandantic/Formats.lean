import Leandantic.Codec

/-! Decimal codecs preserve the exact mantissa and decimal exponent. Formatted
strings retain their original spelling and carry proofs of their lexical checks. -/
namespace Leandantic.Codec
open Lean

/-- Signed integer, *lax* like `Codec.nat`: accepts `-24`, `-24.0` and `"-24"`.
Strict mode accepts only JSON numbers with stored exponent zero. -/
def int : Codec Int where
  decode p j := match j with
    | .num ⟨n, 0⟩ => .ok n
    | .num ⟨m, e + 1⟩ =>
      match decimalInt? m (e + 1) with
      | some n => .ok n
      | none => .fail p .intType "Input should be a valid integer, got a fractional number" j
    | .str s =>
      match checkIntegerCoercion s true with
      | .tooManyDigits =>
        .fail p .intParsing s!"Input should be a valid integer, quoted value exceeds {maxCoercionDigits} digits"
      | .invalidLargeInput =>
        .fail p .intParsing "Input should be a valid integer, unable to parse string as an integer"
      | .withinLimit =>
        match asciiInt? s with
        | some n => .ok n
        | none => .fail p .intParsing "Input should be a valid integer, unable to parse string as an integer" j
    | _ => .fail p .intType "Input should be a valid integer" j
  decodeStrict p j := match j with
    | .num ⟨n, 0⟩ => .ok n
    | .num _ => .fail p .intType "Input should be a valid integer without a fractional part or exponent" j
    | _ => .fail p .intType "Input should be a valid integer" j
  encode n := .num ⟨n, 0⟩
  jsonSchema := Json.mkObj [("type", "integer")]

/-- A JSON number decodes to precisely its mathematical value when that value
is an integer, regardless of its stored scale. -/
theorem int_decode_decimal_iff (p : Path) (m : Int) (scale : Nat) (n : Int) :
    int.decode p (.num ⟨m, scale⟩) = .ok n ↔ m = n * 10 ^ scale := by
  cases scale with
  | zero => simp [int]
  | succ e =>
    rw [← decimalInt?_iff]
    cases h : decimalInt? m (e + 1) <;> simp [int, h, Validated.fail]

/-- Inclusive signed-integer bounds, with both proofs in a single subtype. -/
abbrev intRange (lo hi : Int) : Codec {n : Int // lo ≤ n ∧ n ≤ hi} :=
  combineRefinements (· ≤ hi) ((int.intAtLeast lo).intAtMost hi)

instance : Lawful int := ⟨fun _ _ => rfl⟩
instance : LawfulStrict int := ⟨fun _ _ => rfl⟩
instance : NonNull int := ⟨fun _ h => Json.noConfusion h⟩

/-- Exact base-ten JSON number, not floating point. No string coercions. -/
def decimal : Codec JsonNumber where
  decode p j := match j with
    | .num n => .ok n
    | _ => .fail p .decimalType "Input should be a valid decimal number" j
  encode := .num
  jsonSchema := Json.mkObj [("type", "number")]

instance : Lawful decimal := ⟨fun _ _ => rfl⟩
instance : LawfulStrict decimal := ⟨fun _ _ => rfl⟩
instance : NonNull decimal := ⟨fun _ h => Json.noConfusion h⟩

namespace Format

/-- Gregorian YYYY-MM-DD with leap years; four-digit years 0001 through 9999. -/
def date (s : String) : Bool :=
  if s.utf8ByteSize != 10 then false
  else match s.toList with
    | [y3, y2, y1, y0, '-', m1, m0, '-', d1, d0] =>
      if [y3, y2, y1, y0, m1, m0, d1, d0].all Char.isDigit then
        let year := (y3.toNat - '0'.toNat) * 1000 + (y2.toNat - '0'.toNat) * 100 +
          (y1.toNat - '0'.toNat) * 10 + (y0.toNat - '0'.toNat)
        let month := (m1.toNat - '0'.toNat) * 10 + (m0.toNat - '0'.toNat)
        let day := (d1.toNat - '0'.toNat) * 10 + (d0.toNat - '0'.toNat)
        let leap := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
        let last := match month with
          | 2 => if leap then 29 else 28
          | 4 | 6 | 9 | 11 => 30
          | _ => 31
        year > 0 && month ≥ 1 && month ≤ 12 && day ≥ 1 && day ≤ last
      else false
    | _ => false

/-- Local clock HH:MM:SS. No leap seconds, timezone, or fractional seconds. -/
def time (s : String) : Bool :=
  if s.utf8ByteSize != 8 then false
  else match s.toList with
    | [h1, h0, ':', m1, m0, ':', s1, s0] =>
      if [h1, h0, m1, m0, s1, s0].all Char.isDigit then
        let hour := (h1.toNat - '0'.toNat) * 10 + (h0.toNat - '0'.toNat)
        let minute := (m1.toNat - '0'.toNat) * 10 + (m0.toNat - '0'.toNat)
        let second := (s1.toNat - '0'.toNat) * 10 + (s0.toNat - '0'.toNat)
        hour < 24 && minute < 60 && second < 60
      else false
    | _ => false

/-- UTC timestamp YYYY-MM-DDTHH:MM:SSZ. -/
def dateTime (s : String) : Bool :=
  if s.utf8ByteSize != 20 then false
  else
    let cs := s.toList
    date (String.ofList (cs.take 10)) &&
      cs[10]? == some 'T' &&
      time (String.ofList ((cs.drop 11).take 8)) &&
      cs[19]? == some 'Z'

/-- ASCII hexadecimal digit check (`0..9`, `a..f`, `A..F`). -/
def isHexDigit (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- Hyphenated hexadecimal UUID; no restriction on version or variant bits. -/
def uuid (s : String) : Bool :=
  if s.utf8ByteSize != 36 then false
  else
    let cs := s.toList
    cs.length == 36 &&
      cs.zipIdx.all fun (c, i) =>
        if i == 8 || i == 13 || i == 18 || i == 23 then c == '-'
        else isHexDigit c

/-- A deliberately narrow ASCII mailbox: dot-separated nonempty local atoms and
DNS labels, including at least one dot in the domain. No DNS/network lookup. -/
def email (s : String) : Bool := Id.run do
  if s.utf8ByteSize < 5 || s.utf8ByteSize > 254 then return false
  let [localPart, domain] := s.splitOn "@" | return false
  let labels := domain.splitOn "."
  let okAtom := fun (a : String) => !a.isEmpty &&
    a.toList.all (fun c => c.isAlphanum || c == '_' || c == '+' || c == '-')
  let okLabel := fun (a : String) => !a.isEmpty && a.length ≤ 63 &&
    !a.startsWith "-" && !a.endsWith "-" && a.toList.all (fun c => c.isAlphanum || c == '-')
  return s.length ≤ 254 && localPart.length ≤ 64 && (localPart.splitOn ".").all okAtom &&
    labels.length ≥ 2 && labels.all okLabel

/-! ### Independent arithmetic and structural specifications -/

/-- Gregorian leap-year rule: divisible by 4, excluding centuries not divisible by 400. -/
abbrev IsLeapYear (year : Nat) : Prop :=
  year % 4 = 0 ∧ (year % 100 ≠ 0 ∨ year % 400 = 0)

/-- Arithmetic calendar specification for Gregorian dates in years 1 through 9999. -/
abbrev IsValidDate (year month day : Nat) : Prop :=
  1 ≤ year ∧ year ≤ 9999 ∧
  1 ≤ month ∧ month ≤ 12 ∧
  1 ≤ day ∧
  ((month ∈ [1, 3, 5, 7, 8, 10, 12] ∧ day ≤ 31) ∨
   (month ∈ [4, 6, 9, 11] ∧ day ≤ 30) ∨
   (month = 2 ∧ IsLeapYear year ∧ day ≤ 29) ∨
   (month = 2 ∧ ¬ IsLeapYear year ∧ day ≤ 28))

/-- Arithmetic clock specification for 24-hour `HH:MM:SS` times without leap seconds. -/
abbrev IsValidTime (hour minute second : Nat) : Prop :=
  hour < 24 ∧ minute < 60 ∧ second < 60

/-- Propositional ASCII hexadecimal character predicate. -/
abbrev IsHexChar (c : Char) : Prop :=
  ('0' ≤ c ∧ c ≤ '9') ∨ ('a' ≤ c ∧ c ≤ 'f') ∨ ('A' ≤ c ∧ c ≤ 'F')

/-- Format a two-digit zero-padded decimal field (for values below 100). -/
def pad2 (n : Nat) : String :=
  String.ofList [Char.ofNat ('0'.toNat + (n / 10) % 10), Char.ofNat ('0'.toNat + n % 10)]

/-- Format a four-digit zero-padded decimal field (for values below 10000). -/
def pad4 (n : Nat) : String :=
  pad2 (n / 100) ++ pad2 (n % 100)

/-- Format numeric calendar fields as `YYYY-MM-DD`. -/
def formatYMD (year month day : Nat) : String :=
  pad4 year ++ "-" ++ pad2 month ++ "-" ++ pad2 day

/-- Format numeric clock fields as `HH:MM:SS`. -/
def formatHMS (hour minute second : Nat) : String :=
  pad2 hour ++ ":" ++ pad2 minute ++ ":" ++ pad2 second

/-- Base-ten value of a list of decimal digit characters. -/
def parseDigits (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0

private theorem utf8ByteSize_eq_flatMap (s : String) :
    s.utf8ByteSize = (s.toList.flatMap String.utf8EncodeChar).length := by
  have hs : s = String.ofList s.toList := String.ofList_toList.symm
  conv => lhs; rw [hs]
  rw [← String.size_toByteArray, String.toByteArray_ofList]
  simp [List.utf8Encode]

private theorem utf8EncodeChar_ascii {c : Char} (h : c.toNat ≤ 127) :
    (String.utf8EncodeChar c).length = 1 := by
  simp [String.utf8EncodeChar, h]

private theorem utf8EncodeChar_pos (c : Char) :
    1 ≤ (String.utf8EncodeChar c).length := by
  dsimp only [String.utf8EncodeChar]
  split
  · simp
  · split
    · simp
    · split <;> simp

private theorem flatMap_utf8_ge (cs : List Char) :
    cs.length ≤ (cs.flatMap String.utf8EncodeChar).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := utf8EncodeChar_pos c
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem flatMap_utf8_ascii {cs : List Char} (h : ∀ c ∈ cs, c.toNat ≤ 127) :
    (cs.flatMap String.utf8EncodeChar).length = cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := utf8EncodeChar_ascii (h c (by simp))
    have hcs := ih (fun x hx => h x (by simp [hx]))
    simp only [List.flatMap_cons, List.length_append, hc, hcs, List.length_cons]
    omega

private theorem utf8ByteSize_of_ascii {s : String} (h : ∀ c ∈ s.toList, c.toNat ≤ 127) :
    s.utf8ByteSize = s.toList.length := by
  rw [utf8ByteSize_eq_flatMap, flatMap_utf8_ascii h]

private theorem length_le_utf8ByteSize (s : String) :
    s.toList.length ≤ s.utf8ByteSize := by
  rw [utf8ByteSize_eq_flatMap]
  exact flatMap_utf8_ge s.toList

private theorem isDigit_bounds {c : Char} (h : c.isDigit = true) :
    48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2⟩

private theorem isDigit_ascii {c : Char} (h : c.isDigit = true) : c.toNat ≤ 127 := by
  have hb := isDigit_bounds h
  omega

private theorem isDigit_ofNat_digit {d : Nat} (hd : d < 10) :
    (Char.ofNat ('0'.toNat + d)).isDigit = true := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d
  all_goals first | rfl | omega

private theorem sub_zero_ofNat_digit {d : Nat} (hd : d < 10) :
    (Char.ofNat ('0'.toNat + d)).toNat - '0'.toNat = d := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d
  all_goals first | rfl | omega

private theorem ofNat_sub_zero_digit {c : Char} (hc : c.isDigit = true) :
    Char.ofNat ('0'.toNat + (c.toNat - '0'.toNat)) = c := by
  have hb := isDigit_bounds hc
  have h0 : '0'.toNat = 48 := rfl
  have heq : '0'.toNat + (c.toNat - '0'.toNat) = c.toNat := by omega
  rw [heq, Char.ofNat_toNat]

private theorem list_ext_getElem? {α : Type} {l₁ l₂ : List α}
    (hlen : l₁.length = l₂.length) (h : ∀ i < l₁.length, l₁[i]? = l₂[i]?) : l₁ = l₂ := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hi := h i hi1
  rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hi
  injection hi

private theorem date_body_iff_valid {year month day : Nat} (hy : year ≤ 9999) :
    (let leap := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
     let last := match month with
       | 2 => if leap then 29 else 28
       | 4 | 6 | 9 | 11 => 30
       | _ => 31
     (year > 0 && month ≥ 1 && month ≤ 12 && day ≥ 1 && day ≤ last) = true) ↔
      IsValidDate year month day := by
  have hleap : ((year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)) = true) ↔
      IsLeapYear year := by
    simp [IsLeapYear, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
  dsimp only
  by_cases hm : 1 ≤ month ∧ month ≤ 12
  · have hm_cases :
        month = 1 ∨ month = 2 ∨ month = 3 ∨ month = 4 ∨ month = 5 ∨ month = 6 ∨
        month = 7 ∨ month = 8 ∨ month = 9 ∨ month = 10 ∨ month = 11 ∨ month = 12 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [IsValidDate, hy]; omega
    · by_cases hl : (year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)) = true
      · have hl' : IsLeapYear year := hleap.mp hl
        rw [hl]; simp [IsValidDate, hl', hy]; omega
      · have hl' : ¬ IsLeapYear year := fun h => hl (hleap.mpr h)
        have hlf : (year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)) = false :=
          Bool.eq_false_iff.mpr hl
        rw [hlf]; simp [IsValidDate, hl', hy]; omega
    all_goals (simp [IsValidDate, hy]; omega)
  · constructor
    · intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
    · intro h; exact absurd ⟨h.2.2.1, h.2.2.2.1⟩ hm

/-- Formatted `YYYY-MM-DD` fields satisfy `Format.date` iff `IsValidDate` holds. -/
theorem date_formatYMD {year month day : Nat}
    (hy : year < 10000) (hm : month < 100) (hd : day < 100) :
    date (formatYMD year month day) = decide (IsValidDate year month day) := by
  have hy3 : (year / 100 / 10) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hy2 : (year / 100) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hy1 : (year % 100 / 10) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hy0 : (year % 100) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hm1 : (month / 10) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hm0 : month % 10 < 10 := Nat.mod_lt _ (by decide)
  have hd1 : (day / 10) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hd0 : day % 10 < 10 := Nat.mod_lt _ (by decide)
  have hlist : (formatYMD year month day).toList =
      [ Char.ofNat ('0'.toNat + (year / 100 / 10) % 10)
      , Char.ofNat ('0'.toNat + (year / 100) % 10)
      , Char.ofNat ('0'.toNat + (year % 100 / 10) % 10)
      , Char.ofNat ('0'.toNat + (year % 100) % 10)
      , '-'
      , Char.ofNat ('0'.toNat + (month / 10) % 10)
      , Char.ofNat ('0'.toNat + month % 10)
      , '-'
      , Char.ofNat ('0'.toNat + (day / 10) % 10)
      , Char.ofNat ('0'.toNat + day % 10) ] := by
    simp [formatYMD, pad4, pad2, String.toList_append]
  have hascii : ∀ c ∈ (formatYMD year month day).toList, c.toNat ≤ 127 := by
    rw [hlist]
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isDigit_ascii (isDigit_ofNat_digit hy3)
    · exact isDigit_ascii (isDigit_ofNat_digit hy2)
    · exact isDigit_ascii (isDigit_ofNat_digit hy1)
    · exact isDigit_ascii (isDigit_ofNat_digit hy0)
    · decide
    · exact isDigit_ascii (isDigit_ofNat_digit hm1)
    · exact isDigit_ascii (isDigit_ofNat_digit hm0)
    · decide
    · exact isDigit_ascii (isDigit_ofNat_digit hd1)
    · exact isDigit_ascii (isDigit_ofNat_digit hd0)
  have hbytes : (formatYMD year month day).utf8ByteSize = 10 := by
    rw [utf8ByteSize_of_ascii hascii, hlist]; rfl
  have hy_val : ((year / 100 / 10) % 10) * 1000 + ((year / 100) % 10) * 100 +
      ((year % 100 / 10) % 10) * 10 + (year % 100) % 10 = year := by omega
  have hm_val : ((month / 10) % 10) * 10 + month % 10 = month := by omega
  have hd_val : ((day / 10) % 10) * 10 + day % 10 = day := by omega
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  unfold date
  rw [hbytes, hlist]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil,
    isDigit_ofNat_digit hy3, isDigit_ofNat_digit hy2, isDigit_ofNat_digit hy1,
    isDigit_ofNat_digit hy0, isDigit_ofNat_digit hm1, isDigit_ofNat_digit hm0,
    isDigit_ofNat_digit hd1, isDigit_ofNat_digit hd0, Bool.and_self,
    sub_zero_ofNat_digit hy3, sub_zero_ofNat_digit hy2, sub_zero_ofNat_digit hy1,
    sub_zero_ofNat_digit hy0, sub_zero_ofNat_digit hm1, sub_zero_ofNat_digit hm0,
    sub_zero_ofNat_digit hd1, sub_zero_ofNat_digit hd0, hy_val, hm_val, hd_val]
  exact date_body_iff_valid (by omega)

/-- Executable characterization of `Format.date` on arbitrary strings. -/
theorem date_eq_iff (s : String) :
    date s = true ↔
      let y := parseDigits (s.toList.take 4)
      let m := parseDigits ((s.toList.drop 5).take 2)
      let d := parseDigits (s.toList.drop 8)
      s = formatYMD y m d ∧ IsValidDate y m d := by
  dsimp only
  constructor
  · intro h
    unfold date at h
    split at h
    · contradiction
    · split at h
      next y3 y2 y1 y0 m1 m0 d1 d0 hcs =>
        by_cases hdig : [y3, y2, y1, y0, m1, m0, d1, d0].all Char.isDigit = true
        · simp only [hdig, ↓reduceIte] at h
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hdig
          rcases hdig with ⟨hy3, hy2, hy1, hy0, hm1, hm0, hd1, hd0⟩
          have b_y3 := isDigit_bounds hy3; have b_y2 := isDigit_bounds hy2
          have b_y1 := isDigit_bounds hy1; have b_y0 := isDigit_bounds hy0
          have b_m1 := isDigit_bounds hm1; have b_m0 := isDigit_bounds hm0
          have b_d1 := isDigit_bounds hd1; have b_d0 := isDigit_bounds hd0
          have h0 : '0'.toNat = 48 := rfl
          let year := (y3.toNat - '0'.toNat) * 1000 + (y2.toNat - '0'.toNat) * 100 +
            (y1.toNat - '0'.toNat) * 10 + (y0.toNat - '0'.toNat)
          let month := (m1.toNat - '0'.toNat) * 10 + (m0.toNat - '0'.toNat)
          let day := (d1.toNat - '0'.toNat) * 10 + (d0.toNat - '0'.toNat)
          have hvalid : IsValidDate year month day :=
            (date_body_iff_valid (by omega)).mp h
          have hpy : parseDigits (s.toList.take 4) = year := by
            rw [hcs]; simp [parseDigits, year]; omega
          have hpm : parseDigits ((s.toList.drop 5).take 2) = month := by
            rw [hcs]; simp [parseDigits, month]
          have hpd : parseDigits (s.toList.drop 8) = day := by
            rw [hcs]; simp [parseDigits, day]
          rw [hpy, hpm, hpd]
          refine ⟨?_, hvalid⟩
          have hd_y3 : (year / 100 / 10) % 10 = y3.toNat - '0'.toNat := by omega
          have hd_y2 : (year / 100) % 10 = y2.toNat - '0'.toNat := by omega
          have hd_y1 : (year % 100 / 10) % 10 = y1.toNat - '0'.toNat := by omega
          have hd_y0 : (year % 100) % 10 = y0.toNat - '0'.toNat := by omega
          have hd_m1 : (month / 10) % 10 = m1.toNat - '0'.toNat := by omega
          have hd_m0 : month % 10 = m0.toNat - '0'.toNat := by omega
          have hd_d1 : (day / 10) % 10 = d1.toNat - '0'.toNat := by omega
          have hd_d0 : day % 10 = d0.toNat - '0'.toNat := by omega
          have hfmt : (formatYMD year month day).toList = s.toList := by
            rw [hcs]
            simp only [formatYMD, pad4, pad2, String.toList_append, String.toList_ofList,
              hd_y3, hd_y2, hd_y1, hd_y0, hd_m1, hd_m0, hd_d1, hd_d0,
              ofNat_sub_zero_digit hy3, ofNat_sub_zero_digit hy2,
              ofNat_sub_zero_digit hy1, ofNat_sub_zero_digit hy0,
              ofNat_sub_zero_digit hm1, ofNat_sub_zero_digit hm0,
              ofNat_sub_zero_digit hd1, ofNat_sub_zero_digit hd0]
            rfl
          calc s = String.ofList s.toList := String.ofList_toList.symm
            _ = String.ofList (formatYMD year month day).toList := by rw [hfmt]
            _ = formatYMD year month day := String.ofList_toList
        · simp [hdig] at h
      · contradiction
  · rintro ⟨hs, hvalid⟩
    have hy : parseDigits (s.toList.take 4) < 10000 := by have := hvalid.2.1; omega
    have hm : parseDigits ((s.toList.drop 5).take 2) < 100 := by have := hvalid.2.2.2.1; omega
    have hd : parseDigits (s.toList.drop 8) < 100 := by
      rcases hvalid.2.2.2.2.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
    conv => lhs; rw [hs]
    rw [date_formatYMD hy hm hd, decide_eq_true_eq]
    exact hvalid

/-- `Format.date` accepts precisely canonical `YYYY-MM-DD` strings for valid Gregorian dates. -/
theorem date_iff (s : String) :
    date s = true ↔
      ∃ year month day, s = formatYMD year month day ∧ IsValidDate year month day := by
  constructor
  · intro h
    have ⟨hs, hv⟩ := (date_eq_iff s).mp h
    exact ⟨_, _, _, hs, hv⟩
  · rintro ⟨year, month, day, rfl, hv⟩
    have hy : year < 10000 := by have := hv.2.1; omega
    have hm : month < 100 := by have := hv.2.2.2.1; omega
    have hd : day < 100 := by
      rcases hv.2.2.2.2.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
    rw [date_formatYMD hy hm hd, decide_eq_true_eq]
    exact hv

/-- Formatted `HH:MM:SS` fields satisfy `Format.time` iff `IsValidTime` holds. -/
theorem time_formatHMS {hour minute second : Nat}
    (hh : hour < 100) (hm : minute < 100) (hs : second < 100) :
    time (formatHMS hour minute second) = decide (IsValidTime hour minute second) := by
  have hh1 : (hour / 10) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hh0 : hour % 10 < 10 := Nat.mod_lt _ (by decide)
  have hm1 : (minute / 10) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hm0 : minute % 10 < 10 := Nat.mod_lt _ (by decide)
  have hs1 : (second / 10) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hs0 : second % 10 < 10 := Nat.mod_lt _ (by decide)
  have hlist : (formatHMS hour minute second).toList =
      [ Char.ofNat ('0'.toNat + (hour / 10) % 10)
      , Char.ofNat ('0'.toNat + hour % 10)
      , ':'
      , Char.ofNat ('0'.toNat + (minute / 10) % 10)
      , Char.ofNat ('0'.toNat + minute % 10)
      , ':'
      , Char.ofNat ('0'.toNat + (second / 10) % 10)
      , Char.ofNat ('0'.toNat + second % 10) ] := by
    simp [formatHMS, pad2, String.toList_append]
  have hascii : ∀ c ∈ (formatHMS hour minute second).toList, c.toNat ≤ 127 := by
    rw [hlist]
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isDigit_ascii (isDigit_ofNat_digit hh1)
    · exact isDigit_ascii (isDigit_ofNat_digit hh0)
    · decide
    · exact isDigit_ascii (isDigit_ofNat_digit hm1)
    · exact isDigit_ascii (isDigit_ofNat_digit hm0)
    · decide
    · exact isDigit_ascii (isDigit_ofNat_digit hs1)
    · exact isDigit_ascii (isDigit_ofNat_digit hs0)
  have hbytes : (formatHMS hour minute second).utf8ByteSize = 8 := by
    rw [utf8ByteSize_of_ascii hascii, hlist]; rfl
  have hh_val : ((hour / 10) % 10) * 10 + hour % 10 = hour := by omega
  have hm_val : ((minute / 10) % 10) * 10 + minute % 10 = minute := by omega
  have hs_val : ((second / 10) % 10) * 10 + second % 10 = second := by omega
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  unfold time
  rw [hbytes, hlist]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil,
    isDigit_ofNat_digit hh1, isDigit_ofNat_digit hh0,
    isDigit_ofNat_digit hm1, isDigit_ofNat_digit hm0,
    isDigit_ofNat_digit hs1, isDigit_ofNat_digit hs0, Bool.and_self,
    sub_zero_ofNat_digit hh1, sub_zero_ofNat_digit hh0,
    sub_zero_ofNat_digit hm1, sub_zero_ofNat_digit hm0,
    sub_zero_ofNat_digit hs1, sub_zero_ofNat_digit hs0,
    hh_val, hm_val, hs_val, IsValidTime, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Executable characterization of `Format.time` on arbitrary strings. -/
theorem time_eq_iff (s : String) :
    time s = true ↔
      let h := parseDigits (s.toList.take 2)
      let m := parseDigits ((s.toList.drop 3).take 2)
      let sec := parseDigits (s.toList.drop 6)
      s = formatHMS h m sec ∧ IsValidTime h m sec := by
  dsimp only
  constructor
  · intro h
    unfold time at h
    split at h
    · contradiction
    · split at h
      next h1 h0 m1 m0 s1 s0 hcs =>
        by_cases hdig : [h1, h0, m1, m0, s1, s0].all Char.isDigit = true
        · simp only [hdig, ↓reduceIte] at h
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hdig
          rcases hdig with ⟨hh1, hh0, hm1, hm0, hs1, hs0⟩
          have b_h1 := isDigit_bounds hh1; have b_h0 := isDigit_bounds hh0
          have b_m1 := isDigit_bounds hm1; have b_m0 := isDigit_bounds hm0
          have b_s1 := isDigit_bounds hs1; have b_s0 := isDigit_bounds hs0
          have hzero : '0'.toNat = 48 := rfl
          let hour := (h1.toNat - '0'.toNat) * 10 + (h0.toNat - '0'.toNat)
          let minute := (m1.toNat - '0'.toNat) * 10 + (m0.toNat - '0'.toNat)
          let second := (s1.toNat - '0'.toNat) * 10 + (s0.toNat - '0'.toNat)
          have hvalid : IsValidTime hour minute second := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact ⟨h.1.1, h.1.2, h.2⟩
          have hph : parseDigits (s.toList.take 2) = hour := by
            rw [hcs]; simp [parseDigits, hour]
          have hpm : parseDigits ((s.toList.drop 3).take 2) = minute := by
            rw [hcs]; simp [parseDigits, minute]
          have hps : parseDigits (s.toList.drop 6) = second := by
            rw [hcs]; simp [parseDigits, second]
          rw [hph, hpm, hps]
          refine ⟨?_, hvalid⟩
          have hd_h1 : (hour / 10) % 10 = h1.toNat - '0'.toNat := by omega
          have hd_h0 : hour % 10 = h0.toNat - '0'.toNat := by omega
          have hd_m1 : (minute / 10) % 10 = m1.toNat - '0'.toNat := by omega
          have hd_m0 : minute % 10 = m0.toNat - '0'.toNat := by omega
          have hd_s1 : (second / 10) % 10 = s1.toNat - '0'.toNat := by omega
          have hd_s0 : second % 10 = s0.toNat - '0'.toNat := by omega
          have hfmt : (formatHMS hour minute second).toList = s.toList := by
            rw [hcs]
            simp only [formatHMS, pad2, String.toList_append, String.toList_ofList,
              hd_h1, hd_h0, hd_m1, hd_m0, hd_s1, hd_s0,
              ofNat_sub_zero_digit hh1, ofNat_sub_zero_digit hh0,
              ofNat_sub_zero_digit hm1, ofNat_sub_zero_digit hm0,
              ofNat_sub_zero_digit hs1, ofNat_sub_zero_digit hs0]
            rfl
          calc s = String.ofList s.toList := String.ofList_toList.symm
            _ = String.ofList (formatHMS hour minute second).toList := by rw [hfmt]
            _ = formatHMS hour minute second := String.ofList_toList
        · simp [hdig] at h
      · contradiction
  · rintro ⟨hs, hvalid⟩
    have hh : parseDigits (s.toList.take 2) < 100 := by have := hvalid.1; omega
    have hm : parseDigits ((s.toList.drop 3).take 2) < 100 := by have := hvalid.2.1; omega
    have hsec : parseDigits (s.toList.drop 6) < 100 := by have := hvalid.2.2; omega
    conv => lhs; rw [hs]
    rw [time_formatHMS hh hm hsec, decide_eq_true_eq]
    exact hvalid

/-- `Format.time` accepts precisely canonical `HH:MM:SS` strings for valid 24-hour clock times. -/
theorem time_iff (s : String) :
    time s = true ↔
      ∃ hour minute second, s = formatHMS hour minute second ∧ IsValidTime hour minute second := by
  constructor
  · intro h
    have ⟨hs, hv⟩ := (time_eq_iff s).mp h
    exact ⟨_, _, _, hs, hv⟩
  · rintro ⟨hour, minute, second, rfl, hv⟩
    rw [time_formatHMS (by omega) (by omega) (by omega), decide_eq_true_eq]
    exact hv

private theorem date_length_and_ascii {s : String} (h : date s = true) :
    s.toList.length = 10 ∧ (∀ c ∈ s.toList, c.toNat ≤ 127) ∧ 'T' ∉ s.toList := by
  unfold date at h
  split at h
  · contradiction
  · split at h
    next y3 y2 y1 y0 m1 m0 d1 d0 hcs =>
      by_cases hdig : [y3, y2, y1, y0, m1, m0, d1, d0].all Char.isDigit = true
      · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hdig
        rcases hdig with ⟨hy3, hy2, hy1, hy0, hm1, hm0, hd1, hd0⟩
        rw [hcs]
        refine ⟨rfl, ?_, ?_⟩
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact isDigit_ascii hy3
          · exact isDigit_ascii hy2
          · exact isDigit_ascii hy1
          · exact isDigit_ascii hy0
          · decide
          · exact isDigit_ascii hm1
          · exact isDigit_ascii hm0
          · decide
          · exact isDigit_ascii hd1
          · exact isDigit_ascii hd0
        · intro hT
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
          rcases hT with rfl | rfl | rfl | rfl | hT | rfl | rfl | hT | rfl | rfl
          all_goals (try exact absurd (by decide) (Bool.ne_false_of_eq_true ‹_›))
          all_goals contradiction
      · simp [hdig] at h
    · contradiction

private theorem time_length_and_ascii {s : String} (h : time s = true) :
    s.toList.length = 8 ∧ (∀ c ∈ s.toList, c.toNat ≤ 127) ∧ 'T' ∉ s.toList := by
  unfold time at h
  split at h
  · contradiction
  · split at h
    next h1 h0 m1 m0 s1 s0 hcs =>
      by_cases hdig : [h1, h0, m1, m0, s1, s0].all Char.isDigit = true
      · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hdig
        rcases hdig with ⟨hh1, hh0, hm1, hm0, hs1, hs0⟩
        rw [hcs]
        refine ⟨rfl, ?_, ?_⟩
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact isDigit_ascii hh1
          · exact isDigit_ascii hh0
          · decide
          · exact isDigit_ascii hm1
          · exact isDigit_ascii hm0
          · decide
          · exact isDigit_ascii hs1
          · exact isDigit_ascii hs0
        · intro hT
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
          rcases hT with rfl | rfl | hT | rfl | rfl | hT | rfl | rfl
          all_goals (try exact absurd (by decide) (Bool.ne_false_of_eq_true ‹_›))
          all_goals contradiction
      · simp [hdig] at h
    · contradiction

private theorem dateTime_parts_getElem? {d t : List Char}
    (hdl : d.length = 10) (htl : t.length = 8) (i : Nat) (hi : i < 20) :
    (d ++ ['T'] ++ t ++ ['Z'])[i]? =
      if i < 10 then d[i]?
      else if i = 10 then some 'T'
      else if i < 19 then t[i - 11]?
      else some 'Z' := by
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  by_cases h1 : i < 10
  · rw [List.getElem?_append_left (by omega)]
    simp [h1]
  · rw [List.getElem?_append_right (by omega), hdl]
    by_cases h2 : i = 10
    · subst h2; simp
    · have hk1 : i - 10 = (i - 11) + 1 := by omega
      simp only [hk1, List.getElem?_cons_succ]
      by_cases h3 : i < 19
      · rw [List.getElem?_append_left (by omega)]
        simp [h1, h2, h3]
      · have h19 : i = 19 := by omega
        subst h19
        rw [List.getElem?_append_right (by omega), htl]
        simp

/-- Executable decomposition of `Format.dateTime` into `Format.date`, `'T'`, `Format.time`, `'Z'`. -/
theorem dateTime_eq_iff (s : String) :
    dateTime s = true ↔
      let d := String.ofList (s.toList.take 10)
      let t := String.ofList ((s.toList.drop 11).take 8)
      s = d ++ "T" ++ t ++ "Z" ∧ date d = true ∧ time t = true := by
  dsimp only
  constructor
  · intro h
    unfold dateTime at h
    split at h
    · contradiction
    next hbytes =>
      simp only [bne_iff_ne, Decidable.not_not] at hbytes
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨hd, hT⟩, ht⟩, hZ⟩
      have hlen_le : s.toList.length ≤ 20 := by
        have := length_le_utf8ByteSize s
        omega
      have hlen_ge : 20 ≤ s.toList.length :=
        Nat.le_of_not_lt fun hlt => by
          rw [List.getElem?_eq_none (by omega)] at hZ
          contradiction
      have hlen : s.toList.length = 20 := by omega
      have hdl : (s.toList.take 10).length = 10 := by simp [hlen]
      have htl : ((s.toList.drop 11).take 8).length = 8 := by simp [hlen]
      have hsplit : s.toList = s.toList.take 10 ++ ['T'] ++ (s.toList.drop 11).take 8 ++ ['Z'] := by
        apply list_ext_getElem? (by simp [hlen, hdl, htl])
        intro i hi
        have hi20 : i < 20 := by simpa [hlen] using hi
        rw [dateTime_parts_getElem? hdl htl i hi20]
        by_cases h1 : i < 10
        · simp [h1, List.getElem?_take_of_lt h1]
        · by_cases h2 : i = 10
          · subst h2; simpa using hT
          · by_cases h3 : i < 19
            · have hlt8 : i - 11 < 8 := by omega
              simp [h1, h2, h3, List.getElem?_take_of_lt hlt8, List.getElem?_drop,
                show 11 + (i - 11) = i by omega]
            · have h19 : i = 19 := by omega
              subst h19; simpa using hZ
      refine ⟨?_, hd, ht⟩
      have hfmt : (String.ofList (s.toList.take 10) ++ "T" ++
          String.ofList ((s.toList.drop 11).take 8) ++ "Z").toList = s.toList := by
        simpa [String.toList_append, String.toList_ofList] using hsplit.symm
      exact String.ofList_toList.symm.trans ((congrArg String.ofList hfmt.symm).trans String.ofList_toList)
  · rintro ⟨hs, hd, ht⟩
    generalize hd_def : String.ofList (s.toList.take 10) = d at hs hd
    generalize ht_def : String.ofList ((s.toList.drop 11).take 8) = t at hs ht
    obtain ⟨hdl, hda, _⟩ := date_length_and_ascii hd
    obtain ⟨htl, hta, _⟩ := time_length_and_ascii ht
    have hlist : (d ++ "T" ++ t ++ "Z").toList = d.toList ++ ['T'] ++ t.toList ++ ['Z'] := by
      simp [String.toList_append]
    have hascii : ∀ c ∈ (d ++ "T" ++ t ++ "Z").toList, c.toNat ≤ 127 := by
      rw [hlist]
      intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with ((hc | rfl) | hc) | rfl
      · exact hda c hc
      · decide
      · exact hta c hc
      · decide
    have hbytes : (d ++ "T" ++ t ++ "Z").utf8ByteSize = 20 := by
      rw [utf8ByteSize_of_ascii hascii, hlist]
      simp [hdl, htl]
    rw [hs]
    unfold dateTime
    rw [hbytes]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
    rw [hlist]
    have htake10 : (d.toList ++ ['T'] ++ t.toList ++ ['Z']).take 10 = d.toList := by
      simp only [List.append_assoc]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have h10 : (d.toList ++ ['T'] ++ t.toList ++ ['Z'])[10]? = some 'T' := by
      simpa using dateTime_parts_getElem? hdl htl 10 (by decide)
    have hdrop11 : ((d.toList ++ ['T'] ++ t.toList ++ ['Z']).drop 11).take 8 = t.toList := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hd1 : (d.toList ++ ('T' :: (t.toList ++ ['Z']))).drop 11 = t.toList ++ ['Z'] := by
        rw [List.drop_append]
        simp [hdl, List.drop_of_length_le (by omega : d.toList.length ≤ 11)]
      rw [hd1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have h19 : (d.toList ++ ['T'] ++ t.toList ++ ['Z'])[19]? = some 'Z' := by
      simpa using dateTime_parts_getElem? hdl htl 19 (by decide)
    rw [htake10, String.ofList_toList, hdrop11, String.ofList_toList]
    exact ⟨⟨⟨hd, h10⟩, ht⟩, h19⟩

/-- Combining a date and time with `T` and `Z` validates iff both components validate. -/
theorem dateTime_mk (d t : String) :
    dateTime (d ++ "T" ++ t ++ "Z") = (date d && time t) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true]
  constructor
  · intro h
    have hm := (dateTime_eq_iff (d ++ "T" ++ t ++ "Z")).mp h
    dsimp only at hm
    generalize hd_def : String.ofList ((d ++ "T" ++ t ++ "Z").toList.take 10) = d' at hm
    generalize ht_def : String.ofList (((d ++ "T" ++ t ++ "Z").toList.drop 11).take 8) = t' at hm
    rcases hm with ⟨heq, hd, ht⟩
    obtain ⟨hdl', _, hdT⟩ := date_length_and_ascii hd
    obtain ⟨htl', _, htT⟩ := time_length_and_ascii ht
    have hlists : d.toList ++ ('T' :: (t.toList ++ ['Z'])) =
        d'.toList ++ ('T' :: (t'.toList ++ ['Z'])) := by
      have h0 := congrArg String.toList heq
      simpa [String.toList_append, List.append_assoc] using h0
    have hdlen : d.toList.length = 10 := by
      by_cases hlt : d.toList.length < 10
      · have hget := congrArg (fun l => l[d.toList.length]?) hlists
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
        rw [List.getElem?_append_left (by omega)] at hget
        simp only [List.getElem?_cons_zero] at hget
        exact absurd (List.mem_of_getElem? hget.symm) hdT
      · by_cases hgt : 10 < d.toList.length
        · have htot := congrArg List.length hlists
          simp only [List.length_append, List.length_cons, List.length_nil] at htot
          have hget := congrArg (fun l => l[d.toList.length]?) hlists
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
          rw [List.getElem?_append_right (by omega), hdl'] at hget
          simp only [List.getElem?_cons_zero] at hget
          have hk : d.toList.length - 10 = (d.toList.length - 11) + 1 := by omega
          simp only [hk, List.getElem?_cons_succ] at hget
          rw [List.getElem?_append_left (by omega)] at hget
          exact absurd (List.mem_of_getElem? hget.symm) htT
        · omega
    have hdeq : d.toList = d'.toList := by
      have h0 := congrArg (List.take 10) hlists
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h0
      exact h0
    have hteq : t.toList = t'.toList := by
      have htot := congrArg List.length hlists
      simp only [List.length_append, List.length_cons, List.length_nil] at htot
      have htlen : t.toList.length = 8 := by omega
      have h0 := congrArg (fun l => (l.drop 11).take 8) hlists
      simp only [List.drop_append, hdlen, hdl',
        List.drop_of_length_le (by omega : d.toList.length ≤ 11),
        List.drop_of_length_le (by omega : d'.toList.length ≤ 11), List.nil_append,
        Nat.reduceSub, List.drop_succ_cons, List.drop_zero] at h0
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h0
      exact h0
    have hd_str : d = d' := by
      calc d = String.ofList d.toList := String.ofList_toList.symm
        _ = String.ofList d'.toList := by rw [hdeq]
        _ = d' := String.ofList_toList
    have ht_str : t = t' := by
      calc t = String.ofList t.toList := String.ofList_toList.symm
        _ = String.ofList t'.toList := by rw [hteq]
        _ = t' := String.ofList_toList
    rw [hd_str, ht_str]
    exact ⟨hd, ht⟩
  · rintro ⟨hd, ht⟩
    obtain ⟨hdl, _, _⟩ := date_length_and_ascii hd
    obtain ⟨htl, _, _⟩ := time_length_and_ascii ht
    rw [dateTime_eq_iff]
    dsimp only
    have hlist : (d ++ "T" ++ t ++ "Z").toList = d.toList ++ ('T' :: (t.toList ++ ['Z'])) := by
      simp [String.toList_append, List.append_assoc]
    have hd' : String.ofList ((d ++ "T" ++ t ++ "Z").toList.take 10) = d := by
      rw [hlist, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        String.ofList_toList]
    have ht' : String.ofList (((d ++ "T" ++ t ++ "Z").toList.drop 11).take 8) = t := by
      rw [hlist]
      simp only [List.drop_append, hdl,
        List.drop_of_length_le (by omega : d.toList.length ≤ 11), List.nil_append,
        Nat.reduceSub, List.drop_succ_cons, List.drop_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        String.ofList_toList]
    rw [hd', ht']
    exact ⟨rfl, hd, ht⟩

/-- `Format.dateTime` accepts precisely `YYYY-MM-DDTHH:MM:SSZ` strings with valid date and time. -/
theorem dateTime_iff (s : String) :
    dateTime s = true ↔
      ∃ d t, s = d ++ "T" ++ t ++ "Z" ∧ date d = true ∧ time t = true := by
  constructor
  · intro h
    obtain ⟨hs, hd, ht⟩ := (dateTime_eq_iff s).mp h
    exact ⟨_, _, hs, hd, ht⟩
  · rintro ⟨d, t, rfl, hd, ht⟩
    rw [dateTime_mk, hd, ht]
    rfl

private theorem isHexDigit_iff (c : Char) : isHexDigit c = true ↔ IsHexChar c := by
  simp only [isHexDigit, IsHexChar, Char.isDigit, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, or_assoc]
  rfl

private theorem isHexChar_ascii {c : Char} (h : IsHexChar c) : c.toNat ≤ 127 := by
  rcases h with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩
  · exact Nat.le_trans (show c.toNat ≤ '9'.toNat from hi) (by decide)
  · exact Nat.le_trans (show c.toNat ≤ 'f'.toNat from hi) (by decide)
  · exact Nat.le_trans (show c.toNat ≤ 'F'.toNat from hi) (by decide)

private theorem uuid_groups_getElem? {g1 g2 g3 g4 g5 : List Char}
    (h1 : g1.length = 8) (h2 : g2.length = 4) (h3 : g3.length = 4)
    (h4 : g4.length = 4) (h5 : g5.length = 12) (i : Nat) (hi : i < 36) :
    (g1 ++ ['-'] ++ g2 ++ ['-'] ++ g3 ++ ['-'] ++ g4 ++ ['-'] ++ g5)[i]? =
      if i < 8 then g1[i]?
      else if i = 8 then some '-'
      else if i < 13 then g2[i - 9]?
      else if i = 13 then some '-'
      else if i < 18 then g3[i - 14]?
      else if i = 18 then some '-'
      else if i < 23 then g4[i - 19]?
      else if i = 23 then some '-'
      else g5[i - 24]? := by
  have _ := h5
  have _ := hi
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  by_cases c1 : i < 8
  · rw [List.getElem?_append_left (by omega)]; simp [c1]
  · rw [List.getElem?_append_right (by omega), h1]
    by_cases c2 : i = 8
    · subst c2; simp
    · simp only [show i - 8 = (i - 9) + 1 by omega, List.getElem?_cons_succ]
      by_cases c3 : i < 13
      · rw [List.getElem?_append_left (by omega)]; simp [c1, c2, c3]
      · rw [List.getElem?_append_right (by omega), h2]
        by_cases c4 : i = 13
        · subst c4; simp
        · simp only [show i - 9 - 4 = (i - 14) + 1 by omega, List.getElem?_cons_succ]
          by_cases c5 : i < 18
          · rw [List.getElem?_append_left (by omega)]; simp [c1, c2, c3, c4, c5]
          · rw [List.getElem?_append_right (by omega), h3]
            by_cases c6 : i = 18
            · subst c6; simp
            · simp only [show i - 14 - 4 = (i - 19) + 1 by omega, List.getElem?_cons_succ]
              by_cases c7 : i < 23
              · rw [List.getElem?_append_left (by omega)]; simp [c1, c2, c3, c4, c5, c6, c7]
              · rw [List.getElem?_append_right (by omega), h4]
                by_cases c8 : i = 23
                · subst c8; simp
                · simp only [show i - 19 - 4 = (i - 24) + 1 by omega, List.getElem?_cons_succ]
                  simp [c1, c2, c3, c4, c5, c6, c7, c8]

/-- Index-level characterization of `Format.uuid`: 36 characters with hyphens at
indices `8, 13, 18, 23` and hexadecimal characters everywhere else. -/
theorem uuid_iff_indices (s : String) :
    uuid s = true ↔
      s.toList.length = 36 ∧
      ∀ i : Fin 36,
        if i.val ∈ [8, 13, 18, 23] then s.toList[i.val]? = some '-'
        else ∃ c, s.toList[i.val]? = some c ∧ IsHexChar c := by
  constructor
  · intro h
    unfold uuid at h
    split at h
    · contradiction
    next _ =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      rcases h with ⟨hlen, hall⟩
      refine ⟨hlen, fun i => ?_⟩
      have hi_lt : i.val < s.toList.length := by omega
      let c := s.toList[i.val]
      have hget : s.toList[i.val]? = some c := List.getElem?_eq_getElem hi_lt
      have hmem : (c, i.val) ∈ s.toList.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        simpa using hget
      have hci := hall (c, i.val) hmem
      dsimp only at hci
      by_cases hpos : i.val ∈ [8, 13, 18, 23]
      · have hposb : (i.val == 8 || i.val == 13 || i.val == 18 || i.val == 23) = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpos
          rcases hpos with h1 | h1 | h1 | h1 <;> simp [h1]
        simp only [hpos, ↓reduceIte, hget]
        rw [hposb] at hci
        simp only [↓reduceIte, beq_iff_eq] at hci
        rw [hci]
      · have hposb : (i.val == 8 || i.val == 13 || i.val == 18 || i.val == 23) = false := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpos
          simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne,
            show i.val ≠ 8 by omega, show i.val ≠ 13 by omega,
            show i.val ≠ 18 by omega, show i.val ≠ 23 by omega]
        simp only [hpos, ↓reduceIte]
        rw [hposb] at hci
        simp only [Bool.false_eq_true, ↓reduceIte] at hci
        exact ⟨c, hget, (isHexDigit_iff c).mp hci⟩
  · rintro ⟨hlen, hidx⟩
    have hall_pairs : ∀ p ∈ s.toList.zipIdx,
        (if p.2 == 8 || p.2 == 13 || p.2 == 18 || p.2 == 23 then p.1 == '-'
         else isHexDigit p.1) = true := by
      rintro ⟨c, i⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      dsimp only [Nat.zero_add] at hmem
      have hi_lt : i < 36 :=
        Nat.lt_of_not_le fun hge => by
          rw [List.getElem?_eq_none (by omega)] at hmem
          contradiction
      have hi := hidx ⟨i, hi_lt⟩
      dsimp only
      by_cases hpos : i ∈ [8, 13, 18, 23]
      · have hposb : (i == 8 || i == 13 || i == 18 || i == 23) = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpos
          rcases hpos with h1 | h1 | h1 | h1 <;> simp [h1]
        simp only [hpos, ↓reduceIte] at hi
        rw [hmem] at hi
        injection hi with hce
        simp [hposb, hce]
      · have hposb : (i == 8 || i == 13 || i == 18 || i == 23) = false := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpos
          simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne,
            show i ≠ 8 by omega, show i ≠ 13 by omega,
            show i ≠ 18 by omega, show i ≠ 23 by omega]
        simp only [hpos, ↓reduceIte] at hi
        rcases hi with ⟨c', hc', hhex⟩
        rw [hmem] at hc'
        injection hc' with hce
        subst hce
        simp [hposb, (isHexDigit_iff c).mpr hhex]
    have hascii : ∀ c ∈ s.toList, c.toNat ≤ 127 := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hci := hall_pairs (s.toList[i], i) (by
        rw [List.mem_zipIdx_iff_getElem?]
        simp [List.getElem?_eq_getElem hi])
      dsimp only at hci
      split at hci
      · simp only [beq_iff_eq] at hci; rw [hci]; decide
      · exact isHexChar_ascii ((isHexDigit_iff _).mp hci)
    have hbytes : s.utf8ByteSize = 36 := by
      rw [utf8ByteSize_of_ascii hascii, hlen]
    unfold uuid
    rw [hbytes]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      beq_iff_eq, List.all_eq_true]
    exact ⟨hlen, fun p hp => hall_pairs p hp⟩

/-- Executable 5-group (`8-4-4-4-12`) characterization of `Format.uuid` on arbitrary strings. -/
theorem uuid_eq_iff (s : String) :
    uuid s = true ↔
      let g1 := String.ofList (s.toList.take 8)
      let g2 := String.ofList ((s.toList.drop 9).take 4)
      let g3 := String.ofList ((s.toList.drop 14).take 4)
      let g4 := String.ofList ((s.toList.drop 19).take 4)
      let g5 := String.ofList (s.toList.drop 24)
      s = g1 ++ "-" ++ g2 ++ "-" ++ g3 ++ "-" ++ g4 ++ "-" ++ g5 ∧
      g1.toList.length = 8 ∧ g2.toList.length = 4 ∧ g3.toList.length = 4 ∧
      g4.toList.length = 4 ∧ g5.toList.length = 12 ∧
      ∀ g ∈ [g1, g2, g3, g4, g5], ∀ c ∈ g.toList, IsHexChar c := by
  dsimp only
  rw [uuid_iff_indices]
  constructor
  · rintro ⟨hlen, hidx⟩
    have h8 : s.toList[8]? = some '-' := by simpa using hidx ⟨8, by decide⟩
    have h13 : s.toList[13]? = some '-' := by simpa using hidx ⟨13, by decide⟩
    have h18 : s.toList[18]? = some '-' := by simpa using hidx ⟨18, by decide⟩
    have h23 : s.toList[23]? = some '-' := by simpa using hidx ⟨23, by decide⟩
    have hhex_at : ∀ (i : Nat) (hi : i < 36),
        i ≠ 8 → i ≠ 13 → i ≠ 18 → i ≠ 23 → IsHexChar (s.toList[i]'(by omega)) := by
      intro i hi n8 n13 n18 n23
      have h := hidx ⟨i, hi⟩
      have hni : i ∉ [8, 13, 18, 23] := by simp [n8, n13, n18, n23]
      simp only [hni, ↓reduceIte] at h
      rcases h with ⟨c, hc, hhex⟩
      rw [List.getElem?_eq_getElem (by omega)] at hc
      injection hc with hce
      simpa [hce] using hhex
    have hl1 : (s.toList.take 8).length = 8 := by simp [hlen]
    have hl2 : ((s.toList.drop 9).take 4).length = 4 := by simp [hlen]
    have hl3 : ((s.toList.drop 14).take 4).length = 4 := by simp [hlen]
    have hl4 : ((s.toList.drop 19).take 4).length = 4 := by simp [hlen]
    have hl5 : (s.toList.drop 24).length = 12 := by simp [hlen]
    have hdecomp : s.toList = s.toList.take 8 ++ ['-'] ++ (s.toList.drop 9).take 4 ++ ['-'] ++
        (s.toList.drop 14).take 4 ++ ['-'] ++ (s.toList.drop 19).take 4 ++ ['-'] ++
        s.toList.drop 24 := by
      apply list_ext_getElem? (by simp [hlen, hl1, hl2, hl3, hl4, hl5])
      intro i hi
      have hi36 : i < 36 := by simpa [hlen] using hi
      rw [uuid_groups_getElem? hl1 hl2 hl3 hl4 hl5 i hi36]
      by_cases c1 : i < 8
      · simp [c1, List.getElem?_take_of_lt c1]
      · by_cases c2 : i = 8
        · subst c2; simpa using h8
        · by_cases c3 : i < 13
          · have hlt : i - 9 < 4 := by omega
            simp [c1, c2, c3, List.getElem?_take_of_lt hlt, List.getElem?_drop,
              show 9 + (i - 9) = i by omega]
          · by_cases c4 : i = 13
            · subst c4; simpa using h13
            · by_cases c5 : i < 18
              · have hlt : i - 14 < 4 := by omega
                simp [c1, c2, c3, c4, c5, List.getElem?_take_of_lt hlt, List.getElem?_drop,
                  show 14 + (i - 14) = i by omega]
              · by_cases c6 : i = 18
                · subst c6; simpa using h18
                · by_cases c7 : i < 23
                  · have hlt : i - 19 < 4 := by omega
                    simp [c1, c2, c3, c4, c5, c6, c7, List.getElem?_take_of_lt hlt,
                      List.getElem?_drop, show 19 + (i - 19) = i by omega]
                  · by_cases c8 : i = 23
                    · subst c8; simpa using h23
                    · simp [c1, c2, c3, c4, c5, c6, c7, c8, List.getElem?_drop,
                        show 24 + (i - 24) = i by omega]
    have hs_eq : s = String.ofList (s.toList.take 8) ++ "-" ++
        String.ofList ((s.toList.drop 9).take 4) ++ "-" ++
        String.ofList ((s.toList.drop 14).take 4) ++ "-" ++
        String.ofList ((s.toList.drop 19).take 4) ++ "-" ++
        String.ofList (s.toList.drop 24) := by
      have htl : (String.ofList (s.toList.take 8) ++ "-" ++
          String.ofList ((s.toList.drop 9).take 4) ++ "-" ++
          String.ofList ((s.toList.drop 14).take 4) ++ "-" ++
          String.ofList ((s.toList.drop 19).take 4) ++ "-" ++
          String.ofList (s.toList.drop 24)).toList = s.toList := by
        simpa [String.toList_append, String.toList_ofList] using hdecomp.symm
      exact String.ofList_toList.symm.trans ((congrArg String.ofList htl.symm).trans String.ofList_toList)
    refine ⟨hs_eq, by simpa [String.toList_ofList] using hl1,
      by simpa [String.toList_ofList] using hl2, by simpa [String.toList_ofList] using hl3,
      by simpa [String.toList_ofList] using hl4, by simpa [String.toList_ofList] using hl5, ?_⟩
    intro g hg c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · rw [String.toList_ofList] at hc; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      rw [hl1] at hk
      simpa using hhex_at k (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [String.toList_ofList] at hc; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      rw [hl2] at hk
      simpa using hhex_at (9 + k) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [String.toList_ofList] at hc; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      rw [hl3] at hk
      simpa using hhex_at (14 + k) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [String.toList_ofList] at hc; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      rw [hl4] at hk
      simpa using hhex_at (19 + k) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [String.toList_ofList] at hc; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      rw [hl5] at hk
      simpa using hhex_at (24 + k) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rintro ⟨hs_eq, hl1, hl2, hl3, hl4, hl5, hhex⟩
    generalize hg1_def : String.ofList (s.toList.take 8) = g1 at hs_eq hl1 hhex
    generalize hg2_def : String.ofList ((s.toList.drop 9).take 4) = g2 at hs_eq hl2 hhex
    generalize hg3_def : String.ofList ((s.toList.drop 14).take 4) = g3 at hs_eq hl3 hhex
    generalize hg4_def : String.ofList ((s.toList.drop 19).take 4) = g4 at hs_eq hl4 hhex
    generalize hg5_def : String.ofList (s.toList.drop 24) = g5 at hs_eq hl5 hhex
    have hlist : s.toList = g1.toList ++ ['-'] ++ g2.toList ++ ['-'] ++
        g3.toList ++ ['-'] ++ g4.toList ++ ['-'] ++ g5.toList := by
      have h0 := congrArg String.toList hs_eq
      simpa [String.toList_append] using h0
    have hlen : s.toList.length = 36 := by
      rw [hlist]
      simp only [List.length_append, List.length_singleton, hl1, hl2, hl3, hl4, hl5]
    refine ⟨hlen, fun ⟨i, hi⟩ => ?_⟩
    rw [hlist, uuid_groups_getElem? hl1 hl2 hl3 hl4 hl5 i hi]
    dsimp only
    by_cases c1 : i < 8
    · have hni : i ∉ [8, 13, 18, 23] := by simp; omega
      simp only [hni, c1, ↓reduceIte]
      exact ⟨g1.toList[i]'(by omega), List.getElem?_eq_getElem (by omega),
        hhex g1 (by simp) _ (List.getElem_mem _)⟩
    · by_cases c2 : i = 8
      · subst c2; simp
      · by_cases c3 : i < 13
        · have hni : i ∉ [8, 13, 18, 23] := by simp; omega
          simp only [hni, c1, c2, c3, ↓reduceIte]
          exact ⟨g2.toList[i - 9]'(by omega), List.getElem?_eq_getElem (by omega),
            hhex g2 (by simp) _ (List.getElem_mem _)⟩
        · by_cases c4 : i = 13
          · subst c4; simp
          · by_cases c5 : i < 18
            · have hni : i ∉ [8, 13, 18, 23] := by simp; omega
              simp only [hni, c1, c2, c3, c4, c5, ↓reduceIte]
              exact ⟨g3.toList[i - 14]'(by omega), List.getElem?_eq_getElem (by omega),
                hhex g3 (by simp) _ (List.getElem_mem _)⟩
            · by_cases c6 : i = 18
              · subst c6; simp
              · by_cases c7 : i < 23
                · have hni : i ∉ [8, 13, 18, 23] := by simp; omega
                  simp only [hni, c1, c2, c3, c4, c5, c6, c7, ↓reduceIte]
                  exact ⟨g4.toList[i - 19]'(by omega), List.getElem?_eq_getElem (by omega),
                    hhex g4 (by simp) _ (List.getElem_mem _)⟩
                · by_cases c8 : i = 23
                  · subst c8; simp
                  · have hni : i ∉ [8, 13, 18, 23] := by simp; omega
                    simp only [hni, c1, c2, c3, c4, c5, c6, c7, c8, ↓reduceIte]
                    exact ⟨g5.toList[i - 24]'(by omega), List.getElem?_eq_getElem (by omega),
                      hhex g5 (by simp) _ (List.getElem_mem _)⟩

/-- `Format.uuid` accepts precisely five hyphen-separated hexadecimal groups of lengths `8-4-4-4-12`. -/
theorem uuid_iff (s : String) :
    uuid s = true ↔
      ∃ g1 g2 g3 g4 g5 : String,
        s = g1 ++ "-" ++ g2 ++ "-" ++ g3 ++ "-" ++ g4 ++ "-" ++ g5 ∧
        g1.toList.length = 8 ∧ g2.toList.length = 4 ∧ g3.toList.length = 4 ∧
        g4.toList.length = 4 ∧ g5.toList.length = 12 ∧
        ∀ g ∈ [g1, g2, g3, g4, g5], ∀ c ∈ g.toList, IsHexChar c := by
  constructor
  · intro h
    obtain ⟨hs, h1, h2, h3, h4, h5, hh⟩ := (uuid_eq_iff s).mp h
    exact ⟨_, _, _, _, _, hs, h1, h2, h3, h4, h5, hh⟩
  · rintro ⟨g1, g2, g3, g4, g5, rfl, h1, h2, h3, h4, h5, hh⟩
    rw [uuid_eq_iff]
    dsimp only
    have hlist : (g1 ++ "-" ++ g2 ++ "-" ++ g3 ++ "-" ++ g4 ++ "-" ++ g5).toList =
        g1.toList ++ ['-'] ++ g2.toList ++ ['-'] ++ g3.toList ++ ['-'] ++ g4.toList ++ ['-'] ++ g5.toList := by
      simp [String.toList_append]
    have hg1 : String.ofList ((g1 ++ "-" ++ g2 ++ "-" ++ g3 ++ "-" ++ g4 ++ "-" ++ g5).toList.take 8) = g1 := by
      rw [hlist]; simp only [List.append_assoc]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), String.ofList_toList]
    have hg2 : String.ofList (((g1 ++ "-" ++ g2 ++ "-" ++ g3 ++ "-" ++ g4 ++ "-" ++ g5).toList.drop 9).take 4) = g2 := by
      rw [hlist]; simp only [List.append_assoc, List.singleton_append]
      simp only [List.drop_append, h1, List.drop_of_length_le (by omega : g1.toList.length ≤ 9),
        List.nil_append, Nat.reduceSub, List.drop_succ_cons, List.drop_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), String.ofList_toList]
    have hg3 : String.ofList (((g1 ++ "-" ++ g2 ++ "-" ++ g3 ++ "-" ++ g4 ++ "-" ++ g5).toList.drop 14).take 4) = g3 := by
      rw [hlist, show g1.toList ++ ['-'] ++ g2.toList ++ ['-'] ++ g3.toList ++ ['-'] ++ g4.toList ++ ['-'] ++ g5.toList =
          (g1.toList ++ ['-'] ++ g2.toList) ++ ('-' :: (g3.toList ++ (['-'] ++ g4.toList ++ ['-'] ++ g5.toList))) by simp [List.append_assoc]]
      have hlen13 : (g1.toList ++ ['-'] ++ g2.toList).length = 13 := by simp [h1, h2]
      simp only [List.drop_append, hlen13, List.drop_of_length_le (by omega : (g1.toList ++ ['-'] ++ g2.toList).length ≤ 14),
        List.nil_append, Nat.reduceSub, List.drop_succ_cons, List.drop_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), String.ofList_toList]
    have hg4 : String.ofList (((g1 ++ "-" ++ g2 ++ "-" ++ g3 ++ "-" ++ g4 ++ "-" ++ g5).toList.drop 19).take 4) = g4 := by
      rw [hlist, show g1.toList ++ ['-'] ++ g2.toList ++ ['-'] ++ g3.toList ++ ['-'] ++ g4.toList ++ ['-'] ++ g5.toList =
          (g1.toList ++ ['-'] ++ g2.toList ++ ['-'] ++ g3.toList) ++ ('-' :: (g4.toList ++ (['-'] ++ g5.toList))) by simp [List.append_assoc]]
      have hlen18 : (g1.toList ++ ['-'] ++ g2.toList ++ ['-'] ++ g3.toList).length = 18 := by simp [h1, h2, h3]
      simp only [List.drop_append, hlen18, List.drop_of_length_le (by omega : (g1.toList ++ ['-'] ++ g2.toList ++ ['-'] ++ g3.toList).length ≤ 19),
        List.nil_append, Nat.reduceSub, List.drop_succ_cons, List.drop_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), String.ofList_toList]
    have hg5 : String.ofList ((g1 ++ "-" ++ g2 ++ "-" ++ g3 ++ "-" ++ g4 ++ "-" ++ g5).toList.drop 24) = g5 := by
      rw [hlist, show g1.toList ++ ['-'] ++ g2.toList ++ ['-'] ++ g3.toList ++ ['-'] ++ g4.toList ++ ['-'] ++ g5.toList =
          (g1.toList ++ ['-'] ++ g2.toList ++ ['-'] ++ g3.toList ++ ['-'] ++ g4.toList) ++ ('-' :: g5.toList) by simp [List.append_assoc]]
      have hlen23 : (g1.toList ++ ['-'] ++ g2.toList ++ ['-'] ++ g3.toList ++ ['-'] ++ g4.toList).length = 23 := by simp [h1, h2, h3, h4]
      simp only [List.drop_append, hlen23, List.drop_of_length_le (by omega : (g1.toList ++ ['-'] ++ g2.toList ++ ['-'] ++ g3.toList ++ ['-'] ++ g4.toList).length ≤ 24),
        List.nil_append, Nat.reduceSub, List.drop_succ_cons, List.drop_zero]
      exact String.ofList_toList
    rw [hg1, hg2, hg3, hg4, hg5]
    exact ⟨rfl, h1, h2, h3, h4, h5, hh⟩
end Format

/-- A format is an annotation; the Lean predicate specifies the exact accepted subset. -/
abbrev formatted (label : String) (test : String → Bool) (schema : Json → Json) :=
  string.refine (fun s => test s = true) (.custom label) (fun _ => "Input should be a valid " ++ label) schema

private def datePattern : String :=
  "(000[1-9]|00[1-9][0-9]|0[1-9][0-9]{2}|[1-9][0-9]{3})-(0[1-9]|1[0-2])-(0[1-9]|[12][0-9]|3[01])"

private def timePattern : String :=
  "([01][0-9]|2[0-3]):[0-5][0-9]:[0-5][0-9]"

abbrev date := formatted "date" Format.date (fun schema =>
  JsonSchema.setProp "pattern" ("^" ++ datePattern ++ "$")
    (JsonSchema.setProp "format" "date" schema))
abbrev time := formatted "time" Format.time
  (JsonSchema.setProp "pattern" ("^" ++ timePattern ++ "$"))
abbrev dateTime := formatted "date-time" Format.dateTime (fun schema =>
  JsonSchema.setProp "pattern" ("^" ++ datePattern ++ "T" ++ timePattern ++ "Z$")
    (JsonSchema.setProp "format" "date-time" schema))
abbrev uuid := formatted "uuid" Format.uuid (fun schema =>
  JsonSchema.setProp "pattern" "^[0-9a-fA-F]{8}(-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}$"
    (JsonSchema.setProp "format" "uuid" schema))
abbrev email := formatted "email" Format.email (JsonSchema.setProp "format" "email")

/-- A case-sensitive string from an explicit enumeration. Empty sets are rejected
at construction so the emitted JSON Schema always has a nonempty enum. -/
abbrev enumString (first : String) (rest : List String := []) :=
  let values := (first :: rest).eraseDups
  string.refine (fun s => s ∈ values) .enum
    (fun _ => "Input should be one of: " ++ String.intercalate ", " values)
    (JsonSchema.setProp "enum" (.arr (values.map Json.str).toArray))

end Leandantic.Codec
