import Leanassay
import Leandantic.Formats

open Leandantic.Codec
open Plausible

private structure StringBox where
  val : String
  deriving Repr

private instance : Shrinkable StringBox where
  shrink _ := []

private def hexAlphabet : Array Char :=
  "0123456789abcdefABCDEF".toList.toArray

private def nearHexChars : Array Char :=
  "/:`g@G-_zZ ".toList.toArray

private def baseUuid : String :=
  "01234567-89ab-cdef-ABCD-EF0123456789"

private def replaceAt (s : String) (idx : Nat) (c : Char) : String :=
  String.ofList (s.toList.set idx c)

private def uuidBoundaryStrings : List String :=
  let noHyphens := [8, 13, 18, 23].map fun i => replaceAt baseUuid i '0'
  let shiftedHyphens := [7, 9, 12, 14, 17, 19, 22, 24].map fun i => replaceAt baseUuid i '-'
  let badHex := ['/', ':', '`', 'g', '@', 'G'].zipIdx.map fun (c, k) =>
    replaceAt baseUuid k c
  [ baseUuid
  , "ffffffff-ffff-ffff-ffff-ffffffffffff"
  , "FFFFFFFF-FFFF-FFFF-FFFF-FFFFFFFFFFFF"
  , "00000000-0000-0000-0000-000000000000"
  , "01234567-89ab-cdef-ABCD-EF012345678"
  , "01234567-89ab-cdef-ABCD-EF01234567890"
  , "01234567-89ab-cdef-ABCD-EF01234567é"
  ] ++ noHyphens ++ shiftedHyphens ++ badHex

private def monthDayBoundaryStrings : List String :=
  ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat).flatMap fun m =>
    ([0, 1, 28, 29, 30, 31, 32] : List Nat).map fun d =>
      Format.formatYMD 2024 m d

private def formatBoundaryStrings : Array String :=
  ( [ ""
    , "0000-01-01"
    , "0001-01-01"
    , "1234-05-06"
    , "9999-12-31"
    , "2024-02-29"
    , "2023-02-29"
    , "2023-02-28"
    , "2024-02-30"
    , "1900-02-29"
    , "1900-02-28"
    , "2000-02-29"
    , "2100-02-29"
    , "2400-02-29"
    , "2024-00-15"
    , "2024-13-15"
    , "2024/03-15"
    , "2024-03/15"
    , "/024-01-01"
    , ":024-01-01"
    , "2/24-01-01"
    , "20:4-01-01"
    , "202/-01-01"
    , "2024-/1-01"
    , "2024-0:-01"
    , "2024-01-/1"
    , "2024-01-0:"
    , "2024-3-15"
    , "2024-03-150"
    , "2024-1-あ"
    , "00:00:00"
    , "12:34:56"
    , "23:59:59"
    , "24:00:00"
    , "23:00:00"
    , "00:59:00"
    , "00:60:00"
    , "00:00:59"
    , "00:00:60"
    , "12-34:56"
    , "12:34-56"
    , "/2:00:00"
    , ":2:00:00"
    , "1/:00:00"
    , "12:/0:00"
    , "12:0::00"
    , "12:00:/0"
    , "12:00:0:"
    , "1:34:56"
    , "12:34:560"
    , "12:3:あ"
    , "2024-02-29T23:59:59Z"
    , "2000-02-29T00:00:00Z"
    , "1900-02-29T00:00:00Z"
    , "2023-02-29T12:00:00Z"
    , "2024-02-29T24:00:00Z"
    , "2024-02-29 23:59:59Z"
    , "2024-02-29t23:59:59Z"
    , "2024-02-29T23:59:59z"
    , "2024-02-29T23:59:59+"
    , "2024-02-29T23:59:59"
    , "2024-02-29T23:59:59Z!"
    , "2024-02-29T23:59:あ"
    ] ++ monthDayBoundaryStrings ++ uuidBoundaryStrings ).toArray

private def genRandomUuid : Gen String := do
  let mut cs : Array Char := #[]
  for i in [:36] do
    if i == 8 || i == 13 || i == 18 || i == 23 then
      cs := cs.push '-'
    else
      let k ← Gen.choose Nat 0 (hexAlphabet.size - 1) (Nat.zero_le _)
      cs := cs.push hexAlphabet[k.val]!
  let tweak ← Gen.choose Nat 0 2 (Nat.zero_le _)
  if tweak.val == 0 then
    return String.ofList cs.toList
  else
    let pos ← Gen.choose Nat 0 35 (Nat.zero_le _)
    let bad ← Gen.choose Nat 0 (nearHexChars.size - 1) (Nat.zero_le _)
    return String.ofList (cs.set! pos.val nearHexChars[bad.val]!).toList

private instance : Arbitrary StringBox where
  arbitrary := do
    let mode ← Gen.choose Nat 0 4 (Nat.zero_le _)
    if mode.val ≤ 2 then
      let idx ← Gen.choose Nat 0 (formatBoundaryStrings.size - 1) (Nat.zero_le _)
      return ⟨formatBoundaryStrings[idx.val]!⟩
    else if mode.val == 3 then
      let kind ← Gen.choose Nat 0 2 (Nat.zero_le _)
      let y ← Gen.choose Nat 0 2500 (Nat.zero_le _)
      let m ← Gen.choose Nat 0 13 (Nat.zero_le _)
      let d ← Gen.choose Nat 0 32 (Nat.zero_le _)
      let h ← Gen.choose Nat 0 25 (Nat.zero_le _)
      let mn ← Gen.choose Nat 0 61 (Nat.zero_le _)
      let sc ← Gen.choose Nat 0 61 (Nat.zero_le _)
      if kind.val == 0 then
        return ⟨Format.formatYMD y.val m.val d.val⟩
      else if kind.val == 1 then
        return ⟨Format.formatHMS h.val mn.val sc.val⟩
      else
        return ⟨Format.formatYMD y.val m.val d.val ++ "T" ++
          Format.formatHMS h.val mn.val sc.val ++ "Z"⟩
    else
      return ⟨← genRandomUuid⟩

local instance (priority := high) formatStringSampleable : SampleableExt String where
  proxy := StringBox
  interp b := b.val

set_option assay.samples 1500
set_option assay.failOnHole true

#assay Format.date using
  Format.date_eq_iff

#assay Format.time using
  Format.time_eq_iff

#assay Format.dateTime using
  Format.dateTime_eq_iff

#assay Format.uuid using
  Format.uuid_eq_iff
