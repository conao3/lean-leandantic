import Leanassay
import Leandantic.JsonOutput

open Lean
open Leandantic
open Leandantic.JsonOutput
open Plausible

private structure JsonNumberBox where
  val : JsonNumber
  deriving Repr

private instance : Shrinkable JsonNumberBox where
  shrink _ := []

private def boundaryExponents : Array Nat :=
  #[0, 1, 2, 3, 15, 16, 17, 18, 100, 399, 400, 401, 402, 2000, 4494, 4495, 4496, 4497, 5000]

private def boundaryMantissas : Array Int :=
  #[ 0, 1, -1, 2, -2, 9, -9, 10, -10, 12, -12, 99, -99, 100, -100
   , 123, -123, 1200, -1200, 9999999999999999, -9999999999999999
   , 123456789012345678, -123456789012345678 ]

private instance : Arbitrary JsonNumberBox where
  arbitrary := do
    let mode ← Gen.choose Nat 0 3 (Nat.zero_le _)
    if mode.val ≤ 2 then
      let mi ← Gen.choose Nat 0 (boundaryMantissas.size - 1) (Nat.zero_le _)
      let ei ← Gen.choose Nat 0 (boundaryExponents.size - 1) (Nat.zero_le _)
      return ⟨⟨boundaryMantissas[mi.val]!, boundaryExponents[ei.val]!⟩⟩
    else
      let neg ← Gen.chooseAny Bool
      let mag ← Gen.choose Nat 0 1000000 (Nat.zero_le _)
      let exp ← Gen.choose Nat 0 4600 (Nat.zero_le _)
      let m : Int := if neg then -Int.ofNat mag.val else Int.ofNat mag.val
      return ⟨⟨m, exp.val⟩⟩

local instance (priority := high) jsonNumberSampleable : SampleableExt JsonNumber where
  proxy := JsonNumberBox
  interp b := b.val

set_option assay.samples 300
set_option assay.failOnHole true

#assay JsonOutput.number using
  parseDecimal_number
  number_has_exponent_iff
  number_has_dot_iff
  scan_number_eq_none
