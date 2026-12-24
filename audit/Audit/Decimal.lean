import Leanassay
import Leandantic.Codec

open Leandantic.Codec

set_option assay.failOnHole true

#assay decimalNat? using
  decimalNat?_iff
  decimalNat?_trailingZeros

#assay decimalInt? using
  decimalInt?_iff
  decimalInt?_trailingZeros
