import Tests.Basics
import Tests.LargeLists
import Tests.Models
import Tests.Verified
import Tests.Formats
import Tests.JsonInput
import Tests.Adapter
import Tests.Ergonomics
import Tests.Checked
import Tests.Certified
import Tests.Api
import Tests.Tagged

/-! Run all sections in one executable so a failed check fails `lake test`. -/

def main : IO UInt32 := do
  let ref ← IO.mkRef ({} : Stats)

  Tests.Basics.run ref
  Tests.LargeLists.run ref
  Tests.Models.run ref
  Tests.Verified.run ref
  Tests.Formats.run ref
  Tests.JsonInput.run ref
  Tests.Adapter.run ref
  Tests.Ergonomics.run ref
  Tests.Checked.run ref
  Tests.Certified.run ref
  Tests.Api.run ref
  Tests.Tagged.run ref

  let s ← ref.get
  IO.println s!"\n{s.passed} passed, {s.failed} failed"
  return if s.failed == 0 then 0 else 1
