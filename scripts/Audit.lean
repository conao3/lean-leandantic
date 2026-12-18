import Lean
import Leandantic

/-! Check declarations by their defining module, including private helpers and
generated code, so adding a theorem doesn't require updating a name list. -/
open Lean

run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for modName in header.moduleNames, data in header.moduleData do
    unless (`Leandantic).isPrefixOf modName do continue
    for name in data.constNames do
      count := count + 1
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} in {modName} depends on unexpected axiom {ax}"
  if count == 0 then throwError "No Leandantic declarations found"
  logInfo m!"Audited {count} library declarations"
