import Leandantic
open Leandantic
open scoped Leandantic.Syntax

model Stay (strict := true, extra := .forbid) where
  arrival : Nat
  departure as "check_out" : Nat
  where "invalid_range" at departure : (fun s => s.arrival < s.departure) =>
    "Departure must be after arrival"

example (s : Stay.Checked) : s.val.arrival < s.val.departure := s.property

#guard match Stay.validateJsonChecked r#"{"arrival":4,"check_out":3}"# with
  | .error e => e.codes == [.custom "invalid_range"] && e.errors.map (·.pointer) == #["/check_out"]
  | .ok _ => false
