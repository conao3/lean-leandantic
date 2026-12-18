import Examples

/-! Shared executable test harness. -/

open Leandantic

structure Stats where
  passed : Nat := 0
  failed : Nat := 0

def check (ref : IO.Ref Stats) (name : String) (cond : Bool) (detail : String := "") : IO Unit := do
  if cond then
    ref.modify fun s => { s with passed := s.passed + 1 }
    IO.println s!"  PASS  {name}"
  else
    ref.modify fun s => { s with failed := s.failed + 1 }
    IO.println s!"  FAIL  {name}{if detail.isEmpty then "" else "\n        " ++ detail}"

def okUser : Except ValidationError User → Option User
  | .ok u => some u
  | .error _ => none

def errOf : Except ValidationError α → Option ValidationError
  | .ok _ => none
  | .error e => some e

def showResult [ToString α] : Except ValidationError α → String
  | .ok a => s!"ok: {a}"
  | .error e => s!"error: {e}"

def codesOf (r : Except ValidationError α) : List String :=
  match r with
  | .ok _ => []
  | .error e => e.codes.map toString

def locsOf (r : Except ValidationError α) : List String :=
  match r with
  | .ok _ => []
  | .error e => e.locs
