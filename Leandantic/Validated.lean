import Leandantic.Error

/-!
# `Validated`: an error-accumulating applicative

Unlike `Except`, combining two failures keeps *both* error lists, so a model
reports every bad field in one go.
-/

namespace Leandantic
open Lean

inductive Validated (α : Type) where
  | ok (value : α)
  | err (errors : Array ErrorDetail)

namespace Validated

def fail (loc : Path) (code : ErrorCode) (msg : String) (input : Option Json := none) :
    Validated α :=
  .err #[{ loc, code, msg, input }]

def map (f : α → β) : Validated α → Validated β
  | ok a => ok (f a)
  | err e => err e

/-- Applicative combination that accumulates errors from both sides. -/
def seq : Validated (α → β) → Validated α → Validated β
  | ok f, ok a => ok (f a)
  | ok _, err e => err e
  | err e, ok _ => err e
  | err e1, err e2 => err (e1 ++ e2)

def map2 (f : α → β → γ) (a : Validated α) (b : Validated β) : Validated γ :=
  (a.map f).seq b

def errors : Validated α → Array ErrorDetail
  | ok _ => #[]
  | err e => e

def toExcept (title : String) : Validated α → Except ValidationError α
  | ok a => .ok a
  | err e => .error { title, errors := e }

/-- Errors are never dropped: the errors of `seq` are exactly the errors of both sides. -/
theorem errors_seq (f : Validated (α → β)) (a : Validated α) :
    (f.seq a).errors = f.errors ++ a.errors := by
  cases f <;> cases a <;> simp [seq, errors]

end Validated

end Leandantic
