import Tests.Support

open Leandantic
open scoped Leandantic.Syntax

namespace Tests.Checked

model Window (strict := true, extra := .forbid) where
  low : Nat
  high as "until" : Nat
  count : Nat := 1
  where "order" at high : (fun w => w.low < w.high) => "Invalid interval"
  where "positive" : (fun w => 0 < w.count) => "Empty interval"
  where "capacity" at count : (fun w => w.count ≤ w.high - w.low) => "Capacity exceeded"

-- Access to all three proofs, in declaration order, without rerunning validation.
example (w : Window.Checked) : w.val.low < w.val.high := w.property.1
example (w : Window.Checked) : 0 < w.val.count := w.property.2.1
example (w : Window.Checked) : w.val.count ≤ w.val.high - w.val.low := w.property.2.2
example (w : Window.Checked) : Window.validate w.val.dumpJsonValue = .ok w.val :=
  Window.validate_dumpJsonValue_of_valid w.val fun p => (Window.checks_iff w.val p).mpr w.property

structure RawInterval where
  low : Nat
  high : Nat
  deriving DecidableEq, Repr

abbrev RefinedInterval := { r : RawInterval // r.low < r.high }

def RefinedInterval.baseSchema : ObjCodec RawInterval RawInterval :=
  RawInterval.mk
    <$> field "low" Codec.nat RawInterval.low
    <*> field "high" Codec.nat RawInterval.high

def RefinedInterval.schema : ObjCodec RefinedInterval RefinedInterval :=
  (RefinedInterval.baseSchema.refine (fun r => r.low < r.high) (.custom "order")
    (fun _ => "Invalid interval")).contramap Subtype.val

instance : Model RefinedInterval where
  name := "RefinedInterval"
  schema := RefinedInterval.schema

instance : LawfulModel RefinedInterval := by
  leandantic_lawful RefinedInterval.schema

example (r : RefinedInterval) : Model.validate (Model.dumpJsonValue r) = .ok r :=
  Model.validate_dumpJsonValue r

def run (ref : IO.Ref Stats) : IO Unit := do
  check ref "refined combinator model derives LawfulModel and round-trips" <|
    let r : RefinedInterval := ⟨{ low := 2, high := 7 }, by decide⟩
    (Model.validate (Model.dumpJsonValue r)).toOption == some r &&
      codesOf (Model.validateJson (α := RefinedInterval) r#"{"low":7,"high":2}"#) == ["order"]
  check ref "checked model accepts defaults" <|
    match Window.validateJsonChecked r#"{"low":0,"until":2}"# with
    | .ok w => w.val.count == 1
    | .error _ => false
  check ref "checked model accumulates failures at aliased paths" <|
    let bad := Window.validateChecked (Lean.Json.mkObj [("low", 5), ("until", 2)])
    codesOf bad == ["order", "capacity"] && locsOf bad == ["until", "count"]
  check ref "checked model retains strictness and extra policy" <|
    codesOf (Window.validateJsonChecked r#"{"low":"0","until":2,"other":1}"#) ==
      ["nat_type", "extra_forbidden"]
  check ref "checked model honors duplicate key rejection" <|
    codesOf (Window.validateJsonChecked r#"{"low":0,"low":1,"until":2}"#
      { rejectDuplicateKeys := true }) == ["json_duplicate_key"]
  check ref "checked model honors text limits" <|
    codesOf (Window.validateJsonChecked "{}" { limits := { maxDepth := 0 } }) == ["json_too_deep"]
  check ref "checked model rejects invalid syntax" <|
    codesOf (Window.validateJsonChecked "{") == ["json_invalid"]

end Tests.Checked
