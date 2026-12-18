# Leandantic

**Pydantic-style data validation for Lean 4, where the validation rules are theorems.**

Declare a model once: names, codecs, constraints and defaults, each written exactly once.

```lean
import Leandantic
open Leandantic

leandantic_model User where
  name  : Codec.string
  age   : Codec.nat.atLeast 18        -- constraint lives in the type
  admin : Codec.bool := false         -- default

leandantic_model Team where
  name    : Codec.string.minLength 1
  members : Codec.list (Codec.model User)   -- nested models, lists

#eval (User.validateJson "{\"name\": \"Alice\", \"age\": \"24\", \"role\": \"x\"}").map User.dumpJson
-- ok: {"admin":false,"age":24,"name":"Alice"}

#eval IO.println (User.validateJson "{\"name\": 42, \"age\": 17}" |>.map User.dumpJson)
-- 2 validation errors for User (name: string_type, age: greater_than_equal)

-- Proofs, not runtime hopes:
example (u : User) : 18 ≤ u.age.val := u.age.property
example (u : User) : User.validate u.dumpJsonValue = .ok u := User.validate_dumpJsonValue u
example (t : Team) : ∀ m ∈ t.members, 18 ≤ m.age.val := fun m _ => m.age.property
```

`leandantic_model` generates the `structure`, its `ObjCodec` schema, the `Model` and the
*proved* `LawfulModel` instances, `T.validate` / `T.validateJson` / `T.dumpJsonValue` /
`T.dumpJson`, and the theorems `T.validate_dumpJsonValue`, `T.dump_keys` and
`T.validate_ignores_unknown`. Each field line is `name : codec [:= default]`; the field type
is read off the codec, constraints are `Subtype`s (`u.age.property : 18 <= u.age.val`).
It works inside namespaces. This block is compiled as `ReadmeDemo.lean`
(`lake env lean ReadmeDemo.lean`); more in `Examples/DSL.lean`.

## Low-level API (what the DSL expands to)

The combinators remain available for hand-written models:

```lean
import Leandantic
open Leandantic

structure User where
  name   : String
  age    : Nat
  age_ge : 18 ≤ age          -- the constraint is part of the type
  admin  : Bool

def User.schema : ObjCodec User User :=
  (fun name (age : {n : Nat // 18 ≤ n}) admin =>
      { name, age := age.val, age_ge := age.property, admin : User })
    <$> field  "name"  Codec.string              (·.name)
    <*> field  "age"   (Codec.nat.atLeast 18)    (fun u => ⟨u.age, u.age_ge⟩)
    <*> fieldD "admin" Codec.bool false          (·.admin)

instance : Model User := ⟨"User", User.schema⟩
instance : LawfulModel User := by leandantic_lawful User.schema   -- proved, not trusted
derive_leandantic User   -- User.validate, User.validateJson, u.dumpJsonValue, u.dumpJson
```

```lean
#eval do
  match User.validateJson "{\"name\": \"Alice\", \"age\": \"24\", \"role\": \"owner\"}" with
  | .ok u    => IO.println u.dumpJson   -- {"admin":false,"age":24,"name":"Alice"}
  | .error e => IO.println e
```

`"24"` became `24`, `admin` defaulted to `false`, and the unknown `role` key was dropped.

## Every error, with a path and a code

```lean
User.validateJson "{\"name\": 42, \"age\": 17, \"admin\": \"yes\"}"
```

```
3 validation errors for User
name
  Input should be a valid string [code=string_type]
age
  Input should be greater than or equal to 18 [code=greater_than_equal]
admin
  Input should be a valid boolean, unable to interpret input [code=bool_parsing]
```

Errors are plain data (`loc`, `code`, `msg`, `input`). `toString e` and `e.toJson`
show `loc`, `code` and `msg` only; the offending `input` is kept on each
`ErrorDetail` but printed only on request, with `e.render (withInput := true)` or
`e.toJson (withInput := true)` (it may hold secrets, or be very large). Nested
models and lists report precise locations such as `members[1].age` or `tags[1]`.

## Untrusted input: limits and error display

`T.validateJson s` is `T.validateJsonWith {} s`. Before `Lean.Json.parse` runs (it
builds `10 ^ e` for positive exponents and recurses on nesting), one linear scan of
the text checks `JsonLimits`. The scan tracks string literals and backslash escapes,
so brackets and `e` inside strings never count.

| Limit (`JsonLimits` field) | Default | Error code (loc `<root>`) |
|---|---|---|
| `maxDepth`: nesting of `[` / `{` | 128 | `json_too_deep` |
| `maxExponent`: magnitude of a number's exponent, `1e400` and `1e-400` still pass | 400 | `json_exponent_too_large` |

Ordinary scientific notation (`2.4e1`, `1E+2`) is unaffected. Pass your own limits
with `T.validateJsonWith { maxDepth := 32 } s`. Limit errors give the character
offset, never the text. A syntax error is `json_invalid` at `<root>` with the fixed
message `Invalid JSON: syntax error`, so no raw input is echoed. For `Lean.Json`
values built directly, `Codec.nat` does not compute a huge `10 ^ e`: a zero mantissa
is `0`, and a mantissa `m` with `m.log2 < e` is rejected as fractional at once.
Long lists are decoded by a tail-recursive decoder (`@[csimp]`, proved equal to the
specification `decodeList`), with errors in index order.

## The part Pydantic can't do: proofs

Because a model is ordinary Lean data, its guarantees are theorems you can use:

```lean
-- Constraints come out of validation as proofs.
theorem User.adult (u : User) : 18 ≤ u.age := u.age_ge

-- Round trip on Lean.Json values, for every user (proved for any lawful model).
theorem User.validate_dumpJsonValue (u : User) :
    User.validate u.dumpJsonValue = .ok u

-- Unknown keys can never change the outcome.
theorem User.validate_ignores_unknown (kvs) (hwf : kvs.WF) (k v)
    (hk : k ∉ ["name", "age", "admin"]) :
    User.validate (.obj (kvs.insert k v)) = User.validate (.obj kvs)
```

`leandantic_lawful` discharges the laws automatically for any schema built from
the combinators. No `sorry`, no custom axioms: `#print axioms` reports only
`propext`, `Classical.choice` and `Quot.sound` (see `Verify.lean`).

## What's in the box

| Piece | What it does |
|---|---|
| `Codec.string`, `Codec.nat`, `Codec.bool` | primitives; `nat` accepts `24`, `24.0`, `"24"`; `bool` accepts `"true"`/`"false"` |
| `.atLeast`, `.atMost`, `.minLength`, `.maxLength`, `Codec.refine` | constraints that produce a subtype, i.e. a proof |
| `Codec.list`, `Codec.option`, `Codec.model T` | lists (indexed errors), optional values, nested models |
| `field`, `fieldD`, `optField` | required, defaulted and optional fields |
| `leandantic_model` | the DSL: structure, schema, proved instances and theorems in one declaration |
| `Model`, `LawfulModel`, `derive_leandantic` | the model API and its laws |
| `JsonLimits`, `validateJsonWith` | input limits checked before parsing |
| `Validated` | error-accumulating applicative (`errors_seq`: no error is ever dropped) |

See `Examples/User.lean` and `Examples/Team.lean` (nested members, tags, optional
description).

## Build and test

Lean 4 `v4.35.0`, no dependencies beyond Lean core (`Lean.Json`).

```sh
lake build                  # library, examples, demo
lake test                   # executable test suite
lake exe leandantic-demo    # the examples above
lake env lean Verify.lean   # axiom audit of the theorems
```

## Scope and limitations

- The round-trip theorems are about `Lean.Json` values. The string round trip
  (`validateJson (dumpJson u)`) relies on Lean's JSON printer and parser, which
  are not verified here; it is covered by tests only.
- `Lawful` codecs need the dumped form to be accepted again, so lossy custom
  codecs fall outside the theorems (they still work at run time).
- The unknown-key theorem assumes a well-formed object map (`kvs.WF`), which is
  what `Json.parse` produces.
- Dumped objects use `Lean.Json`'s key order (sorted), not field order.
- Unknown keys are always ignored; there is no `extra="forbid"` mode yet.
- Models are declared with `leandantic_model` (or by hand with the combinators and
  `derive_leandantic`); there is no `deriving` handler.

Inspired by [clojure-clantic](https://github.com/conao3/clojure-clantic) and Pydantic.
