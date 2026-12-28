<p align="center">
  <img src="docs/assets/banner.png" alt="leandantic: Pydantic-style validation with Lean 4 proofs" width="880">
</p>

<p align="center"><strong>Pydantic-style validation with Lean 4 proofs</strong></p>

<p align="center">
  <a href="https://github.com/conao3/lean-leandantic/actions/workflows/ci.yml"><img src="https://github.com/conao3/lean-leandantic/actions/workflows/ci.yml/badge.svg?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/github/license/conao3/lean-leandantic" alt="License: Apache-2.0"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.37.1-blue" alt="Lean v4.37.1"></a>
  <a href="https://github.com/conao3/lean-leandantic/stargazers"><img src="https://img.shields.io/github/stars/conao3/lean-leandantic?style=flat" alt="GitHub stars"></a>
</p>

<p align="center">
  <a href="https://sample.conao3.com/leandantic/">Live demo</a> |
  <a href="#quick-start">Quick start</a> |
  <a href="#cross-field-checks-and-tagged-unions">Models &amp; unions</a> |
  <a href="#key-capabilities">Capabilities</a> |
  <a href="#documentation">Docs</a> |
  <a href="#development">Development</a>
</p>

# leandantic

Hand-written JSON decoders, validation rules, JSON Schemas, and proofs easily drift out of sync. `leandantic` generates all four from one `model` declaration in Lean 4 (with zero external dependencies), returning validated values that carry their constraints as proofs and reporting every violation together with structured paths and error codes.

Try the WebAssembly validator in your browser at [sample.conao3.com/leandantic](https://sample.conao3.com/leandantic/), or run the CLI demo with one command:

```sh
nix run github:conao3/lean-leandantic
```

**Before:** untyped JSON with three mistakes: `{"name": 42, "age": 17, "admin": "yes"}`.

**After:** all violations reported together with path and error code (while valid input like `{"name": "Alice", "age": "24"}` produces a `User` proving `18 ≤ age`):

<!-- example:error-report -->
```
3 validation errors for User
name
  Input should be a valid string [code=string_type]
age
  Input should be greater than or equal to 18 [code=greater_than_equal]
admin
  Input should be a valid boolean, unable to interpret input [code=bool_parsing]
```

## Quick start

Add `leandantic` (Lean 4.37.1) to `lakefile.toml` and run `lake update`:

```toml
[[require]]
name = "leandantic"
git = "https://github.com/conao3/lean-leandantic"
rev = "v0.1.0"
```

Define a model, validate JSON, and use its proof-carrying fields and verified round-trip theorem:

<!-- example:quickstart -->
```lean
import Leandantic
open Leandantic
open scoped Leandantic.Syntax

model User (derive := true) where
  name : String (minLength := 1)
  age : Nat (ge := 18) (le := 120)
  admin : Bool := false

/-- info: Except.ok { name := "Ada", age := 36, admin := false } -/
#guard_msgs in
#eval User.validateJson r#"{"name":"Ada","age":"36"}"#

example (u : User) : 18 ≤ u.age.val ∧ u.age.val ≤ 120 := u.age.property

example (u : User) {s : String} (h : u.dumpVerified? = some s) :
    User.validateVerified s = .ok u :=
  Model.validateVerified_dumpVerified u h
```

## Cross-field checks and tagged unions

Attach cross-field `where` predicates (`T.Checked` carries the proof) and derive tagged unions with `derive_tagged`:

<!-- example:stay -->
```lean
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
```

<!-- example:tagged -->
```lean
import Leandantic

namespace Messaging
open Leandantic
open scoped Leandantic.Syntax

model Message (extra := .forbid, derive := true) where
  body : String (minLength := 1)
  priority as "level" : Nat

inductive Event where
  | idle
  | retry (seconds : Nat)
  | sent (message : Message)
  deriving BEq, Repr

derive_tagged Event (discriminator := "kind") [sent => "message.sent"]

model Batch (derive := true) where
  events : List Event

end Messaging
```

## Key capabilities

- **Proof-carrying bounds & formats**: Built-in codecs for `Nat`/`Int` ranges, string/list lengths, exact base-10 `decimal`, `date`, `time`, `dateTime`, `uuid`, `email`, `enumString`, and sorted `StringMap`.
- **Proved round-trips**: `validate (dumpJsonValue u) = .ok u` and `validateVerified` / `dumpVerified?` round-trip via the total [VerifiedJson](Leandantic/VerifiedJson.lean) printer/parser.
- **Draft 2020-12 JSON Schema & `TypeAdapter`**: Generate schemas (`T.jsonSchemaString`) for models, tagged unions, and collections (`TypeAdapter.ofType`).
- **Pre-parse safety guards**: Configurable limits (8 MiB, depth 128, 4,096 digits, exponent 400) and optional `rejectDuplicateKeys := true`.

## Local Lake consumer

Place a checkout beside your project as `../lean-leandantic` with matching `lean-toolchain`:

<!-- example:local-dependency -->
```toml
name = "consumer"
defaultTargets = ["Consumer"]

[[require]]
name = "leandantic"
path = "../lean-leandantic"

[[lean_lib]]
name = "Consumer"
```

<!-- example:local-consumer -->
```lean
import Leandantic
open Leandantic
open scoped Leandantic.Syntax

model Customer where
  id : Nat
  name : String (minLength := 1)

abbrev customers := TypeAdapter.ofType (List Customer)

example (xs : List Customer) : customers.validate (customers.dumpJsonValue xs) = .ok xs :=
  customers.validate_dumpJsonValue xs

#eval (customers.validateJson "[{\"id\":1,\"name\":\"Ada\"}]").map customers.dumpJson
```

## Documentation

- [Reference guide](docs/reference.md): Full `model` syntax, built-in codecs table, `derive_tagged` details, structured errors, input limits, round-trip guarantees, and trusted boundary.
- [Examples](Examples): `User.lean`, `Team.lean`, `Advanced.lean`, `Stay.lean`, `Tagged.lean`, and [Tests/Certified.lean](Tests/Certified.lean).

## Development

```sh
nix develop -c make check    # format, build, leankeel, tests, README & consumer checks, axiom audit
nix develop -c make audit    # leanassay mutation audit
nix build                    # isolated Nix build
```

## License

[Apache-2.0](LICENSE). Inspired by [clojure-clantic](https://github.com/conao3/clojure-clantic) and [Pydantic](https://docs.pydantic.dev/).
