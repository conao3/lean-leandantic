<p align="center">
  <img src="docs/assets/banner.png" alt="leandantic: Pydantic-style validation with Lean 4 proofs" width="880">
</p>

<p align="center"><strong>Pydantic-style validation with Lean 4 proofs</strong></p>

<p align="center">
  <a href="https://github.com/conao3/lean-leandantic/actions/workflows/ci.yml"><img src="https://github.com/conao3/lean-leandantic/actions/workflows/ci.yml/badge.svg?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/github/license/conao3/lean-leandantic" alt="License: Apache-2.0"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.35.0-blue" alt="Lean v4.35.0"></a>
  <a href="https://github.com/conao3/lean-leandantic/stargazers"><img src="https://img.shields.io/github/stars/conao3/lean-leandantic?style=flat" alt="GitHub stars"></a>
</p>

<p align="center">
  <a href="https://sample.conao3.com/leandantic/">Live demo</a> |
  <a href="#install">Install</a> |
  <a href="#quickstart">Quickstart</a> |
  <a href="#cross-field-checks">Cross-field checks</a> |
  <a href="#round-trip-guarantees">Round-trip guarantees</a> |
  <a href="#json-schema-and-custom-codecs">JSON Schema</a> |
  <a href="Examples">Examples</a> |
  <a href="#build-and-test">Build and test</a>
</p>

# leandantic

Hand-written JSON decoders drift. The decoder, the validation rules, the JSON
Schema and the proofs each restate the same constraints, and nothing keeps
them in agreement. leandantic generates all of them from one model
declaration, and the validated value carries its constraints as proofs.

See it reject a bad record with Nix and no checkout:

```sh
nix run github:conao3/lean-leandantic
```

Before, the input is untyped JSON with three mistakes:

```json
{"name": 42, "age": 17, "admin": "yes"}
```

After, every mistake is reported with its path and code:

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

A valid record such as `{"name": "Alice", "age": "24"}` becomes a `User` whose
type proves `18 ≤ age`.

The name joins Lean and [Pydantic](https://docs.pydantic.dev/).

The [live demo](https://sample.conao3.com/leandantic/) runs the validator as
WebAssembly. Validation happens entirely in your browser, so the JSON you type
is not sent to a server. Its source is in
[conao3/sample](https://github.com/conao3/sample/tree/master/demos/leandantic).

## Install

Use Lean 4.35.0. Add this dependency to `lakefile.toml`, run `lake update`,
then import `Leandantic`. The library depends only on Lean.

```toml
[[require]]
name = "leandantic"
git = "https://github.com/conao3/lean-leandantic"
rev = "v0.1.0"
```

## Quickstart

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

The first example accepts a quoted number and fills in a default. Every
`User` carries both age bounds. The last theorem proves that whenever the
verified encoder returns text, validating that text recovers exactly the
original user. You can [try it locally](#use-a-local-checkout-from-lake)
with the Lean version in `lean-toolchain` and no package dependencies.

## Cross-field checks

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

Use `Stay.validateJsonChecked` when later code needs the proof. Its result
is `Except ValidationError Stay.Checked`. The subtype contains a `Stay` and
a proof of the declared predicate. Multiple checks produce a conjunction in
declaration order. For parsed JSON, use `Stay.validateChecked`. For the
verified parser, use `Stay.validateVerifiedChecked`.

`Stay.Checked` is also a field type. `List Stay.Checked` in another model or in
`TypeAdapter.ofType` keeps the proof on every element. A model whose fields
have unconditional laws gives a lawful `Stay.checkedCodec`, so the parent
round-trips without a hypothesis.

`Stay.validateJson` runs the same checks and returns an ordinary `Stay` on
success. You can construct a `Stay` by hand, so the round-trip theorem for
this model requires the checks to pass. [Advanced examples](Examples/Advanced.lean)
show the proof for nested bookings and dictionaries.

## Model declarations

Enable `model` with `open scoped Leandantic.Syntax` or use
`leandantic_model` directly. Both support the same declarations.

- Bounds are inclusive constant expressions. `Nat` and `Int` take `ge` and
  `le`. `String` and `List` take `minLength` and `maxLength`, as in
  `Int (ge := -10) (le := 10)` or `List String (minLength := 1)`. String
  length counts Unicode scalar values. Outside the DSL use `Codec.natRange`,
  `Codec.intRange`, `Codec.lengthRange` and `Codec.itemsRange`.
- `as "wire_key"` sets the key for input, output, error paths and schema.
  Duplicate wire keys, contradictory bounds and out-of-range
  defaults are compile-time errors.
- Use `:= none` to allow omission of a nullable field. `Option` alone
  accepts JSON null and still requires the key. Missing fields with defaults
  are validated in the selected mode, including checks on nested models.
- `strict := true` disables coercions recursively. By default, `Nat` and `Int`
  accept `"24"` and `24.0`, and `Bool` accepts `"true"` and `"false"`. Quoted
  integers are ASCII digits, with an optional minus sign for `Int`. Strict
  integers require a JSON number with stored exponent zero.
- `extra := .forbid` reports unknown keys alongside field errors. The
  default `.ignore` drops them. Nested models keep their own extra policy.
- `where "code" at field` attaches an error to that field's wire key.
  Omit `at field` to attach it to the model.
- A `/-- ... -/` comment before a field documents the structure field.

### Types, wire formats and dictionaries

Type shorthand uses a `DefaultCodec` instance. It covers `String`, `Bool`,
`Nat`, `Int`, `Lean.JsonNumber`, existing models, and recursive `List`, `Option`
and `StringMap` compositions. Explicit codecs still work for aliases, bounds and
custom formats. Opt into `(derive := true)` for `Repr` and `BEq`, or list classes as in
`(derive := [Repr, DecidableEq])`, when the fields support them. `Option (Option α)`
cannot distinguish `none` from `some none` on the wire. Both encode as JSON null. Its conditional law excludes `some none`.

| Codec | Wire semantics | JSON Schema |
|---|---|---|
| `Codec.int` | Signed, arbitrary-size integer. Lax mode also accepts integral scaled numbers such as `-24.0` and integer strings. | `integer` |
| `Codec.decimal` | Exact base-ten `Lean.JsonNumber`, preserving mantissa and exponent on JSON values. No binary floating point or string coercion. | `number` |
| `Codec.date` | Gregorian YYYY-MM-DD, years 0001 to 9999, with leap-year checks. | `string`, format `date` |
| `Codec.time` | Local HH:MM:SS. No leap seconds, offset or fractional seconds. | `string` with clock pattern |
| `Codec.dateTime` | UTC YYYY-MM-DDTHH:MM:SSZ, using the same calendar and clock checks. | format `date-time` and UTC pattern |
| `Codec.uuid` | Five hex groups (8-4-4-4-12), either case, original spelling retained. No version/variant restriction. | format `uuid` |
| `Codec.email` | ASCII local atoms (letters, digits, plus, underscore, hyphen) separated by dots, and at least two nonempty DNS labels. No network lookup. | format `email` |
| `Codec.enumString "red" ["blue"]` | Case-sensitive strings in a nonempty, deduplicated set. | `string` and `enum` |
| `Codec.stringMap c` | Object with arbitrary string keys, each value checked by `c`. Accumulates errors at the actual keys and propagates strict mode. | `object`, `additionalProperties` is the value schema |

JSON Schema format annotations do not replace the Lean predicates. Formatted strings
are subtypes carrying proofs. Dictionaries expose ascending, duplicate-free entries
through `.val`. Build them with `{}` or `StringMap.ofList`, where the last duplicate
key wins, and read them with `get?`, `keys`, `values` and `size`. Key order is validated with a linear number of adjacent comparisons.
If values are checked models, the dictionary round-trips when every value satisfies
its checks. `Windows.roundtrip` in `Examples/Advanced.lean` proves this for every
key, under the actual hypothesis `kv.2.a < kv.2.b`.

## Tagged unions

Use `derive_tagged` on a nonempty, nonrecursive inductive without parameters or
indices. Each constructor takes zero arguments or one payload with a
`LawfulDefaultCodec`. Group multiple fields in a model. For a model with
cross-field checks, use its proof-carrying `T.Checked` type as the payload.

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

`Event.idle` encodes as `{"kind":"idle"}` and `Event.retry 2` as
`{"kind":"retry","value":2}`. A sent message uses
`{"kind":"message.sent","value":{"body":"hello","level":3}}`.
With just `derive_tagged Event`, the discriminator is `"type"` and each tag
is the constructor name. Tags are case-sensitive and unique. The discriminator
cannot be `"value"`. Payloads require the `value` key even for an explicit
`null`. The union ignores extra keys, and payload models enforce their own
extra-key policies.

`Event.validateJson` and `Event.validate` report missing, non-string and
unknown tags at `kind`. Only the selected payload is validated. A bad priority
in a batch has a path such as `events[0].value.level`. Use
`Event.adapter.withStrict` to disable coercion throughout the payload.
`Event.jsonSchema` lists each tag as a `const` in a `oneOf` branch and names
the tag field in `discriminator.propertyName`.

`Event.fromJson_toJson` proves the Lean JSON instance round trip.
`Event.validate_dumpJsonValue` proves the structured validation round trip.
`Event.codec` has both strict and lax round-trip laws and composes with
`Option`, lists, models and other tagged unions.

## Every error, with a path and a code

Errors are plain data (`loc`, `code`, `msg`, `input`) and compare with `==`. `toString e` and `e.toJson`
show `loc`, `code` and `msg` only. The offending `input` is kept on each
`ErrorDetail` but printed only on request, with `e.render (withInput := true)` or
`e.toJson (withInput := true)`. Nested models and lists report precise locations such
as `members[1].age` or `tags[1]`, using aliased wire keys whenever aliases are configured.

Built-in codecs report built-in `ErrorCode` constructors, except that the
formatted strings report their format name as a `.custom` code. `Codec.refine`
reports `value_error` unless you pass a code. A `where` check cannot reuse a
built-in code name.

## Input limits and duplicate keys

Before parsing, JSON text is limited to 8 MiB of UTF-8, depth 128, 4,096 digits in
total across the integer and fractional parts of each number, and exponent
magnitude 400 by default. Override these with the second argument, as in
`T.validateJson s { limits := { maxDepth := 16 } }`. The
guard walks the string without building a list of characters. Quoted content
doesn't count toward the numeric or nesting limits. Built-in lax Nat and Int
coercions separately cap quoted integers at 4,096 digits (excluding the Int
minus sign). The bound applies even when passing an already-parsed JSON value.
It does not limit direct numeric Json values. Use strict mode to reject all
quoted integers.

By default Lean keeps the last occurrence of a repeated object key. To reject
duplicates, use `T.validateJson s { rejectDuplicateKeys := true }`.
`T.validateJsonChecked` takes the same options. `T.validateJsonWith` and
`T.validateJsonWithOptions` take the limits or options first for partial
application, as in `inputs.map (T.validateJsonWithOptions {})`.
This works inside arrays and nested objects, and treats escaped spellings of
the same key as duplicates. The first duplicate is reported at its key path.
The limit and parse-error responses never retain or echo the original text.

`ErrorDetail.loc` is the structured path. `renderPath` preserves simple names such
as `members[1].age`. Ambiguous keys use quotes, e.g. `map["a.b"][1]`. The
`ErrorDetail.pointer` accessor returns an RFC 6901 JSON Pointer independently
of the human display. `ErrorDetail.toJson` emits `loc` as an array of path segments alongside `code` and `msg`.

## Round-trip guarantees

| Path | What Lean proves |
|---|---|
| `User.validate u.dumpJsonValue` | Equals `.ok u` for every `u` of a lawful model. |
| `u.dumpVerified?` | If the result is `some s`, `User.validateVerified s` recovers the original lawful model. The proof uses the total printer and parser in [VerifiedJson](Leandantic/VerifiedJson.lean). |
| `User.validateJson u.dumpJson` | The runtime parser and renderer are partial. `Model.validateJsonWith_dumpJson_of` requires the limit scan to pass and the parser to return the encoded JSON value. |

The verified encoder checks that it can reproduce the exact `Lean.Json` value,
including the internal object tree. It returns `none` if reconstruction fails
or a key or string contains an unsupported control character. Object order
is unspecified. Ordinary `dumpJson` uses sorted keys and preserves decimal
scale. For example, `-12.00` retains both fractional digits. Large scales
can use exponent notation. The output can still exceed configured input
limits.

The compact grammar covers null, booleans, arrays, objects, signed integers,
all exact `Lean.JsonNumber` values and Unicode strings from U+0020 plus
`\n`, `\r` and `\t`. For example, `-1.20` prints as `-120e-2`, preserving the
mantissa and scale. The parser accepts fixed-point decimals too. It excludes
negative zero, positive or zero exponents and mixed decimal/exponent
notation. For general
JSON syntax, including whitespace and `\uXXXX` escapes, use `validateJson`.
The verified parser skips the standard input limits and duplicate-key policy.
Use the bounded standard path for untrusted input.

For conditional models use `Model.validateVerified_dumpVerified_of_valid`
with a value-level round-trip proof. A successful dump alone does not certify
cross-field checks. [Executable examples](Tests/Certified.lean) cover both
kinds of models and top-level adapters.

### Trusted boundary

The Lean kernel checks the round-trip and specification theorems above. The
following parts remain runtime behavior covered by tests and mutation audits
rather than end-to-end string theorems:

- Standard string path (`validateJson`, `dumpJson`): `Lean.Json.parse` and
  `JsonOutput.render` are partial functions; `Model.validateJsonWith_dumpJson_of`
  takes successful `JsonLimits.scan` and `Lean.Json.parse` reconstruction as
  explicit hypotheses.
- Pre-parse guards (`JsonLimits.scan`) and duplicate-key rejection
  (`JsonInputOptions.parse` with `rejectDuplicateKeys := true`).
- General JSON syntax outside the `VerifiedJson` grammar (unquoted whitespace,
  `\uXXXX` escapes, positive or zero exponents, and raw control characters),
  plus input-size and duplicate-key policies skipped by `validateVerified`.
- JSON Schema Draft 2020-12 projection (`jsonSchema`): describes canonical wire
  types and structural keywords, while lax coercions, arbitrary `Codec.refine`
  predicates, and cross-field `where` checks are enforced by the Lean validator.
- Lean compiler, runtime, and standard library primitives (`String`, UTF-8
  encoding, and `Std.TreeMap`).

## JSON Schema and custom codecs

`User.jsonSchema` returns a Draft 2020-12 JSON value. `User.jsonSchemaString`
renders it for display. The schema includes aliases, required fields,
defaults, nested models, collections, bounds and the extra-key policy.
Runtime coercions, arbitrary `Codec.refine` predicates and cross-field checks
remain part of the Lean validator. JSON Schema `integer` also admits `24.0`,
which strict mode rejects.

Use `TypeAdapter.ofType` for a scalar or collection, as in the Lake example
below. Adjust it with `withTitle`, `withStrict` and `withInput`, and render its
schema with `jsonSchemaString`. In generic code, `TypeAdapter.fromDefault α` is
lawful given `LawfulDefaultCodec α`. For hand-written structures see [User](Examples/User.lean) and
[Team](Examples/Team.lean). Low-level `fieldD` trusts its default.
`fieldDValidated` checks the default on omission.

## Use a local checkout from Lake

Place the checkout beside the consumer project as `../lean-leandantic`. Use the
same `lean-toolchain` file in both projects. In the consumer's
`lakefile.toml`, set the dependency path as shown below.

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

Save the following code as `Consumer.lean`.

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

Run `lake build` from the consumer project. Importing `Leandantic` does not
import the upstream demo, examples, or tests. The library is not published on
Reservoir; depend on it by Git URL or local path.

## Build and test

Run `bash scripts/check.sh` with the Lean version in `lean-toolchain`, Bash
and Python 3. It builds the library and examples, runs the tests, checks
README examples and output blocks, and builds a separate Lake consumer.
The pinned Nix environment also checks Nix formatting and runs leankeel.
CI runs `nix develop -c make check`, `nix build` and `nix develop -c make audit`.
Run `nix run` for the demo. Use `nix develop -c make audit` locally to run the
leanassay mutation checks against decimal conversion, format validators and
JSON number rendering.

```sh
lake build
lake test
lake exe leandantic-demo
lake env lean ReadmeDemo.lean
```

Inspired by [clojure-clantic](https://github.com/conao3/clojure-clantic) and Pydantic.
