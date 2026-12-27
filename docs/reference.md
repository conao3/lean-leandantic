# leandantic Reference

## Model Declarations

Enable `model` with `open scoped Leandantic.Syntax` or use `leandantic_model` directly:

- **Bounds**: Inclusive constant expressions (`ge`, `le` on `Nat`/`Int`; `minLength`, `maxLength` on `String`/`List`, counting Unicode scalar values). Outside the DSL use `Codec.natRange`, `Codec.intRange`, `Codec.lengthRange`, `Codec.itemsRange`.
- **Aliases**: `as "wire_key"` sets the key for input, output, error paths, and JSON Schema. Duplicate wire keys, contradictory bounds, and out-of-range defaults fail at compile time.
- **Defaults & `Option`**: Use `:= none` to allow omission of a nullable field; `Option` alone accepts JSON `null` while still requiring the key. Defaults are validated in the selected mode.
- **Strict mode**: `strict := true` disables coercions recursively (by default, `Nat`/`Int` accept `"24"` and `24.0`, and `Bool` accepts `"true"`/`"false"`). Strict integers require a JSON number with stored exponent zero.
- **Extra keys**: `extra := .forbid` reports unknown keys alongside field errors; default `.ignore` drops them. Nested models keep their own policy.
- **Cross-field `where`**: `where "code" at field` attaches the error to that field's wire key; omit `at field` to attach to the model. Use `T.validateJsonChecked` / `T.validateChecked` / `T.validateVerifiedChecked` to obtain `Except ValidationError T.Checked` carrying the proof.
- **Deriving**: `(derive := true)` derives `Repr` and `BEq`, or pass `(derive := [Repr, DecidableEq])`.

## Built-in Codecs & Dictionaries

`DefaultCodec` covers `String`, `Bool`, `Nat`, `Int`, `Lean.JsonNumber`, models, `List`, `Option`, and `StringMap`.

| Codec | Wire semantics | JSON Schema |
|---|---|---|
| `Codec.int` | Signed arbitrary-size integer; lax mode accepts integral scaled numbers (`-24.0`) and integer strings. | `integer` |
| `Codec.decimal` | Exact base-10 `Lean.JsonNumber` preserving mantissa and exponent (no float or string coercion). | `number` |
| `Codec.date` | Gregorian `YYYY-MM-DD` (years `0001` to `9999`, leap-year checked). | `string`, format `date` |
| `Codec.time` | Local `HH:MM:SS` (no leap seconds, offset, or fractional seconds). | `string` + clock pattern |
| `Codec.dateTime` | UTC `YYYY-MM-DDTHH:MM:SSZ`. | format `date-time` + UTC pattern |
| `Codec.uuid` | Five hex groups (`8-4-4-4-12`), original case preserved. | format `uuid` |
| `Codec.email` | ASCII local atoms separated by dots and at least two nonempty DNS labels (no network lookup). | format `email` |
| `Codec.enumString "red" ["blue"]` | Case-sensitive nonempty deduplicated set. | `string` + `enum` |
| `Codec.stringMap c` | Object with arbitrary string keys, ascending duplicate-free `.val` (`StringMap.ofList`, `get?`, `keys`, `values`, `size`). | `object` + `additionalProperties` |

## Tagged Unions (`derive_tagged`)

`derive_tagged` supports nonempty, nonrecursive inductives without parameters or indices (zero arguments or one `LawfulDefaultCodec` payload per constructor). Default discriminator is `"type"` (cannot be `"value"`) and constructor names as tags. Generates `validateJson`, `validate`, `adapter.withStrict`, `jsonSchema` (`oneOf` + `discriminator.propertyName`), `fromJson_toJson`, `validate_dumpJsonValue`, and lawful `codec`.

## Structured Errors, Input Limits & Duplicate Keys

- `ErrorDetail` holds `loc`, `code`, `msg`, and `input`. `toString e` / `e.toJson` omit `input` unless `withInput := true`. `ErrorDetail.pointer` returns an RFC 6901 JSON Pointer; `renderPath` formats paths like `members[1].age` or `map["a.b"][1]`.
- Pre-parse limits default to 8 MiB UTF-8, depth 128, 4,096 total digits per number, and exponent magnitude 400 (override via `T.validateJson s { limits := { maxDepth := 16 } }`).
- Pass `{ rejectDuplicateKeys := true }` to reject repeated object keys (including escaped equivalents). Use `T.validateJsonWith` / `T.validateJsonWithOptions` for partial application.

## Round-Trip Guarantees & Trusted Boundary

| Path | What Lean proves |
|---|---|
| `User.validate u.dumpJsonValue` | Equals `.ok u` for every `u` of a lawful model. |
| `u.dumpVerified?` | When `some s`, `User.validateVerified s = .ok u` via the total printer/parser in [VerifiedJson](../Leandantic/VerifiedJson.lean). |
| `User.validateJson u.dumpJson` | `Model.validateJsonWith_dumpJson_of` given successful `JsonLimits.scan` and `Lean.Json.parse` reconstruction. |

`VerifiedJson` covers null, booleans, arrays, objects, signed integers, exact `Lean.JsonNumber`, and Unicode strings from U+0020 plus `\n`, `\r`, `\t`, skipping standard input limits and duplicate-key policies (use `validateJson` for untrusted input).

Trusted boundary (covered by tests and `leanassay` mutation audits): partial `Lean.Json.parse` and `JsonOutput.render`, pre-parse `JsonLimits.scan` and duplicate-key rejection, general JSON syntax outside `VerifiedJson`, JSON Schema Draft 2020-12 projection (`jsonSchema` / `jsonSchemaString`), and Lean runtime primitives.

## JSON Schema & `TypeAdapter`

`User.jsonSchema` and `User.jsonSchemaString` emit Draft 2020-12 JSON Schema (including aliases, required fields, defaults, nested models, bounds, and extra-key policy). Use `TypeAdapter.ofType` for scalars/collections with `.withTitle`, `.withStrict`, `.withInput`, and `.jsonSchemaString`. See [Examples/User.lean](../Examples/User.lean), [Examples/Team.lean](../Examples/Team.lean), [Examples/Advanced.lean](../Examples/Advanced.lean), and [Tests/Certified.lean](../Tests/Certified.lean).
