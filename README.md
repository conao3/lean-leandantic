# Leandantic

**Pydantic-style data validation for Lean 4, where the validation rules are theorems.**

Declare a model once: names, aliases, codecs, constraints, defaults, strict/extra policies,
and cross-field checks — each written once.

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

leandantic_model Booking (strict := true, extra := .forbid) where
  checkIn  as "check_in"  : Codec.nat
  checkOut as "check_out" : Codec.nat
  guests                  : Codec.nat.atLeast 1
  where "invalid_range" : (fun b => b.checkIn < b.checkOut) =>
    "check_out must be after check_in"

#eval (User.validateJson "{\"name\": \"Alice\", \"age\": \"24\", \"role\": \"x\"}").map User.dumpJson
-- ok: {"admin":false,"age":24,"name":"Alice"}

#eval IO.println (User.validateJson "{\"name\": 42, \"age\": 17}" |>.map User.dumpJson)
-- 2 validation errors for User (name: string_type, age: greater_than_equal)

#eval Booking.validateJson "{\"check_in\": 10, \"check_out\": 15, \"guests\": 2}" |>.map Booking.dumpJson
-- ok: {"check_in":10,"check_out":15,"guests":2}

#eval Booking.jsonSchemaString

-- Proofs, not runtime hopes:
example (u : User) : 18 ≤ u.age.val := u.age.property
example (u : User) : User.validate u.dumpJsonValue = .ok u := User.validate_dumpJsonValue u
example (t : Team) : ∀ m ∈ t.members, 18 ≤ m.age.val := fun m _ => m.age.property
example (b : Booking) (h : b.checkIn < b.checkOut) :
    Booking.validate b.dumpJsonValue = .ok b := by
  apply Booking.validate_dumpJsonValue_of_valid b
  intro p
  simp [Booking.checks, ModelCheck.all, ModelCheck.and, ModelCheck.ofPred, ModelCheck.empty, h]
```

`leandantic_model` generates the `structure`, its `ObjCodec` schema, the `Model` and
(when there are no unrefined runtime cross-field checks) *proved* `LawfulModel` instances,
`T.validate` / `T.validateJson` / `T.validateJsonWith` / `T.dumpJsonValue` / `T.dumpJson` /
`T.jsonSchema` / `T.jsonSchemaString`, and the model's theorems. Each field line is
`name [as "wire_key"] : codec [:= default]`; the field type is read off the codec or given by shorthand, and
type-checked literals can also initialize a refined field (for example, `count : Codec.nat.atLeast 1 := 1`). Bounds compose in either order: `(Codec.nat.atLeast 1).atMost 65535` and `(Codec.string.maxLength 30).minLength 1` preserve both bounds, in the schema and as nested subtype proofs. Other constraints are `Subtype`s (`u.age.property : 18 ≤ u.age.val`). It works inside namespaces.
This block is compiled as `ReadmeDemo.lean` (`lake env lean ReadmeDemo.lean`); more in
`Examples/DSL.lean` and `Examples/Advanced.lean`.

## Aliases, strict mode, extra fields, and cross-field validation

### Types, wire formats and dictionaries

```lean
leandantic_model Window (derive := true) where
  a : Nat
  b : Nat
  where "window_order" : (fun w => w.a < w.b) => "a must be less than b"

leandantic_model Timetable (strict := true) where
  windows : StringMap Window
  tags : List (Option String) := []

#eval Window.validateJson "{\"a\":1,\"b\":2}"
#eval (Timetable.validateJson "{\"windows\":{\"朝\":{\"a\":8,\"b\":9}}}").map Timetable.dumpJson
```

The shorthand takes Lean types with a `DefaultCodec` instance: `String`, `Bool`,
`Nat`, `Int`, `Lean.JsonNumber`, existing models, and recursive `List`, `Option`
and `StringMap` compositions. Explicit codecs still work for aliases, bounds and
custom formats. Opt into `(derive := true)` for `Repr` and `BEq` when the fields
support them. `Option (Option α)` cannot distinguish `none` from `some none` on
the wire: both encode as JSON null. Its conditional law excludes `some none`.

| Codec | Wire semantics | JSON Schema |
|---|---|---|
| `Codec.int` | Signed, arbitrary-size integer number with stored exponent zero; lax mode also accepts integer strings. | `integer` |
| `Codec.decimal` | Exact base-ten `Lean.JsonNumber`, preserving mantissa and exponent on JSON values. No binary floating point or string coercion. | `number` |
| `Codec.date` | Gregorian YYYY-MM-DD, years 0001–9999, with leap-year checks. | `string`, format `date` |
| `Codec.time` | Local HH:MM:SS; no leap seconds, offset or fractional seconds. | `string` with clock pattern |
| `Codec.dateTime` | UTC YYYY-MM-DDTHH:MM:SSZ, using the same calendar and clock checks. | format `date-time` and UTC pattern |
| `Codec.uuid` | Five hex groups (8-4-4-4-12), either case, original spelling retained; no version/variant restriction. | format `uuid` |
| `Codec.email` | ASCII local atoms (letters, digits, plus, underscore, hyphen) separated by dots, and at least two nonempty DNS labels. No network lookup. | format `email` |
| `Codec.enumString "red" ["blue"]` | Case-sensitive strings in a nonempty, deduplicated set. | `string` and `enum` |
| `Codec.stringMap c` | Object with arbitrary string keys, each value checked by `c`; accumulates errors at the actual keys and propagates strict mode. | `object`, `additionalProperties` is the value schema |

JSON Schema format annotations do not replace the Lean predicates. Formatted strings
are subtypes carrying proofs. Dictionaries expose ascending, duplicate-free entries
through `.val`; key order is validated with a linear number of adjacent comparisons.
If values are checked models, the dictionary round-trips when every value satisfies
its checks. `Windows.roundtrip` in `Examples/Advanced.lean` proves this for every
key, under the actual hypothesis `kv.2.a < kv.2.b`.

### Field aliases (`as "wire_key"`)

Use `fieldName as "wire_key"` on any field in `leandantic_model`:
- Input decoding reads `"wire_key"` (the Lean field name is not accepted unless it equals the alias).
- `dumpJsonValue` / `dumpJson` emits `"wire_key"`.
- Validation error paths (`loc`) report `"wire_key"`.
- Generated JSON Schema uses `"wire_key"` in `properties` and `required`.
- Duplicate wire keys (including alias-to-field collisions) are rejected at compile time during
  macro expansion.

### Opt-in strict mode (`strict := true`)

Default models preserve Pydantic-style coercion (`"24"` and `24.0` decode as `Nat`, `"true"` / `"false"`
decode as `Bool`). Adding `(strict := true)` wraps every field codec with `Codec.strict`, which
uses `Codec.decodeStrict`:
- `Codec.nat.strict` accepts only JSON integers with exponent `0` (rejecting `"24"` and `24.0` with `nat_type`).
- `Codec.bool.strict` accepts only JSON booleans (rejecting `"true"` / `"false"` with `bool_type`).
- `Codec.list`, `Codec.option`, `Codec.refine`, and `Codec.model` propagate strictness, and
  `Codec.LawfulStrict` ensures strict models remain `LawfulModel`.

### Extra-field policy (`extra := .ignore` | `.forbid`)

Default models use `extra := .ignore` (unknown keys are ignored on validation and stripped on dump,
backed by `T.validate_ignores_unknown`). Setting `(extra := .forbid)` rejects any unknown key with
`ErrorCode.extraForbidden` (`"extra_forbidden"`) at the unknown key's path, aggregated alongside
field errors, and generates `T.validate_rejects_unknown`.

### Cross-field validation (`where "code" : pred => "message"`)

Add one or more `where` lines to `leandantic_model` (or compose reusable `ModelCheck α` values via
`ObjCodec.withCheck` / `ModelCheck.and` / `ModelCheck.all`). Because a runtime cross-field predicate
is not part of the generated structure's type, Leandantic keeps the proof boundary explicit:
- **Soundness**: `T.validate_checks_ok` proves that every accepted value passes all checks
  (e.g., `Booking.validate_range : Booking.validate j = .ok b → b.checkIn < b.checkOut`).
- **Conditional round-trip**: `T.validate_dumpJsonValue_of_valid` proves that any value `a : T`
  satisfying `T.checks.Passes a` round-trips on `Lean.Json`.
- Checked models nest inside lists, options and string-key maps, including in strict outer models. The generated `T.Valid` predicate composes the field and cross-field validity conditions; `Schedule.roundtrip` in `Examples/Advanced.lean` proves the result from the actual ordering of every nested booking.
- No false unconditional `LawfulModel` instance is generated when runtime cross-field checks exist.

### Defaults and targeted cross-field checks

A DSL default remains a Lean structure default. When its JSON key is omitted,
the codec validates the default's encoding in the selected mode. An invalid
nested default is reported at the same wire path as invalid supplied data.
Low-level fieldD retains its original trusted-default behavior; use
fieldDValidated to opt into checking there.

Write where "bad_order" at endTime : (fun x => x.startTime < x.endTime) =>
"end must be after start" to attach a check to a previously declared Lean
field. The error points to that field's JSON alias, also when nested in an
array or dictionary. Without at, the path points to the model itself.

### Top-level values and collections

TypeAdapter.ofType (List (Option Nat)) validates arrays directly, without
artificial wrapper models. Construct a TypeAdapter with a custom codec to set
its title, strictness and JSON input options. See Examples/Advanced.lean for the
checked model array adapter and verified text round-trip. The standard parser
accepts full Lean JSON; validateVerified explicitly switches to the compact,
proved subset, without the standard parser's input options.

## JSON Schema generation

Every `Model` automatically provides `T.jsonSchema : Lean.Json` and `T.jsonSchemaString : String`
(Draft 2020-12, `"$schema": "https://json-schema.org/draft/2020-12/schema"`), derived from the
same declaration:
- Object `title`, `type: "object"`, `properties` (using wire aliases), `required` (excluding
  defaulted fields), and `additionalProperties` (`false` for `extra := .forbid`, `true` for `.ignore`).
- Default values emitted as `"default"` on defaulted fields.
- Nested models (`Codec.model`), arrays (`Codec.list` → `items`), and optional fields (`Codec.option` → `anyOf: [inner, {"type": "null"}]`).
- Numeric bounds (`minimum`, `maximum`) and string bounds (`minLength`, `maxLength`).

**Schema limitations**: JSON Schema is a best-effort structural description of the model. Arbitrary
Lean `Codec.refine` predicates (beyond the built-in bounds), runtime cross-field `where` /
`ModelCheck` predicates, and default-mode string-to-nat / string-to-bool coercions are not
expressible as standard JSON Schema keywords; Leandantic remains the source of truth at validation time.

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
derive_leandantic User   -- User.validate, User.validateJson, u.dumpJsonValue, u.dumpJson, User.jsonSchema
```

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
`e.toJson (withInput := true)`. Nested models and lists report precise locations such
as `members[1].age` or `tags[1]`, using aliased wire keys whenever aliases are configured.

## Untrusted input: limits, duplicate keys, and error display

Before parsing, JSON text is limited to 8 MiB of UTF-8, depth 128, 4,096 mantissa
digits per number (both integer and fractional parts), and exponent magnitude 400
by default. Override these with T.validateJsonWith and a JsonLimits record. The
guard walks the string without building a list of characters. Quoted content
doesn't count toward the numeric or nesting limits.

By default Lean keeps the last occurrence of a repeated object key. To reject
duplicates, use T.validateJsonWithOptions { rejectDuplicateKeys := true }.
This works inside arrays and nested objects, and treats escaped spellings of
the same key as duplicates. The first duplicate is reported at its key path.
The limit and parse-error responses never retain or echo the original text.

ErrorDetail.loc is the structured path. renderPath preserves simple names such
as members[1].age; ambiguous keys use quotes, e.g. map["a.b"][1]. The
ErrorDetail.pointer accessor returns an RFC 6901 JSON Pointer independently
of the human display. ErrorDetail.toJson keeps its existing field structure.

## Proofs and string-level round-trip boundary

Because a model is ordinary Lean data, its guarantees are proved theorems (zero `sorry`, zero
custom axioms, zero `native_decide`; `#print axioms` reports only `propext`, `Classical.choice`,
and `Quot.sound` — see `Verify.lean`):

1. **Unconditional `Lean.Json` value laws** (`LawfulModel`):
   - `Model.validate_dumpJsonValue`: `Model.validate (Model.dumpJsonValue a) = .ok a`
   - `Model.validate_insert_unknown` (when `extra = .ignore`) and `Model.validate_rejects_unknown` (when `extra = .forbid`)
2. **Cross-field models** (`ModelCheck` / `where`):
   - Soundness (`T.validate_checks_ok`) and conditional `Lean.Json` round-trip (`T.validate_dumpJsonValue_of_valid`)
3. **String-level round-trip — explicit boundary**:
   - `Lean.Json.parse` (`Lean.Json.Parser.anyCore`) and `Lean.Json.compress` (`Lean.Json.render`)
     are `partial` in Lean 4.35.0, so the kernel cannot unfold them without adding an axiom.
   - For the standard `Lean.Json` path, `Model.validateJsonWith_dumpJson_of` proves the exact
     bridge under explicit hypotheses `lim.scan (dumpJson a) = none` and
     `Json.parse (dumpJson a) = .ok (dumpJsonValue a)`.
   - For an end-to-end string-level proof with **no new axioms** (only Lean's standard axioms
     `propext`, `Classical.choice`, and `Quot.sound`), `Leandantic.VerifiedJson` provides a
     total printer (`VerifiedJson.print`) and total parser (`VerifiedJson.parse` /
     `VerifiedJson.validateVerified`) over the `VJson` subset (`null`, `Bool`, `Nat`, strings over
     Unicode scalar values from U+0020 (including Japanese and emoji) plus `\n`, `\r`, `\t` with JSON escaping, arrays, and objects):
     - `VerifiedJson.parse_print : v.Supported → parse (print v) = some v`
     - `VerifiedJson.validateVerified_of_dumpJsonValue : v.Supported → v.toJson = dumpJsonValue a → validateVerified (print v) = .ok a`
     - Instantiated end-to-end on `Person` in `Examples/Advanced.lean` (`Person.validateVerified_roundtrip`).
     - Distinction between supported printer subset and parser guarantees: the round-trip theorem
       covers every `VJson` satisfying `v.Supported`; the parser itself rejects malformed JSON such
       as leading-zero numbers (`01`, `{"x":01}`) and unescaped control characters (`< 0x20`) in
       both string values and object keys, while remaining restricted to compact JSON over the
       `VJson` fragment.

## What's in the box

| Piece | What it does |
|---|---|
| `Codec.string`, `Codec.nat`, `Codec.bool`, `Codec.strict` | primitives with default coercion and opt-in strict decoding |
| `.atLeast`, `.atMost`, `.minLength`, `.maxLength`, `Codec.refine` | subtype constraints with JSON Schema metadata |
| `Codec.list`, `Codec.option`, `Codec.model T` | lists (indexed errors), optional values, nested models |
| `field`, `fieldD`, `optField`, `ObjCodec.forbidExtra`, `ModelCheck`, `ObjCodec.withCheck` | object schemas, extra policies, and reusable cross-field checks |
| `leandantic_model` | one-declaration DSL with aliases, `strict`, `extra`, `where` checks, and compile-time key collision checking |
| `JsonSchema`, `Model.jsonSchema`, `Model.jsonSchemaString` | Draft 2020-12 JSON Schema generation from model declarations |
| `VerifiedJson` | total string printer/parser and round-trip theorems (no new axioms) for the supported JSON subset |
| `JsonLimits`, `validateJsonWith`, `Validated` | pre-parse input limits and error-accumulating applicative |

See `Examples/User.lean`, `Examples/Team.lean`, `Examples/DSL.lean`, and `Examples/Advanced.lean`.

## Build and test

Lean 4 `v4.35.0`, no dependencies beyond Lean core (`Lean.Json`).

```sh
lake build                      # library, examples, demo
lake test                       # executable test suite (132 checks, including the original 106)
lake exe leandantic-demo        # runnable demo
lake env lean Verify.lean       # axiom audit and compile-time alias collision check
lake env lean ReadmeDemo.lean   # verify README example block
```

## Scope and limitations

- `Model.validateJson (Model.dumpJson a)` uses Lean's `partial` `Lean.Json.parse` and
  `Lean.Json.compress`; its theorem (`Model.validateJsonWith_dumpJson_of`) explicitly states the
  parser and limit hypotheses rather than adding an axiom.
- `Leandantic.VerifiedJson` proves an unconditional string round-trip with no new axioms
  (only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`), restricted
  to `VJson` values with `SafeString` keys/strings (Unicode scalar values from U+0020 plus `\n`, `\r`, `\t`),
  non-negative integers, booleans, `null`, arrays, and objects (alternative Unicode escape spellings such as `\uXXXX`, negative/floating
  numbers, and arbitrary whitespace are handled by `Lean.Json.parse` at runtime).
- `Lawful` codecs require the dumped form to be accepted again; lossy custom codecs work at runtime
  but fall outside the round-trip theorems.
- JSON Schema generation covers structural types, aliases, required/defaulted fields, `additionalProperties`,
  and built-in numeric/string bounds; arbitrary `Codec.refine` and cross-field `where` predicates are
  not encoded in JSON Schema.
- Unknown-key theorems assume a well-formed object map (`kvs.WF`), which `Json.parse` produces.
- Dumped objects use `Lean.Json`'s key order (sorted), not field declaration order.
- Models are declared with `leandantic_model` or hand-written combinators + `derive_leandantic`;
  there is no `deriving` handler.

Inspired by [clojure-clantic](https://github.com/conao3/clojure-clantic) and Pydantic.
