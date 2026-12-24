# Leandantic development

Use the Lean version in `lean-toolchain`. The root Lake package has no external
dependencies. Keep the public import `Leandantic` independent of the examples,
tests, demo, and mutation tools.

## Guarantees and boundaries

- `Leandantic/Codec.lean` defines typed field decoders and their round-trip laws.
  The lax natural-number decoder uses `decimalNat?` for scaled nonnegative
  JSON numbers, and the integer decoder uses `decimalInt?` for signed ones.
  Their output must agree with the exact mathematical value.
  Preserve the zero and bit-length guards so a large scale on a small
  mantissa does not force a huge power of ten.
- `Leandantic/DSL.lean` generates structures and validators in Lean.
  `Leandantic/Derive.lean` generates the per-type API shared with hand-written
  models. `validateChecked` carries proofs for the declared cross-field
  predicates, and `T.checkedCodec` keeps them in parent models. Name every
  generated instance under `T`, because automatic names can collide across modules.
  Hand-built values need to satisfy these predicates for the conditional
  round-trip results. No external code generator or checked-in generated
  bindings are required.
- `Model`, `Conditional` and `TypeAdapter` operate on parsed JSON. For the
  general text path, input limits and successful parsing back to the encoded
  JSON are assumptions. `VerifiedJson` proves round trips for a compact
  subset. In `Certified`, a successful `dumpVerified?` supplies the required
  representation. Keep malformed input, duplicate keys, limits, formatting
  and schema projections covered by runtime tests.
- `scripts/Audit.lean` checks transitive axiom dependencies by module.
  `Verify.lean` additionally checks named theorems and generated examples.
  The six leankeel rules cover library sources, examples and tests.
- The separate `audit/` package mutates first-order validators and formatters:
  `Codec.decimalNat?` and `Codec.decimalInt?` (exact conversion and invariance
  under trailing zeros, connected to the decoders by
  `Codec.nat_decode_decimal_iff` and `Codec.int_decode_decimal_iff`),
  `Codec.Format.date`, `Codec.Format.time`, `Codec.Format.dateTime`, and
  `Codec.Format.uuid` (checked against independent arithmetic and structural
  specifications), and `JsonOutput.number` (checked for exact mantissa and
  exponent preservation, fixed-point versus exponent boundaries, and default
  `JsonLimits.scan` safety). Model generation, arbitrary user predicates,
  proof-carrying values and recursive JSON trees require model-specific
  fixtures and are checked by Lean proofs and integration tests. Do not count
  them as mutation coverage.

## Checks

- `nix develop -c make check` runs formatting, warning-free compilation,
  leankeel, `lake test`, axiom checks, README examples and a fresh local
  consumer. Run `nix build` for the isolated package and `nix run` for the demo.
- Without Nix, `bash scripts/check.sh` needs Lean, Lake, Python 3 and Bash.
  It skips formatting and leankeel.
- Run `nix develop -c make audit` after changing Lean functions or theorems.
  Keep leanassay and its dependencies pinned in the separate audit package.
  Add mutation checks for new executable properties and inspect the verdicts.
