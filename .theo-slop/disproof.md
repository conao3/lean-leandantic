# Stage 2 independent disproof

Reviewed `a14ff8d39c5d7a9c716ccdcfbf55b0f5cfd6089a` against `49a685f67dd5a87d7569fc9795253b0887126d54`.

**4 survived, 3 disproved, 1 vetoed.** The five audit entries account for three survivors and two rejections. The two runtime proposals and one CI shortcut are counted separately. No workflow lock update is needed.

## S1 (survived) Redundant email guard

`Leandantic/Formats.lean:126-135`

Each Unicode scalar occupies 1 to 4 UTF-8 bytes. Summing gives length <= utf8ByteSize <= 254 after the early return. No multibyte counterexample exists. Only the later whole-string conjunct is redundant. Preserve the early 5..254 byte guard, 64-character local part, 63-character labels and all syntax checks. Codec.email uses the predicate in its subtype and Examples/Advanced.lean:151 uses the codec. Retain the 4/5, 254/255, Unicode and large delimiter tests at Tests/Formats.lean:83-102. No speed claim.

## S2 (disproved) Standalone integer predicate refactor

`Leandantic/Codec.lean:76-99`

The bounds agree, but the classifier uses hasMinus again to skip the sign. Reusing canCoerceInteger alone still needs sign handling. Neither public function is dead. Codec.nat (Codec.lean:220) and Codec.int (Formats.lean:18) distinguish tooManyDigits from invalidLargeInput, both redacted (Tests/Formats.lean:157-173). The cap is 4096 bytes, plus one only for a signed leading minus. No behavioral fix or isolated gain justifies separate churn.

## T1 (survived) ProfileWire schema assertion

`Tests/Formats.lean:107-111`

The JSON object {"additionalProperties":false} passes the substring check despite missing all six properties and reversing the default ignore policy (DSL.lean:309,442 and JsonSchema.lean:34-35). Even a nested map can supply that key. Examples/Advanced.lean:136-145 checks instance availability. Self-equality exercises reflexivity but accepts constant true. Preserve defaults, Repr and reflexivity, distinguish offset 0 from -1 and compare the full schema structurally, including required name and timestamp and top-level additionalProperties true.

## T2 (disproved) Missing whitespace coverage

`Tests/JsonInput.lean:9-13`

The label overstates this fixture. Two quotes and a three-byte scalar test 5 versus 4 bytes and redaction. But Tests/Adapter.lean:35-42 requires json_too_large for " [] " at 2 bytes. Trimming would admit the empty list. TypeAdapter.lean:46-47 and Model.lean:83-92 both use JsonInputOptions.parse, which checks raw bytes via JsonInput.lean:10-13,104-109 and Limits.lean:35-37. The suite already detects the proposed scanner regression. Keep both tests.

## T3 (survived) False acceptance of shared parser errors

`Tests/JsonInput.lean:33-36`

The unique parser reuses Lean token parsers (JsonInput.lean:29-30). Shared errors are possible. Substituting "[" makes both parsers fail and the comparison succeed because both options are none. Require two successful parses with equal compressed values for all seven valid inputs. Keep the mixed parity check at lines 50-60, where joint failure with jsonInvalid is intentional.

## 10WH1 (vetoed) Hash set for extra keys

`Leandantic/Model.lean:40-48`

Both strict and lax forbid paths depend on ordered errors (Tests/Models.lean:45-52). The public Model.checkExtraKeys.eq_1 explicitly exposes List.contains (api-surface.before.txt:731). A direct replacement changes its proposition and can break downstream rewrites. Model.lean:122-125,301-308 unfolds the implementation and Conditional.lean:156 consumes checkExtraKeys_ofList. Matching 4096 errors on the wide case cannot establish proof compatibility. Veto the proposed replacement.

## 10WH2 (survived) Slice scan for oversized quoted integers

`Leandantic/Codec.lean:93-99`

Limit the change to oversized classification. After the byte gate, skipping one signed ASCII minus leaves more than 4096 bytes, so the slice cannot be empty. Char.isDigit over the remaining scalars gives the same answer as the list test. Keep unsigned minus invalid, preserve both error outcomes and retain isAsciiDigitList for asciiNat? and asciiInt?. Preserve signatures and defaults. This gain concerns classification alone.

## CI1 (disproved) Direct test binary

`scripts/check.sh:17-22`

Makefile builds the driver before --built. The median saving across five warm pairs is 0.133309 s, negligible beside the 36.795 s local build. No hosted job gain is established. Keep lake test, the isolated flake.nix check and the fresh consumer. The mutation job has a separate package. No measured cache benefit or workflow change.

## Verification

- Lean 4.35.0, lake test, 236 passed and 0 failed. No production defect confirmed.
- All 1371 distinct inventory names protected, including generated declarations. Preserve the import boundary and scripts/consumer/Consumer.lean. No source or consumer edits.
- Victim-Sleep Veto applied. No sleep candidates in tracked library, tests or scripts. No victim delay, test or job removal.
- Lean probes confirmed the T1 counterexample and unequal offset variant, T2 redacted six-byte rejection at five bytes, and T3 joint rejection with equality true. All seven valid inputs parsed successfully in both modes.
- 192 classifier comparisons passed for both sign modes, lengths 0 and 4094 through 4098 of repeated 7, prefixes empty/minus/double minus/plus and suffixes empty/x/Japanese day character/fullwidth nine.

Native Lean 4.35.0 with leanc -O3. Repeated 10wh.md with 20 alternating AB/BA pairs starting AB per case. A is original. Report post-build ratios A/B, median and ascending rank 6 (one-sided 95% lower bound assuming independent pairs). Small case uses one extra key. Both digit inputs start with minus and one million sevens. No end-to-end claim.

| Input | Median | Lower bound |
| --- | ---: | ---: |
| Final 7 | 1.8015x | 1.6883x |
| 512 keys, 4608 entries | 35.1995x | 33.2895x |
| 3 keys, 4 entries | 0.6469x | 0.5789x |
| Final x | 1.8091x | 1.7266x |

The small case is sensitive to timer overhead. The earlier run during compilation also cleared the threshold for both digit cases (lower bounds 2.2410x and 1.8024x). The JSON records all post-build pairs in nanoseconds under Bench, Small, x and 7.
