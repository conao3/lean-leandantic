# Stage 1 evidence

Base `49a685f67dd5a87d7569fc9795253b0887126d54`. Five observations await independent review. No confirmed runtime correctness defect or whole test safe to purge emerged from the scan.

| ID | Evidence | Stage 2 check |
| --- | --- | --- |
| S1 | The email byte cap implies the later character cap. | Prove the implication and preserve the early guard. |
| S2 | The integer classifier repeats the exported byte predicate. | Check unsigned and signed boundaries, preserving error classification. |
| T1 | ProfileWire checks self-equality and one schema substring. | Try a different record and an incomplete schema. |
| T2 | The byte-limit fixture contains no whitespace. | Add one space at the five-byte boundary. |
| T3 | The valid parser corpus allows two failures to compare equal. | Require two successes for every valid fixture. |

See `audit.json` for source locations and falsification steps. The test findings concern individual assertions. Keep the surrounding defaults, coercion, redaction and parity coverage. The sleep search found no delay calls in library or test code. Victim processes are excluded from removal consideration.

The API inventory covers the public import. Runtime counts come from the native Stats harness across all 12 sections, excluding compile-time proofs and diagnostic checks. See `baseline.json`, `ci-wins.md` and `10wh.md` for independent measurements.
