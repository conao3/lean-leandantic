# CI execution time

One measured opportunity in the check job of `.github/workflows/ci.yml`. Queue time is excluded. These are VM measurements with the pinned Lean release. Nix and hosted Actions timings were unavailable.

## Reuse the built test executable

The Makefile builds `leandantic_test` before `scripts/check.sh --built`. In that path, invoking `.lake/build/bin/leandantic_test` directly saved a median **0.133309 seconds** per run across five warm pairs. Preserve a Lake driver check in the isolated package and revisit this shortcut if the driver gains arguments or setup. The root package has no external dependencies. Every invocation reported 236 passes and zero failures.

| lake test (s) | Direct (s) | Saved (s) |
| ---: | ---: | ---: |
| 0.261165284 | 0.160160630 | 0.101004654 |
| 0.264021225 | 0.130712441 | 0.133308784 |
| 0.270462825 | 0.169272615 | 0.101190210 |
| 0.284518901 | 0.137447076 | 0.147071825 |
| 0.272633937 | 0.134287882 | 0.138346055 |

Python perf_counter_ns around subprocess.check_output, alternating Lake then direct after the baseline. The saving is small enough to weigh against maintenance.

## Other checks

- Both jobs install Nix and enter the dev shell. No explicit persistent Actions cache for the Nix store or Lake is configured. Measure restore and upload costs on hosted runners before adding one.
- The cold local command `lake build --wfail Leandantic Examples leandantic-demo leandantic_test` took 36.795 s and the following `lake test` took 0.269 s. The package derivation repeats these commands in isolation. The fresh consumer also verifies import boundaries. Both serve distinct checks, so no savings are credited for deleting them. The audit job builds a separate mutation package.
- No forced single-job flag. Both jobs have 60-minute timeouts. Concurrency groups cancel superseded pull requests. No changes to action references or actions.lock are needed.
