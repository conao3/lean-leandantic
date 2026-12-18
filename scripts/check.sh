#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if [[ ${1:-} != --built ]]; then
  lake build --wfail Leandantic Examples leandantic-demo leandantic_test
fi
lake test
lake env lean scripts/Audit.lean
lake env lean Verify.lean | python3 scripts/check_docs.py --axioms
lake env lean ReadmeDemo.lean
python3 scripts/check_docs.py
bash scripts/check_consumer.sh
