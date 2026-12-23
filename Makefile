# Run in the pinned shell with nix develop -c make check.
LEAN_SOURCES := Leandantic.lean Leandantic Examples.lean Examples Main.lean ReadmeDemo.lean Verify.lean Tests.lean Tests scripts/Audit.lean scripts/consumer/Consumer.lean

.PHONY: build test format format-check keel check audit

build:
	lake build --wfail Leandantic Examples leandantic-demo leandantic_test

test: build
	lake test

format:
	treefmt

format-check:
	treefmt --ci

keel: build
	leankeel --output text source check-source --project-dir . --config leankeel.toml --paths $(LEAN_SOURCES)

check: format-check keel
	bash scripts/check.sh --built

# Keep Plausible and leanassay out of the library and its ordinary package build.
audit:
	lake -d audit build --wfail
