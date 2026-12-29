# Review one closed factorial export

This opt-in experiment only reconstructs evidence for
`//final_suite:factorial`, export `Rattle.factorial.specs.base`. **Admission
and application remain blocked.** No program imports a theorem. Neither
the archived record nor a fresh output hash grants permission. Existing
Maraca commands and the synthetic test profile are unchanged.

## Reproduce the inspection

Use the exact original and local replay ZIP files listed in the private
handoff, and a checkout preserving the pinned mapper's LF bytes. Run
from the repository root with Python 3. The ZIPs are inputs to the
inspector. It reads them as data without extracting files or running any
archived command.

```sh
python3 scripts/factorial_base_evidence.py "$ORIGINAL" "$REPLAY" > candidate.json
python3 scripts/factorial_base_evidence.py "$ORIGINAL" "$REPLAY" --compare candidate.json
python3 tests/test_factorial_base_evidence.py "$ORIGINAL" "$REPLAY"
```

Both inspection commands deliberately exit **2** with a complete JSON
record and `decision = not shown`. Input errors exit 1. The comparison
requires the original output bytes. It never interprets a supplied
approval, environment, current policy or revocation field. The tests
expect exit 0 from the test runner. They exercise tampering and refusal,
including a rehashed claim, without simulating a real trust decision.

The two archive pins and four hashes per package identify experimental
inputs. Treat the patch itself as subject to review. Independently check
the evidence against the original sources and actual tool outputs before
considering any future trust decision. A person able to replace both the
program and the pins can replace its report.

## What was replayed

The normal build did not complete. Bounded cache preparation reached
the core theorem twice and stopped at the time limits. A fresh default
target attempt stopped while rebuilding core contracts. The interrupted
processes exited 143. None establishes build success.

In a separate directory the same compiler ran the exact non-test
Contracts and Theorem argument vectors from the locally resolved action
graph. Both positive consumers passed. The false consumer was rejected
at line 6, column 14 for expecting `pos 2` where the export gives `pos 1`.
The two positive Typing actions use the resulting theorem bytes and
regenerated core contracts. Both sets of three positive artifacts match
the original reported lengths and SHA-256 values. These direct checks
omit the full dependency build. A library's theorem action alone leaves
a separate typing obligation under Rattle's `bazel/proofs.bzl`.

## What to check

- The producer exports `FactorialSpec (pos zero) ≡ pos 1` at line 27
  of final_suite/specs/Lib.antt. Local unfolding applies to its proof.
  The consumer imports that export and applies it directly at lines 6–7
  of final_suite/proofs/Lib.antt. The checked_base and checked_false
  packages are a separate paired control. Their producer differs from
  final_suite. Only the control consumer's numeral changes between them.
- Inspect the actual Contracts and Theorem actions and their output
  bytes. The producer's AnTT is read during Contracts. The consumer's
  Theorem action uses those contracts. A code build, a test harness
  marker or the planned action graph alone cannot establish success.
- The inspector independently encodes the [ground inspector](ground-inspector.md)
  statement and mapping. Check `Prim.Native.Nat.zero` against the native
  numeral 0, the injection `RattleIntegers.Integer.pos`, the integer type
  of `Rattle.factorial.specs.FactorialSpec` and the implicit carrier of
  `std.Path.◌≡◌`. The separate review-target digest covers the entire
  mapping candidate, including the proposed carrier, zero and selected
  source identities.
  Its bytes are UTF-8 of the domain tag `maraca/base-review/v1`, a NUL
  and the sorted, two-space JSON encoding of the mapping with a final LF.
  This proposal still needs independent resolved-interface approval.
- Inspect `logs/graph.out`, the direct invocation records, `MODULE.bazel.lock`,
  `logic/logic.hashes`, `generated-dependencies.json`, `inventory.json`
  and `source-settings.json` in the replay. They identify build inputs
  and observations. A surface declaration scan cannot determine all
  transitive proof dependencies.
  The toolchain uses `--untracked` and leaves proof input tracking to
  Bazel. Core includes explicit unproved-module exclusions. A lack of
  explicit `--axiom` arguments cannot discharge assumptions or FFI review.

## Remaining gate

The [admission rules](rattle-theorem-imports.md#admission) require an
independently trusted run or attestation plus a separately reviewed typed
mapping. Account for the compiler, logic, relevant defaults and overflow
mode, all reachable assumptions and axiom identities, and foreign contracts
and implementations or evidence of their absence. Establish relevance of
the core exclusions. Obtain current caller and target permissions for that
exact environment and an independent revocation check at use. This tool
accepts no grants, has no success path and does no proof execution.
The statement concerns pure mathematical values only.
