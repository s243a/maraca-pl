# Pure factorial theorems and controls

These are input fixtures for the [theorem import proposal](../../../../docs/rattle-theorem-imports.md).
Maraca-PL loads none of these declarations automatically. The archived
Rattle theorem runs checked pure AnTT propositions. Each `src/lib.rt` is
intentionally a comment with no executable function.

**Negative control.** [checked_false](checked_false/proofs/Lib.antt) is
syntactically valid and **must fail theorem checking**. The consumer
declares F(0) = 2, then supplies `base`, whose type is F(0) = 1. The
archived RattleTheorem diagnostic points to `proofs/Lib.antt:6:14`.
[checked_base](checked_base/proofs/Lib.antt) differs by that single
numeral. Both code-only builds succeeded.

| Package | What to inspect | Code exit | Normal theorem exit |
|---|---|---:|---:|
| `final_suite` | [Six exported statements and proof terms](final_suite/specs/Lib.antt) and [their use from another module](final_suite/proofs/Lib.antt) | 0 | 0 |
| `checked_base` | [Base equation](checked_base/specs/Lib.antt) used at 1 | 0 | 0 |
| `checked_false` | [Identical base equation](checked_false/specs/Lib.antt) used at 2 | 0 | 1 |

F(k) denotes `FactorialSpec (pos k)` on natural indices. The exports are
`base`, `successor`, `positive`, `monotone`, `fits20` and `exceeds21`.
The last two compare mathematical values to 9223372036854775807. The
[original spec](reference/Lib.antt) and [SWI clauses](reference/factorial.pl)
allow a reader to check what changed. All three specs retain the original
definitions, including the negative branch. The proof terms use local
unfolding. The consumers import the statements without unfolding privileges.

## Check locally

Run from the repository root with Python 3 and SWI-Prolog.

```sh
python3 tests/fixtures/rattle-theorems/factorial/check.py
```

This checks 14 file digests, the one-byte control difference and ten
complete syntax verdicts through `scripts/maraca_check.pl` and
`scripts/antt_check.pl`. It never starts Bazel or Rattle. It detects
input drift relative to the manifest. It cannot authenticate the manifest
or establish a proof. For example, the following command should print
`ok` and exit 0.

```sh
swipl scripts/antt_check.pl tests/fixtures/rattle-theorems/factorial/checked_false/proofs/Lib.antt
```

The current rewrite CLI returns `not in fragment: rt_file` (exit 2) for
each source/spec pair. There is no function to rewrite or sample. A new
Rattle check would require a separately prepared toolchain and dependency
environment. Each package is an independent target named `factorial`.
Use its normal theorem stage and check the diagnostic on the negative
control. An unrelated build failure does not reproduce that control.

## Evidence and provenance

[manifest.json](manifest.json) records the 14 verbatim inputs, environment
pins, receipt digests and per-target outcomes from
`Factorial-lemmas-6ee4151ec.zip` (SHA-256
`47aa709c789ea00628f88ed82b2661fcb45613ebca80810fb6ab08da709e5ee0`).
The `lines` keys index exact lines in each original theorem log, starting
at 1. Full-log digests refer to the archive. Output digests are reported
by the original run. They were not recomputed from binaries here.

- [UnifyWeaver source](https://github.com/s243a/UnifyWeaver/blob/6ee4151ecdf88a70c4b4d40949cc6c3c9b891b12/tests/test_rattle_target.pl#L559-L560)
  at `6ee4151ecdf88a70c4b4d40949cc6c3c9b891b12`, plain factorial/2.
  The proof additions belong to this isolated experiment.
- [Rattle](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56)
  at `3237c1496bb7566637d2bacf51c67d8c984d4e56` as identified by the
  unofficial rattle-tools/rattle-toolchain 0.2.0, Bazel 9.3.1, Linux x86-64.
- Maraca-PL `be212771914a232ea6ddd5fb3f855a9f14e2af3b` and
  `ac328d197ed07c31fd5b3a15d6a84172de5da83e` with SWI-Prolog 9.2.9
  accepted the syntax. Both bounded readers refused the extended specs
  at local unfolding. Finite checks of the reference equations agreed
  through 21, including 253 ordered pairs. Neither syntax nor finite
  arithmetic establishes the universal results.

**Independent review, 28 December 2026.** Gemini 4 Neon reported CLEAR
with no blocking findings on the exact ZIP. The review covered 70
checksums, 69 manifest entries, preservation of the definitions, all six
statements and proof terms, local unfolding and consumer opacity, the
single-character negative control and the logged build stages. It did
not rerun Rattle. This review covers the archived pure experiment only.
No executable loop, iterator, wrapper or machine-overflow proof follows.

The repository subset omits six development attempts, full logs, runner
scripts, workspace-specific Bazel setup and the original reports and
inventory. It includes the original BUILD files, both modules and stub
source for each selected package, plus the two reference files. Binaries,
toolchain cache, trust store and external lock file are not included.
