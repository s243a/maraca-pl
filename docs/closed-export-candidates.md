# Two closed source-export candidates

This opt-in, **inert inventory** is not an importer, proof checker, trust-store
format, or new Maraca rule. It identifies two *different* factorial base-case
exports with different definitions, numeric sorts, and equality symbols.

Run at the repository root with Python 3 on Linux or another POSIX host
supporting descriptor-relative no-follow opens. No Lean, Rattle, AnTT or SWI
is needed for this command; existing Maraca syntax/fragment checks still
require SWI. No download or input program is executed.

```sh
python3 scripts/closed_export_candidate.py rattle-antt \
  tests/fixtures/rattle-theorems/factorial/final_suite Rattle.factorial.specs.base
python3 scripts/closed_export_candidate.py lean \
  tests/fixtures/closed-exports/lean Pilot.fact_base
python3 tests/test_closed_export_candidate.py
```

Each inspector returns exit **2** and a deterministic JSON record with
`decision = not shown`. Bad inputs exit 1 without a record (help exits 0).
No inspection returns 0. Save stdout to a file and append
`--compare /path/to/record.json` to the same command to require byte-identical
reproduction. No JSON parsing, grants, approvals or claimed metadata are
consulted. A differently serialized, modified or self-rehashed record is
refused. The offline test runner returns 0 only when its controls pass.

| Candidate | Rattle/AnTT | Lean |
|---|---|---|
| Provider and qualified export | `rattle-antt`, `Rattle.factorial.specs.base` | `lean`, `Pilot.fact_base` |
| Source declaration | `pub base : FactorialSpec (pos zero) ≡ pos 1` | `theorem fact_base : fact 0 = 1 := rfl` |
| Static proposed carrier | `RattleIntegers.Integer.ℤ` | `Nat` |
| Static proposed equality | `std.Path.◌≡◌` | `Eq` |
| Consumer source | Pinned `check_base` | None in this inspection |

Fixed adapters pin complete selected source bytes (4 Rattle, 2 Lean files).
The Lean fixture is an [exact snapshot](../tests/fixtures/closed-exports/lean/README.md)
of two files in the owner's UnifyWeaver repo at the reviewed #4718 head.
The declared upstream or toolchain identifies associated metadata, not an
effective executable. A static source span does not resolve names or
establish an elaborated type.

The mapping is a *proposal only*; empty slots and premises describe the
surface closed export, not transitive proof assumptions. Both sides need
independent resolved typed-interface and mapping review, including
implicit parameters, universes, numeral elaboration, visibility and
dependencies. The Rattle shape mirrors the [ground inspector](ground-inspector.md)
proposal, but uses neither its encoding nor synthetic replay. Equal-looking
numerals confer no conversion among Lean Nat, Rattle's native natural,
mathematical integer or i64. No common proof calculus, equality
normalization, coercion, machine correspondence, or application is implemented.

The target digest binds the complete provider/source identity, package,
module, export, file hashes, spans and mapping. Symbols are meaningful
only within that identity. It is SHA-256 over ASCII
`maraca/closed-export-candidate/v1/target`, one NUL, and deterministic
UTF-8 JSON of the entire `review_target`: sorted keys, comma/colon separators
without spaces, no ASCII escaping of Unicode, no floating values, one
final LF. This is a review locator, not a signed receipt or environment
digest. Changing both code and pins can change the report; no
self-reported hash can grant proof authority.

The inspector reads only fixed filenames (16 KiB per file). The
explicitly selected root and every opened component within it must not
be symlinks; paths use directory descriptors. Final files must be regular
and nonempty. FIFO opens are nonblocking. Unsupported platforms fail
closed. No directory discovery, archive extraction, metadata reads,
parser of submitted evidence, or imported code execution. The comparison
file is explicit and limited to the reconstructed record length.

Earlier Rattle/Lean proof experiments have separate receipts; this tool
does not adopt them or claim replay. [Admission requirements](rattle-theorem-imports.md#admission)
and [factorial replay evidence](factorial-base-evidence.md) remain unchanged.
AnTT without Rattle and other providers are refused until a dedicated
candidate exists. No admitted mapping, trust activation, machine proof,
or new theorem use is available.

The offline controls check provider identity and exact record digests,
changed/oversized/missing files, CRLF, false consumer, wrong provider and
export, symlink and FIFO refusals, malformed comparison bytes, foreign
candidate substitutions and forged claims even after rehashing.
