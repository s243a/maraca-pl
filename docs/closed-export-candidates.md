# Three closed source-export candidates

This opt-in, **inert inventory** is not an importer, proof checker, trust-store
format, or new Maraca rule. It identifies three *different* factorial base-case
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
python3 scripts/closed_export_candidate.py antt \
  tests/fixtures/closed-exports/antt uwfactorial.Model.factorial_base
python3 tests/test_closed_export_candidate.py
```

Each inspector returns exit **2** and a deterministic JSON record with
`decision = not shown`. Bad inputs exit 1 without a record (help exits 0).
No inspection returns 0. Save stdout to a file and append
`--compare /path/to/record.json` to the same command to require byte-identical
reproduction. No JSON parsing, grants, approvals or claimed metadata are
consulted. A differently serialized, modified or self-rehashed record is
refused. The offline test runner returns 0 only when its controls pass.

| Candidate | Rattle/AnTT | Lean | Standalone AnTT |
|---|---|---|---|
| Provider and qualified export | `rattle-antt`, `Rattle.factorial.specs.base` | `lean`, `Pilot.fact_base` | `antt`, `uwfactorial.Model.factorial_base` |
| Source declaration | `pub base : FactorialSpec (pos zero) ≡ pos 1` | `theorem fact_base : fact 0 = 1 := rfl` | `pub factorial_base : factorial zero ≡ suc zero` |
| Static proposed carrier | `RattleIntegers.Integer.ℤ` | `Nat` | `std.Nat.ℕ` |
| Static proposed equality | `std.Path.◌≡◌` | `Eq` | `std.Path.◌≡◌` at universe level 0 |
| Consumer source | Pinned `check_base` | None in this inspection | Pinned local `base_again` (not an export) |

Fixed adapters pin complete selected source bytes (4 Rattle, 2 Lean, 4 standalone AnTT files).
The Lean fixture is an [exact snapshot](../tests/fixtures/closed-exports/lean/README.md)
of two files in the owner's UnifyWeaver repo at the reviewed #4718 head.
The standalone AnTT [exact source and archival evidence subset](../tests/fixtures/closed-exports/antt/README.md)
uses the same bounded byte-pin mechanism.
The declared upstream or toolchain identifies associated metadata, not an
effective executable. A static source span does not resolve names or
establish an elaborated type.

The mapping is a *proposal only*; empty slots and premises describe the
surface closed export, not transitive proof assumptions. All three need
independent resolved typed-interface and mapping review, including
implicit parameters, universes, numeral elaboration, visibility and
dependencies. The Rattle shape mirrors the [ground inspector](ground-inspector.md)
proposal, but uses neither its encoding nor synthetic replay. Equal-looking
numerals confer no conversion among Lean Nat, standalone AnTT std.Nat.ℕ, Rattle's native natural,
mathematical integer or i64. No common proof calculus, equality
normalization, coercion, machine correspondence, or application is implemented.

The target digest binds the complete provider/source identity, package,
module, export, file hashes, spans and mapping (plus the separately recorded
AnTT evidence). Symbols are meaningful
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
closed. No directory discovery, archive extraction, unpinned metadata reads,
parser of submitted evidence, or imported code execution. The comparison
file is explicit and limited to the reconstructed record length.

Earlier Rattle/Lean proof experiments have separate receipts; this tool
does not adopt them or claim replay. [Admission requirements](rattle-theorem-imports.md#admission)
and [factorial replay evidence](factorial-base-evidence.md) remain unchanged.

## Standalone AnTT reported evidence

This adapter adds an explicitly reported evidence section, distinct from
the source identity and proposed typed mapping. It pins the selected
package .oantt files, printed core texts, source/cache manifests,
source log and an exact four-line excerpt of the proved-kernel report.
It identifies separate prior source and core invocations, toolchain
pins and the complete archive, but never parses .oantt or executes
a native checker. The omitted dependency modules and compiler binaries
cannot be replayed from this fixture. Its recorded zero axioms/native
answers are prior report observations only, not authority.

The report gave the fully qualified base type
`"std.Path.◌≡◌" {0} "std.Nat.ℕ" ("uwfactorial.Model.factorial" "std.Nat.zero") ("std.Nat.suc" "std.Nat.zero")`.
The corresponding consumer was reported but is local in the source.
The proposed typed goal uses explicit constructor names, not cross-provider
numeric literals. The new field `universe_level` and the proposed `const`
node are descriptive data, not a live lowering language. Neither the
core report nor the source visibility annotations prove privacy enforcement,
source-to-core fidelity, or a signed mapping. Admission still requires
independent review of the exact typed interface and environment,
an independently authenticated replay/attestation and mapping signature
binding the export to that confirmed environment, dependencies and current
grants. The inspector has no trust or signature acceptance path.

AnTT's dependent `factorial_suc`, function `factorial`, local consumer
identifiers, unfolding helpers and any other provider/export remain refused.
The two prior candidate records are unchanged byte-for-byte.
No admitted mapping, trust activation, machine proof,
or new theorem use is available.

The offline controls check provider identity and exact record digests,
changed/oversized/missing files, CRLF, false consumer, wrong provider and
export, symlink and FIFO refusals, malformed comparison bytes, foreign
candidate substitutions and forged claims even after rehashing.
The AnTT controls additionally pin every source and selected evidence file,
refuse changed visibility, and reject rehashed claims of proof execution,
reclassified local exports, native answers, axioms and environment changes.
