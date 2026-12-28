# Proposal for using Rattle-verified theorems in Maraca-PL

**Design only.** Nothing in this proposal loads a theorem, changes a checker
verdict or authorizes a rewrite. Start with the [factorial fixtures](../tests/fixtures/rattle-theorems/factorial/README.md).
They include an instructive failure. Two consumers import the same theorem
`base`. One asks for F(0) = 1 and the other for F(0) = 2. Both parse. Only
the first application type-checks in the archived Rattle run.

The proposed API answers a narrow question. Given an exact environment, a
typed goal and evidence for its premises, does one checked export justify
this application? It should also return enough information for a small
checker to replay the application independently of search.

## Separate three decisions

| Decision | Evidence required | What a positive result covers |
|---|---|---|
| Did Rattle check this export? | A trusted normal theorem run bound to exact inputs and a consumer of the export | The AnTT statement in that environment |
| Does the Prolog representation preserve its meaning? | Reviewed translation rules, resolved symbols, types, binders and dependencies | One versioned mapping of the statement |
| Does that mapping apply here? | A checked substitution, premise derivations and a matching conclusion | This goal in this context |

A syntax pass, a code-only build, a passing sample or a file named
`*.theorem` cannot promote an entry. Record those observations separately.
Even an authentic proof of a pure equation gives no rule about an executable
loop by itself.

## Proposed registry record

Use a closed, versioned data schema. The [fixture manifest](../tests/fixtures/rattle-theorems/factorial/manifest.json)
records historical evidence. It is deliberately insufficient for automatic
admission. In particular a local digest list cannot authenticate itself.

| Required group | Fields and checks |
|---|---|
| Identity | Schema version, package identity and revision, resolved module path, declaration name and environment digest. For example, `Rattle.factorial.specs.monotone` is meaningful only with its environment. Record the exporting module and any re-export path. Never look up a short name globally. |
| Proposition | Exact UTF-8 signature and source span, elaborated type, ordered type and value binders, implicit parameters, universes, hypotheses and conclusion. Include every ambient assumption and allowed axiom. Hash the original bytes and the canonical typed representation separately. |
| Dependencies | Resolved definition and theorem identities with digests, constructor and operator identities and fixities, imported interfaces, visibility, unfolding permissions, library lock and dependency graph digest. Record the definitions even if their public signatures did not change. |
| Proof and provenance | Repository, commit, generator and options, target, source and BUILD digests, proof body and separate consumer digests, dependency closure, upstream Rattle revision, compiler and logic hashes, build tool version and digest, exact command, output group, log and output digests, exit and diagnostic stage. |
| Verification | Rattle status (`unchecked`, `verified`, `rejected` or `stale`), verifier identity, signed receipt or local replay record, trust policy version and revocation state. Separately record mapping status, translator and Maraca revisions, checker and rule-set hashes, mapping digest, and optional test and sample reports with seeds and domains. |

Hash raw files without normalizing whitespace. For typed data specify an
unambiguous encoding, for example canonical CBOR with a schema tag,
ordered arrays and exact integers. Include parameter sorts and binder
indices. Reject duplicate keys, malformed encodings and unknown versions.
Use SHA-256 over length-delimited, domain-tagged records. Keep a separate
digest for the application including its context, substitution and premise
proofs. A stored success for one context must never answer a different one.

### Admission

1. Resolve the selected package from an explicit allowlist in a clean
   environment. Match an independent trust anchor to the input digests,
   toolchain, command, resolved export and outcome. Accept a local trusted
   replay or an authenticated attestation from an approved builder. A
   user-supplied manifest with `verified` set is just a claim.
2. Require the normal theorem stage for the named target, including the
   producer and a separate consumer that applies the exact export.
   Exclude cached successes for a different
   target, dependency or code output group. Reject open goals, placeholders
   and unapproved assumptions. Preserve failures as diagnostic records.
3. Validate dependencies in topological order. Reject cycles in the
   registry justification graph, including self-dependence through an
   alias. An induction or recursive definition checked inside Rattle is
   opaque to the registry. It cannot authorize its own Prolog application.
4. Translate and review the export. Admit it only when both verification
   and mapping succeed. Missing material, stale hashes, revoked evidence
   or an unsupported construct invalidate dependent entries and cached
   applications. Recheck the environment at use time.

## Translation and application

Start with closed, first-order propositions over native naturals, mathematical
integers, equality, order and multiplication. Read a resolved typed interface
or an independently checked, explicit mapping to that interface. Raw AnTT
tokens and the current syntax tree lack enough information. If neither source
of typed information exists, stop with `not shown`.

Resolve imports, visibility, fixity and shadowing before assigning meanings.
For example, the natural order in the premise of `monotone` and the integer
order in its conclusion have different domains. Match the qualified
`RattleIntegers.Integer` operations, including their operand order. Do not
treat a local operator with the same spelling as the imported one.
`pos` is an explicit injection from ℕ to ℤ. Keep machine i64 operations
separate from both. A local `unfolding` directive in a proof does not let
a consumer unfold the definition.

For illustration, the following **ground data** represents the shape of
`monotone`. Here `f(K)` abbreviates the resolved FactorialSpec applied to
`pos(K)`. In storage every symbol includes its qualified identity and
environment. Slots 0 and 1 refer to the two declared naturals in order.

```prolog
statement([nat, nat],
          [le_nat(slot(0), slot(1))],
          le_int(f(slot(0)), f(slot(1)))).
```

Proposed calls operate on data, with search outside the trusted checker.

```prolog
lookup_verified(Environment, QualifiedId, StatementDigest, Entry).
check_application(Entry, Context, Goal, Substitution, PremiseProofs, Result).
```

Require finite, acyclic ground terms with explicit slots. Never consult,
assert or call imported data as Prolog code. Reject attributed variables,
unresolved metavariables, unexpected functors and excessive depth or size.
Use binder indices and capture-avoiding substitution with explicit lifting
under binders. Check arity, exact sorts, scope, repeated occurrences and
totality of slot assignments. Keep local hypotheses scoped to their
derivation. Reject escaping names, cyclic substitutions and any ambiguity.

Instantiate **all** premises and the conclusion with the same substitution.
Require a checked derivation of each premise from the current context.
Initially allow only exact hypothesis references, reflexivity, exact
ground arithmetic in the declared sort, and replay of already verified
applications. Give any later rule for symmetry, transitivity, congruence,
order conversion or equality rewriting its own reviewed semantics and
version. Do not let search silently simplify a premise or commute operands.
Check the instantiated conclusion against the requested goal by structural
equality after the explicitly allowed normalization. Bound search and proof
replay. Missing evidence, unsupported normalization or exhaustion yields
`not shown`.

For example, instantiating the slots with 3 and 5 requires the checked
natural comparison 3 ≤ 5 before it can justify F(3) ≤ F(5). Swapping the
slots fails the premise. Binding a slot to −1 fails the domain check even
though the underlying integer function has a negative branch. The equality
F(0) = F(1) also rules out silently strengthening monotonicity to strict order.

### Result contract

- **`matched under verified lemma mapping`** records the exact goal,
  environment, export and statement hashes, mapping version, substitution,
  premise proof references and replayed rule trace. This is a conditional
  Maraca result. Reserve **Rattle-verified** for the exact proposition and
  build Rattle checked.
- **`not shown`** carries a reason and the first unmet obligation. Keep
  missing evidence distinct from a rejected proof or a concrete counterexample.
  A failed justification does not generally refute its conclusion.
- Report **Maraca-sampled** or **tested** independently with cases tried,
  admitted inputs, whether the source was compared and any witness. Never
  upgrade a failed application because sampling passed. Existing CLI output
  and exit codes remain unchanged by this proposal.

## Worked boundary of the factorial example

Let F(k) = FactorialSpec(pos k) for k in ℕ and M = 9223372036854775807.
The [producer](../tests/fixtures/rattle-theorems/factorial/final_suite/specs/Lib.antt)
and [consumer](../tests/fixtures/rattle-theorems/factorial/final_suite/proofs/Lib.antt)
exercise six exports.

| Export | Exact mathematical claim | Possible use |
|---|---|---|
| `base` | F(0) = 1 | Initialize a processed-prefix invariant |
| `successor` | F(k+1) = (k+1) × F(k) | Relate one multiplication to the next prefix |
| `positive` | 0 < F(k) | Establish the lower bound |
| `monotone` | a ≤ b implies F(a) ≤ F(b) for natural a, b | Compare a valid prefix to 20 |
| `fits20` | F(20) ≤ M | Supply the upper endpoint |
| `exceeds21` | M < F(21) | Exclude 21 from a signed i64 result claim |

A later loop proof would need its own verified rules. For example, suppose
a separate iterator argument establishes 0 ≤ k < n ≤ 20, the next value
is k+1 and the accumulator represents F(k). Positivity, monotonicity and
`fits20` bound F(k+1) between 1 and M. Relating that value to
`acc * (k+1)` needs `successor`, a justified operand-order conversion
and a checked machine multiplication rule. A final in-range result alone
cannot excuse an overflowing intermediate. The empty range, last yield,
exhaustion, invariant initialization and preservation, return, and any
termination claim still require separate justification. The six lemmas
supply no iterator or machine semantics. Replacing multiplication with
addition already gives 2 instead of 1 at n = 1.

## Acceptance tests and rollout

| Test | Expected decision |
|---|---|
| Exact verified base export applied to F(0) = 1 | Match only with an admitted mapping and authenticated evidence |
| [False consumer](../tests/fixtures/rattle-theorems/factorial/checked_false/proofs/Lib.antt) applying the same export to F(0) = 2 | Syntax OK, theorem rejected, no application |
| Same qualified name with a changed proposition, proof, dependency or compiler | Stale evidence even if the local manifest is rehashed |
| Swapped imports, shadowing, changed fixity, unauthorized unfolding or capture | Reject the mapping or substitution |
| Negative index, missing order witness, cyclic premises or partially instantiated term | No application |
| Attempt to fit 21!, to infer safety from the final value alone or to use integer multiplication for checked i64 without a bound | Leave the machine obligation open |

1. Keep these fixtures inert. Run byte and syntax checks and compare the
   archived controls. Reproduce the verified environment separately before
   granting any authority.
2. Build an opt-in, read-only registry inspector. Emit candidate mappings
   and unresolved dependencies. Require independent review of the typed
   translations and systematic negative tests before enabling replay.
3. Add replay for ground instances and then explicit hypotheses. Record a
   trace for every use. Cross-check accepted and rejected instances with
   Rattle consumers. Keep automatic discovery and arbitrary proof execution
   disabled.
4. Evaluate a separately reviewed loop rule only after the required
   iterator, arithmetic and correspondence obligations are available.

The trusted computing base includes Rattle's checker and logic, approved
libraries and assumptions, the build and attestation chain, and Maraca's
decoder, resolver, typed translator, substitution and replay rules,
arithmetic and runtime. A rule connecting these terms to a program also
trusts its extraction and operational semantics. Search heuristics and
sample generators carry no authority. Independent replay and the controls
help detect mistakes without removing these trust assumptions.
