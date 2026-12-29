# Inspect one ground theorem candidate

From the repository root, use SWI-Prolog with `library(sha)`.

```sh
suite=tests/fixtures/rattle-theorems/factorial/final_suite
swipl scripts/inspect_theorem.pl "$suite" Rattle.factorial.specs.base
```

The other two qualified names are `Rattle.factorial.specs.fits20` and
`Rattle.factorial.specs.exceeds21`. Exit 0 means the inspector located a
candidate. Exit 2 means unsupported export or unavailable or changed input.
Bad usage exits 1. **Every candidate reports application as not shown.**
These are mathematical equations and bounds. None establishes a machine
operation, a loop invariant or an executable factorial result.

The [inspector](../prolog/ground_theorems.pl) exposes
`inspect_ground(+Directory,+QualifiedId,-Result)`. It reads only BUILD.bazel,
src/lib.rt, specs/Lib.antt and proofs/Lib.antt in that order, each at most
8 KiB plus one byte to detect growth. The four SHA-256 pins select the
[archived package](../tests/fixtures/rattle-theorems/factorial/README.md).
It never loads a manifest, discovers other packages or runs imported code.

Each candidate includes the exact signature, producer and consumer line
numbers, proposed qualified symbols and a typed statement with empty slots
and premises. The statement hash binds the typed term. The mapping hash
also binds the package, export, locations and original signature. Compare
the consumer's `pos 0` with the producer's `pos zero` when reviewing
`base`. The proposed identification of these native naturals still needs
verification against a resolved interface. No implicit sort conversion or
operator reordering is available.

## Why admission is blocked

A matching file hash establishes byte identity. The archive supplies no
independently authenticated normal theorem attestation, resolved typed
interface and mapping approval, or complete dependency, assumption and
effective flag record under current caller and target policies. The
inspector lists the direct imports and outstanding evidence. The external
[admission requirements](rattle-theorem-imports.md#admission) remain open.
There is no production trust store or real import path.

## Test the ground rule

```sh
swipl -g run_tests -t halt tests/test_ground_theorems.pl
```

The [separate replay module](../prolog/ground_replay.pl) models one
**synthetic** environment. Only the tests load it here. The pins in
[the tests](../tests/test_ground_theorems.pl) have no authority over any
Rattle build. All successes carry the outer `synthetic(...)` tag.

1. `synthetic_admit(Directory,Id,Evidence,CurrentTrust,Result)` rereads the
   package. The host supplies current trust independently of the evidence.
   The builder pin binds normal closed theorem and consumer success to
   the package, export, statement, world, log and output. A distinct
   reviewer pin binds the mapping, interface, translator and rules to
   that world. Both must be current.
2. The synthetic graph is fixed. Each of the five ordered imports depends
   on one leaf runtime with one axiom, an FFI contract and implementation,
   and one assumption. There are no other requirements. Both policies must
   explicitly allow the digest of the whole graph and tools, including
   compiler, logic, build tool, lock, effective flags and overflow mode.
   The shape rules exclude additional edges, aliases and cycles. No claim
   is made that this graph describes Rattle's actual libraries.
3. `synthetic_apply(Directory,Id,Evidence,CurrentTrust,Request,Result)`
   repeats admission with no cache. The request must be
   `request(Environment,[],ExactTypedGoal,[],[])` with empty context,
   substitution and premise proofs. The environment binds both approvals
   and policies. A structural match yields
   `synthetic(matched_under_verified_lemma_mapping(Trace,Hash))`.
   All refusals carry `not_shown(Reason)`. Supplying one's own test pins
   can only simulate a decision. No registry file can grant authority.

Records use fixed positional terms. Input data is limited to depth 32,
512 nodes, arity 12, atoms of up to 128 characters and nonnegative integers
up to 2⁶³−1. No text reader or callable proof language is involved.
Internal digests use SHA-256 over UTF-8 of `maraca_ground_v1(Domain,Term)`
encoded recursively. A decimal field ends in a colon. Encode the empty
list as `e`, an atom as `a` then character count and text, an integer as
`i` then its decimal field, and a compound as `c` then functor character
count, functor text, arity and arguments. Nonempty lists use SWI's
`[|]` functor. File hashes always use raw bytes.
