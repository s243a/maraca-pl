# maraca-pl

A syntax checker for [Rattle](https://github.com/anthropics/rattle) source
files (`.rt`) and the AnTT text in and beside them, written in SWI-Prolog. It
checks a file's syntax before macro expansion, as Rattle's parser reads it,
and then the syntax of the AnTT in its contracts, as AnTT's parser reads it.
It needs only `swipl`, takes well under a second per file, and builds no tree.
It doesn't say whether Rattle accepts the whole file: names, types and proofs
are checked later.

(A maraca is a rattle. The name keeps this project apart from Rattle itself.)

## Why it exists

[UnifyWeaver](https://github.com/s243a/UnifyWeaver) compiles Prolog predicates
to other languages, and its Rattle target writes plain Rattle: `.rt` files
with `requires` and `ensures` contracts in AnTT. Checking that output with
Rattle itself means building Rattle, and Rattle's own README (at the pinned
commit) sets a high bar for that:

- Using the compiler needs x86-64 Linux with AVX2, 16 GiB of memory and about
  10 GB of disk.
- Building the compiler from source takes four to six hours on 12 cores and
  needs 32 GiB of memory.
- Running its tests needs 32 GiB of memory and 100 GB of disk.
- One build step alone, resolving the names in `std`, takes 17 GB however
  little memory each job is given (`rattle/reference/stage0/README.md`).

Most machines that UnifyWeaver is worked on can't do that, and its CI can't
either. Yet the most common thing to go wrong in generated code is the
simplest: a missing `;`, a brace that doesn't close, a contract word used as a
name, a symbol such as `≡` outside AnTT text. maraca-pl catches those anywhere
SWI-Prolog runs, so a generator change can be checked on a laptop and in CI.
Names, types, borrows and proofs still need a Rattle build; maraca-pl is the
cheap first check, not a replacement.

For optional native builds, community binary packages, and the browser AnTT
checker (with their resource and trust limits), see the
[tooling guide](docs/rattle-antt-tooling.md). These tools are not required by
Maraca-PL.

It is a port, not a guess. Rattle's grammar is written as a spec
(`rattle/compiler/syntax/specs/Grammar.antt` and the files it uses), and
Rattle's parser is proved to agree with it. That spec reads its input left to
right and never backtracks, so it maps closely onto a Prolog DCG. maraca-pl
follows it rule by rule and is tested against all 8,002 `.rt` files in
Rattle's repository: it accepts every source file and refuses only Rattle's
own tests of syntax errors, mostly at the line and column that Rattle reports.
One such test is accepted, because Rattle refuses it in a later pass (see
`tests/corpus_refusals.txt`).

## Usage

```sh
swipl scripts/maraca_check.pl path/to/file.rt ...      # Rattle, and the AnTT in it
swipl scripts/antt_check.pl path/to/file.antt ...      # AnTT files
```

It prints `ok` or `REFUSED file: refused(Line, Col)` for each file, and exits
with 1 if any file is refused. From Prolog:

```prolog
:- use_module('maraca-pl/prolog/maraca_syntax').

?- rt_check_file('test_sum.rt', R).        % R = ok
?- rt_check_text("fn f() { a b }", R).     % R = refused(1, 12)
?- rt_check_body("{ a < b < c }", R).      % R = refused(1, 9)
?- rt_check_file('test_sum.rt', R, [antt(false)]).     % Rattle syntax only

:- use_module('maraca-pl/prolog/antt_syntax').

?- antt_check_file('Lib.antt', R).
?- antt_check_term("result ≡ foldl (λ total x. total +ℤ x) seed items.now", R).
```

A result is `ok`, `refused(Line, Col)` for the first place the grammar can't
go on, or `forbidden_character(Line, Col)` for a character that Rattle bans
from source files, such as a direction override. For AnTT text the result can
also be `lex_error(Line, Col, What)` or `layout_error(Line, Col, What)`; in a
`.rt` file those come back as `antt_refused`, `antt_lex_error` and
`antt_layout_error`, at their place in the `.rt` file. When nothing is
refused but some AnTT text brings imported syntax (`syntax ⟦◌⟧`), which
maraca-pl doesn't read, a `.rt` file gives `antt_not_checked(Line, Col, Why)`
and a `.antt` file `not_checked(Why)`: such a file is not fully checked.

The AnTT parse is tabled. The library clears only its own tables and sets no
Prolog flags. A file of several megabytes may need more than SWI-Prolog's
default `table_space`; the scripts raise it to 4 GB, and a host program can do
the same with `set_prolog_flag(table_space, Bytes)`.

## Rewrite checks

`scripts/rewrite_check.pl` goes one step past syntax for a small fragment:
the folds that UnifyWeaver's Rattle target generates (left or right, with any
step of `+`, `-` and `*` over the accumulator, the item and literals), the
loop that flips a bool `n` times for a pair of mutually recursive
predicates such as `is_even/1` and `is_odd/1`, the loop over two running
values for Fibonacci (`test_fib/2`), and the loop over the last few values for
other recursions with two calls combined by `+`, `-` or `*`.

```sh
swipl scripts/rewrite_check.pl path/to/file.rt path/to/specs/Lib.antt
swipl scripts/rewrite_check.pl --samples path/to/file.rt path/to/specs/Lib.antt
swipl scripts/rewrite_check.pl --counterexamples path/to/file.rt path/to/specs/Lib.antt
```

It checks the syntax of both files, then rewrites the function with named
theorems (a loop becomes a fold with a lambda, and checked i64 arithmetic
becomes integer arithmetic only under a requires that keeps every value the
loop evaluates in range, the intermediate values of a step included) and
compares the result with its `ensures`. For the flip loop, the loop becomes a
case split on the sign of `n` and the specs' mutual pair becomes
the same case split. For the two-value loop, the loop becomes the value
of a two-term recurrence, under a requires that bounds `n` so that the loop
never computes a value outside i64, and the specs' recurrence becomes the
same value. The loop over the last few values works the same way, from the
clauses' own base values; its requires may leave `n` unbounded when the
values repeat before any leaves i64. It prints one line (one per function, each starting
with the function's name, for a file with several):

- `matched: rewrite matched under checker rules; not Rattle-proved`
- `not shown: ...`, `not in fragment: ...` or `not checked: ...`
- `syntax: ...`, `checker error: ...`, `setup: ...` or `sampled mismatch: ...`

and exits with 0 for a match, 2 when it shows nothing either way, and 1 for a
refusal, an error, a missing part of `prolog/` or a sampled mismatch. A
match trusts the theorems: until each is mirrored by an AnTT lemma that a
Rattle build checks, it is not a proof. `not shown` means the checker did
not establish the claim, either way: it may be a limit of the checker's
theorems, or a mismatch between the code and its contract. `--samples` also runs the theorems' own statements on
boundary and random inputs, which covers those inputs only. For the flip
loop, whose loop runs `n` times, `n` is drawn from `i64::MIN..999` (the loop
fuel is 1000) and the line says so, with the edge values it sampled; an `n`
past the fuel is inconclusive (exit 2), never a mismatch. For the two-value
loop, every `n` the requires allows (0 to 92 for Fibonacci) is checked, and
the line says so; the requires' bound may be at most 1000, the loop fuel, and
a larger one is not shown. For the loop over the last few values it is the
same, except that a requires with no bound is sampled up to the first repeat,
which must come within 1000 steps.

For folds, the rule that replaces checked i64 operations with integer
arithmetic (T3) needs exactly one signature for the precondition's definition.
The definition must bound the intermediate operations in evaluation order,
including repeated operations. A step with literals also needs the name
`pos` free for the integer constructor inside the rewritten lambda.

### Searching for counterexamples

Use `--counterexamples` to evaluate the written contracts after a match or
a `not shown` result. The checker interprets the function and its contracts
in SWI-Prolog. It **skips comparison with the Prolog source**. It tries
boundary inputs followed by up to 2,000 random inputs (seed 1, random lists
up to length 6). On inputs that satisfy `requires`, it checks for a panic
or a returned value that violates `ensures`. The panic check is a test of
the generator's arithmetic safety, even for a `#[partial]` function.

The first counterexample is shrunk and printed with arguments in parameter
order, and the command exits 1. A missing contract, no sampled input
satisfying `requires`, or exhausted fuel under `requires` makes the search
inconclusive (exit 2). Both clauses are required in this mode. A clean
search covers only the sampled inputs and leaves the rewrite's exit code
unchanged. Only a match with a completed, clean search exits 0.

The Prolog API `contract_search(Rt, Specs, Options, source_skipped(Report))`
in `prolog/contract_search.pl` runs the search alone. The existing
`contract_search/5` also compares with a supplied source predicate.

The single-input API `classify_input/5` (or `/6` with options) requires a
proper argument list of the declared arity, with concrete signed i64 values
for i64 parameters and proper lists of i64 values for slice parameters.
Malformed invocations give `not_in_fragment(input_arguments)`,
`not_in_fragment(input_arity(Expected, Actual))` or
`not_in_fragment(input_type(Name, Type))`, rather than a verdict about
`requires` or arithmetic overflow. The lower-level `run_function/4` and
`eval_contract/5` APIs throw the corresponding `rattle_fragment` refusal.
This only validates concrete Rattle input values, not AnTT proof types.

Before sampling, the supported Rattle body is checked for expression types,
name scope, assignment mutability and i64 literal bounds, including empty
loops and short-circuited operands. A source type error is not a successful
sample (nor a dynamic overflow). For example, `false && 0` is refused, but
`false && (9223372036854775807 + 1 == 0)` returns false without overflowing.
This is a fragment check, not a full Rattle/Rust type checker or proof.

### Names in the checked fragment

The rewrite reader and contract search check names in every specs equation,
including unused equations. Each equation sees its own pattern variables and
the file's definitions, including mutual calls. Lambda binders are local to
the body. A bound name such as `foldr` needs no import.

Before sampling, the search checks both contracts, even inside a lambda
that an empty fold would skip. A contract refers to a definition as
`specs.Name`, can read `p.now` only for an unshadowed slice parameter, and
gets the return value as `result` in `ensures`. The search checks ghost
imports for free fold names and requires imports for `Fits` and `pos` in
specs equations. Rewrites keep their own import side conditions.

Contracts use the fragment's fixed operator prelude. In specs equations
and patterns, import the operators you use by their full names, including
the circles. The checker recognizes `◌+ℤ◌`, `◌-ℤ◌`, `◌*ℤ◌` and `◌≤ℤ◌` from
`RattleIntegers.Integer`, `◌∷◌` and `[]` from `std.List`, and `◌≡◌` from
`std.Path`. The reserved `×` needs no import. Local operator definitions,
operator binders, custom mixfix imports and fixity declarations are outside
the checked fragment. An unresolved operator blocks a match and sampling.

These checks use the fragment's built-in names and supported imports.
They do not resolve arbitrary modules, type signatures or operator fixities.
The syntax-only commands still accept well-formed text outside this fragment.

From Prolog, `rewrite_check/4` and `theorem_samples/4` in
`prolog/rewrite_check.pl`, on top of the Rattle and AnTT readers in
`prolog/contract_search.pl`. The design, the theorems and their side
conditions are in UnifyWeaver's
[RATTLE_REWRITE_PROOFS.md](https://github.com/s243a/UnifyWeaver/blob/main/docs/proposals/RATTLE_REWRITE_PROOFS.md).
UnifyWeaver loads these modules from its maraca-pl submodule; nothing here
loads UnifyWeaver.

The modules use `library(yall)` lambdas and load it. Once yall is loaded,
SWI-Prolog compiles the lambdas in files loaded after it, and a lambda's
global variables must then be declared (`{Free}/[X]>>Goal`): in a host
program that loads maraca-pl first, an undeclared one becomes a fresh
variable.

## What it checks

Everything Rattle's grammar checks before macro expansion: items, attributes,
generics, `where` clauses, types, patterns, expressions with Rattle's
precedence (including its refusal of chained comparisons), statements,
contract clauses (`requires`, `ensures`, `ghost`, `spec`, `total_if`, ...),
`ghost { .. };` imports, function bodies and items inside them, hints such as
`#[allow(..)]`, raw strings, raw names, nested block comments, and the
characters a file may not hold.

Then the AnTT text: the terms in contract clauses (`requires`, `ensures`,
`spec`, ...), in ghost fields and items and in `prove!`, and the lines of
`ghost { .. };` imports, each checked by AnTT's lexical rules, layout rule and
grammar. `.antt` files, such as a crate's `specs/Lib.antt`, are checked the
same way.

What it leaves out:

- **AnTT's operators and names.** AnTT reads the operators in a term only
  after it has resolved names, since their fixities come from what is in
  scope (s2 §2.4). maraca-pl checks a term's structure up to that step, so
  `a +ℤ b` is checked as a sequence of three items, not as an application of
  `◌+ℤ◌`. Nor does it check the conditions that AnTT's Appendix A lists as
  "what the rules cannot say", or text that brings imported syntax
  (`syntax ⟦◌⟧`), which a plug-in reads.
- **Macro expansion and later passes.** A macro call's brackets are skipped,
  as Rattle skips them before expansion, so an error that shows only after
  expansion is not found. Nor is an error that a later pass reports with a
  syntax message, such as an item in a body whose text holds two items
  (`rattle/compiler/resolve/src/macros/bodies.rt`).
- **Everything after parsing:** names, types, borrows and proofs.
- **The Rust dialect** (`.rs` files) is not handled yet.

## How it follows the specs

`grammar_pin/1` in `prolog/maraca_syntax.pl` names the Rattle commit it
follows. Each section of that file names the spec file it ports:

| Spec file (`rattle/compiler/syntax/specs/`) | What it defines |
|---|---|
| `Notation.antt` | The combinators: `until`, `list`, `separator`, `flag`, ... |
| `Grammar.antt` | `file`, `body`, operands |
| `Grammar/Items.antt` | Items, attributes, generics, fields, imports |
| `Grammar/Types.antt` | Types, bounds, generic arguments, paths |
| `Grammar/Patterns.antt` | Patterns |
| `Grammar/Expressions.antt` | Expressions, statements, blocks, clauses |
| `Grammar/Words.antt` | Names, literals, lifetimes, AnTT text, access |
| `Operators.antt` | Precedence |
| `Lookahead.antt` | The lookahead tests |
| `Tokens.antt`, `Input.antt` | Tokens, comments, brace matching |
| `AnttText.antt`, `ItemText.antt`, `Hints.antt`, `Characters.antt` | Where AnTT text and items in bodies end, hints, banned characters |

Three choices keep the port close to the spec:

1. Every choice is an if-then-else on a lookahead test that reads nothing, so
   nothing backtracks and a failed branch fails the parse, as in the spec.
2. Tokens are read off the remaining text when needed, not lexed up front,
   because the grammar sometimes takes one byte of a token, such as the first
   `>` of `>>`.
3. A function's body is skipped to its matching brace and then parsed on its
   own, and so is an item in a body, as in Rattle.

The branches for tokens that only a macro expansion writes are left out,
since a source file never holds those tokens, and positions count characters
where the spec counts bytes.

`prolog/antt_syntax.pl` follows AnTT's elaborator specification, in
`antt/docs/elaborator/` at the same commit: the lexical rules and the layout
rule of `s2-lexing-layout-mixfix.md` (§2.1 and §2.2), and the concrete grammar
of `appendix-grammar-and-names.md` (Appendix A). AnTT holds its own parser to
that grammar with an Earley recognizer, so maraca-pl writes the grammar almost
rule for rule as a tabled DCG, which accepts what the grammar derives.

When Rattle's grammar or AnTT's changes, move the pin, compare the spec files
listed above at the two commits, and run the corpus checks below.

## Tests

```sh
swipl -g run_tests -t halt tests/test_maraca.pl
swipl -g run_tests -t halt tests/test_rewrite.pl      # the rewrite checks
scripts/check_corpus.sh path/to/rattle-checkout       # all of Rattle's .rt files
scripts/check_antt_corpus.sh path/to/rattle-checkout  # all of Rattle's .antt files
```

The unit tests cover:

- What UnifyWeaver's Rattle target emits today (`tests/fixtures/accept/unifyweaver/`),
  and broken copies of it, each refused at a known place
  (`tests/fixtures/reject/unifyweaver/`).
- Some of Rattle's own source files, and its tests of syntax errors, with the
  positions that Rattle reports.
- The cases from the tests of Rattle's parser.
- UnifyWeaver's specs file, broken copies of it and of `test_sum.rt`'s
  contracts, each refused at a known place, some of Rattle's `.antt` files,
  and AnTT terms and files that are read or refused.

All 20,744 `.antt` files in Rattle's `rattle/` folder at the pin are accepted,
and so is the AnTT in its `.rt` files, apart from two cases from the tests of
Rattle's prover, whose `spec` texts AnTT's grammar doesn't derive and which
Rattle refuses at an earlier step (see `tests/corpus_refusals.txt`).

The corpus checks require exactly one result for every file, so a batch that
crashed fails them, and they count files that were not fully checked apart
from accepted ones. CI runs the unit tests and both corpus checks, against a
sparse checkout of Rattle at the pin.

## Inspect a theorem candidate

The [opt-in inspector](docs/ground-inspector.md) lists the typed candidate
and missing evidence for a single closed export. The archived package
cannot authorize an application. The separate replay tests use synthetic
trust data.

```sh
swipl scripts/inspect_theorem.pl tests/fixtures/rattle-theorems/factorial/final_suite Rattle.factorial.specs.base
swipl -g run_tests -t halt tests/test_ground_theorems.pl
```

A separate [source-only closed-export inventory](docs/closed-export-candidates.md)
compares pinned base candidates for Rattle/AnTT, Lean and standalone
AnTT using Python 3, needs no proof tool, and always reports
`not shown`. The existing Prolog checks are unchanged.

## Later

The [Rattle theorem import proposal](docs/rattle-theorem-imports.md)
describes how a future checker could use a verified statement. Its
[factorial fixtures](tests/fixtures/rattle-theorems/factorial/README.md)
include six pure lemmas and a false claim that parses but fails theorem
checking. No rewrite rule currently imports these lemmas.

The rewrite rules still need proofs. Work beyond the current fragment
includes general name resolution, AnTT operator resolution and macro
expansion once generated code calls macros.

## License

Apache License 2.0, the same as Rattle, whose grammar spec this ports. See
[NOTICE](NOTICE) for what comes from Rattle.

### Opt-in shared source-contract samples (sum_to and sum_squares_to)

`prolog/source_contract_sample.pl` is an isolated **concrete sampling**
bridge to UnifyWeaver's shared source-contract v1 pilot (#4747). It
accepts two exact identities, `sum_to_pilot:sum_to/2` and
`sum_squares_to_pilot:sum_squares_to/2`, both with
`ground Nat -> fresh Nat`, `one_answer` requests. Their mathematical
postconditions are `2 * S = N * (N + 1)` and
`6 * S = N * (N + 1) * (2 * N + 1)` respectively. Each pins its
own source, metadata and target bytes; the two sets cannot be mixed. It is intentionally narrower
than the upstream validator: rewording an equivalent source or metadata
and rebinding its declared digest is refused. There is no cross-repo
runtime dependency, inference, automatic target dispatch, or new trusted
admission path.

The original triangular fixtures in `tests/fixtures/source_contract/` copy
the exact source/metadata bytes from [UnifyWeaver a42f6b8e](https://github.com/s243a/UnifyWeaver/tree/a42f6b8ee15b86eda696a2bfa838001839c797f5/tests/source_contracts/fixtures)
(source Git blob `a0db8594427a903352198e00247728554478e37e`,
metadata Git blob `172a9f83bdd6f0966fb926cb61cb9e13eaec06fb`). The two square-sum source and metadata fixtures match the separate
UnifyWeaver second-case candidate (exact hashes below). Both
`*.rt` fixtures are **hand-written** Rattle-shaped range loops for
Maraca's interpreter, not generated target code or Rattle proofs. Their
explicit sampling domain is 0 through 256 inclusive, independent of the
unbounded Nat contracts. Each loop has at most 256 iterations. At 256
the triangular accumulator is 32896 and the square-sum accumulator is
5625216; the square-sum contract's intermediate product is at most
33751296, within signed i64 on this bounded domain. This arithmetic
observation is not a native target safety certification.

From the repository root (SWI-Prolog):

```prolog
?- use_module(prolog/source_contract_sample).
?- read_file_to_codes('tests/fixtures/source_contract/sum_to.pl', S, [type(binary)]),
   read_file_to_codes('tests/fixtures/source_contract/sum_to.contract', M, [type(binary)]),
   read_file_to_codes('tests/fixtures/source_contract/sum_to.rt', T, [type(binary)]),
   sample_shared_contract(sum_to_pilot, sum_to/2, S, M, T, [5, Slot], Report).
```

The API computes the mathematical recurrence separately, uses Maraca's
existing parser and interpreter for the exact target, and checks its
requires, result, mathematical postcondition and ensures. It returns one
`maraca_contract_sample` containing three byte SHA-256 pins, the input,
both outputs (15 in the example), and the labels
`evidence(finite_interpreter_only)` and
`status(source_proof(not_proved), lowering_proof(not_proved),
target_safety(not_checked), admission(not_admitted))`.
`Slot` stays unbound. Invalid calls, non-pinned bytes, malformed or
over-budget byte lists, non-Nat inputs and inputs above 256 throw
`refused(Reason)`; a panic, nonreturn or mismatch is never successful.
Source and metadata are never parsed, consulted or executed by the
bridge. No client-supplied candidate record is accepted as authority.

The six byte SHA-256 pins (literal UTF-8/LF bytes) are:

| Fixture | SHA-256 |
| --- | --- |
| `sum_to.pl` | `c83a5ddfabf11516977020fc2902ceda85182bf6378920388cc2090d845d583b` |
| `sum_to.contract` | `dfb23ec2f23854085db4a515bb82d7cfb9aa993cc4d9ac4049333cc2824c43c4` |
| `sum_to.rt` | `962eea9c6096166d0be231db841b0ae0a163514b4e873aa56b9779c8a18f2573` |
| `sum_squares_to.pl` | `b5f7f23f1991a9ce068e22a4a95884558979e01a0a5a48d1c9a198f128df9349` |
| `sum_squares_to.contract` | `3dd9f0cd820f6dc1f46c4806f41bdfdf81da99aa21f77fa5bf88bdc4e3b75246` |
| `sum_squares_to.rt` | `40bdb28a0f830b8d5c18838a95bbbd84b5873f902281649846874ccb67735049` |

Run the standalone checks (not wired into CI by this slice):

```sh
swipl --on-error=halt -g run_tests -t halt tests/test_source_contract_sample.pl
```

They enumerate all 257 admitted inputs for each identity (514 cases)
against its pinned source fixture (in a test-only module), the separate
recurrence, the closed form, and Maraca. They also refuse cross-model
substitution of every pin and logical identity. They also check hash/identity/mode/scope/formula changes, hidden
directives, bounded byte traversal and fresh output handling, and
deliberately incorrect target bodies/contracts through the private
sampling mechanics. The evidence says only that this interpreter, this
fixture and this finite set of inputs agreed. It is not a proof of all
Nat inputs, arbitrary source modes, compiled Rattle or machine-code
behavior, source-to-target lowering equivalence, or resource safety.
