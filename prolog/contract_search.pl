:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
% Copyright (c) 2025 John William Creighton (@s243a)
%
% contract_search.pl - counter-example search for generated Rattle contracts
%
% Rattle proves `requires` / `ensures` contracts, but building Rattle needs
% 32 GiB of memory, so the contracts on the .rt code that UnifyWeaver's
% Rattle target generates are not proved yet. This module tests them instead: it runs the
% generated function on many inputs in SWI-Prolog, evaluates each contract on
% those inputs, and reports any input that breaks one. A search can show that
% a contract is wrong; it can't show that one is right.
%
% It reads a small fragment of Rattle and of AnTT, the fragment UnifyWeaver's
% Rattle target emits today, and refuses anything outside it, with
% not_in_fragment(What), so that new generator output is never passed by a
% reader that doesn't understand it. The AnTT is lexed with this repository's
% lexer (antt_syntax.pl), so the tokens are the ones AnTT's own lexer would
% read.
%
% The fragment
%   Rattle: one or more `pub fn name(p: T, ...) -> R`, each after its own
%     `#[...]` attributes, with optional `requires { Term }` and
%     `ensures { Term }`; T is i64 or &[i64], R is i64 or bool (a file with
%     more than one function is searched one function at a time, named by
%     the function(Name) option);
%     statements `let [mut] x: i64 = E;`, `let [mut] x: bool = E;`,
%     `x = E;`, `x += E;`, `x -= E;`,
%     `x *= E;` (only to a `let mut`; parameters and loop variables are
%     immutable), `for &x in xs { ... }`, `for _ in xs { ... }` over a slice,
%     the same over `xs.iter().rev()` (the slice from its last item to its
%     first; kept apart from the slice loop, as rev_for/3),
%     `for i in E..=E { ... }` and `for _ in E..=E { ... }` over an inclusive
%     i64 range (empty when the start is past the end), and a tail
%     expression; E is a name (not `_`), an integer, a negative literal
%     (`-2`, `-` and digits together), `true`, `false`,
%     `E + E`, `E - E`, `E * E`, `(E)`, and for bool values `!E`,
%     `E <= E` and `E == E` (two i64 values, not chained) and `E && E`
%     (short-circuit), with Rust's precedence (`!` binds tightest, then `*`,
%     then `+` and `-`, then `<=` and `==`, then `&&`). The tail expression
%     may also be `if E { E } else { E }`, or a chain of them with
%     `else if` (its last `else` is required, and only the branch taken is
%     evaluated); an `if` anywhere else is refused. A bool is never an
%     operand of arithmetic, nor an i64 of `!`, `&&` or an `if`'s condition;
%     a tail of the wrong type for the return type is refused, and so is an
%     `if` whose branches have different types, or with an operand of the
%     wrong type, an unbound name or a literal outside i64 in either branch,
%     taken or not. All body expressions are checked for types, scope,
%     and literal range before execution, including an empty loop or a
%     short-circuited operand. i64 arithmetic that overflows
%     panics, as Rattle's `+` on i64 does (panics_only_if not Fits 64).
%     A run that takes more than 1000 loop iterations is inconclusive, not
%     a counter-example: under the requires it stops the search with
%     not_in_fragment(loop_out_of_fuel), so it can never count as a clean
%     pass; outside it the input is counted as refused (refused(no_result)).
%   AnTT terms: names, `p.now` (the value behind parameter p), `specs.Name`
%     (a definition in the crate's specs/Lib.antt), integer literals (one of
%     2^32 or more, which the lexer gives without its value, is read from
%     the text; a hex one is refused),
%     `true` and `false` (std.Bool's constructors, in the .rt prelude; a
%     specs file that names one must import it from std.Bool, else
%     not_imported(Name)),
%     application, `λ x y. t` (a binder may be `_`), `+ℤ` and `-ℤ` (infixl
%     65), `*ℤ` (infixl 70), `≤ℤ` (infix 50, not associative), `pos n` (the
%     ℤ literal for a natural number n), `∷`, `[]`, `×` (both hold) and `≡`.
%     The fixities are RattleIntegers.Integer's
%     (logic/semantics/integers/src/Integer.antt, lines 41 to 43, at the
%     pinned commit). In specs/Lib.antt only, also `zero`, `suc n` (from
%     Prim.Native.Nat) and `negsuc n` (from RattleIntegers.Integer, the ℤ
%     -(n + 1)), each refused unless the file imports it; a contract may not
%     name them, as the .rt prelude doesn't. Values are not typed: an ℕ and
%     an ℤ are both integers to the search, so it can't catch a type error.
%     Library names: foldl and foldr (std.List; a contract that names one
%     must import it with `ghost { from std.List use foldl };` or `foldr`,
%     and a specs file that names one with `from std.List use ...`, else
%     not_imported(Name)), with std.List's argument orders,
%     foldl f z (x ∷ xs) = foldl f (f z x) xs and
%     foldr f z (x ∷ xs) = f x (foldr f z xs), and Fits
%     (Rattle.core.specs.Numbers.Int: least bits ≤ℤ n × n ≤ℤ greatest bits,
%     i.e. a signed range).
%   specs/Lib.antt: `from ... use ...` lines, signatures, equations, and
%     `mutual` blocks of them (read as if the block were not there); an
%     equation is `Name pat ... = Term` with patterns name, `_`, [], (x ∷ rest) (x may be
%     `_`), an integer, `zero`, (suc k), (pos k) or (negsuc k) (k may be
%     `_`), and under suc also `zero` or another (suc ...), as in
%     (suc zero) and (suc (suc k)); tried in order. A definition is pure, so
%     its value for first-order arguments it has had before (integers,
%     true, false, lists of them) is reused within one contract's
%     evaluation. Evaluating a contract may apply definitions at
%     most 10000 times, not counting reused values; past that the search
%     stops with not_in_fragment(contract_out_of_fuel) rather than guess.
%
% Inputs: boundary values and random ones. The option i64_range(Lo, Hi)
% keeps every i64 input in Lo..Hi, for a function whose loop runs n times:
% such a contract is then sampled on that range only, and the report says
% nothing about inputs outside it.
%
% A check, for each input whose parameters have the declared types:
%   requires holds  -> the body must not panic (else panic_under_requires;
%                      a generator test that valid inputs don't overflow,
%                      not a promise `#[partial]` makes: Rattle states that
%                      one with `#[never_panics]` or `panics_only_if { ⊥ }`),
%                      ensures must hold (else ensures_violated), and the
%                      result must equal the Prolog source's (else
%                      source_mismatch);
%   requires fails  -> counted; if the body still returns, the requires is
%                      stronger than the code needs on that input (counted as
%                      stronger, a note, not a counter-example).
% The search samples inputs: it shows behaviour on those inputs only. Syntax
% (maraca-pl), sampled behaviour (this module) and proof (a Rattle build) are
% separate claims.
% Counter-examples are shrunk (shorter lists, smaller numbers) before they
% are reported.

:- module(rattle_contract_search, [
    contract_search/4,          % +RtText, +SpecsText, +Options, -source_skipped(Report)
    contract_search/5,          % +RtText, +SpecsText, :Source, +Options, -Report
    classify_input/5,           % +RtText, +SpecsText, :Source, +Args, -Verdict
    rt_function/2,              % +RtText, -fn(Name, Params, Requires, Ensures, Body)
    rt_function/3,              % +RtText, +Name, -Fn (one function of several)
    rt_functions/2,             % +RtText, -Fns
    classify_input/6,           % +RtText, +SpecsText, :Source, +Args, +Options, -Verdict
    i64_range_option/2,         % +Options, -range(Lo, Hi) (checked; whole i64 by default)
    rt_imports/2,               % +RtText, -Imports (the ghost imports, parsed)
    run_function/4,             % +Fn, +Args, +Env0, -Outcome
    eval_contract/5,            % +Specs, +Fn, +Args, +Which, -Holds
    antt_term/2,                % +Text, -Term  (the AnTT term reader)
    specs_defs/2,               % +SpecsText, -Defs
    specs_for_rewrite/3,        % +SpecsText, -Defs, -OperatorStatus
    specs_imports/2,            % +SpecsText, -Imports
    specs_signatures/2          % +SpecsText, -Sigs (sig(Name, TypeTokens))
]).

:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(yall)).
:- use_module(library(option)).
:- use_module(library(random)).
:- use_module(library(assoc)).

:- meta_predicate contract_search(+, +, 2, +, -), classify_input(+, +, 2, +, -),
                  classify_input(+, +, 2, +, +, -).

% The lexer is required: without it no AnTT can be read, and that is a setup
% failure, not text outside the fragment.
:- use_module(antt_syntax, [antt_tokens/3]).

i64_min(-9223372036854775808).
i64_max(9223372036854775807).

fragment_error(What) :- throw(rattle_fragment(not_in_fragment(What))).

%% ============================================================
%% Search
%% ============================================================

%% contract_search(+RtText, +SpecsText, +Options, -source_skipped(Report))
%  Check the contracts alone, stopping at the first counter-example. The
%  wrapper distinguishes this from a search that also compared with the
%  Prolog source, even on an inconclusive run.
contract_search(RtText, SpecsText, Options, source_skipped(Report)) :-
    search(RtText, SpecsText, skip, Options, Report).

%% contract_search(+RtText, +SpecsText, :Source, +Options, -Report)
%  Source is called as call(Source, Args, Result), with Args the function's
%  arguments in parameter order; it gives the Prolog source's result.
%  Options: runs(N) random inputs (default 2000), seed(S) for the random
%  generator (default 1), max_len(L) for lists (default 6), require(Which),
%  the contracts the function must have (default [requires, ensures]; a
%  missing one gives missing_contract(Which)), function(Name), the function
%  to search in a file that has several (a file with one needs none), and
%  i64_range(Lo, Hi), the range every i64 input is drawn from (default the
%  whole i64 range).
%  Report is report(Stats, CounterExamples) or not_in_fragment(What).
%  Stats = stats(Checked, RequiresHeld, RequiresRefused, RequiresStronger);
%  each counter-example is cex(Kind, Args, Detail).
contract_search(RtText, SpecsText, Source, Options, Report) :-
    search(RtText, SpecsText, compare(Source), Options, Report).

search(RtText, SpecsText, Source, Options, Report) :-
    catch(contract_search_(RtText, SpecsText, Source, Options, Report),
          rattle_fragment(R), Report = R).

contract_search_(RtText, SpecsText, Source, Options, report(Stats, Cexs)) :-
    option_function(RtText, Options, Fn),
    option(require(Required), Options, [requires, ensures]),
    check_present(Required, Fn),
    search_scope(RtText, SpecsText, Fn, Specs),
    Fn = fn(_, Params, _, _, _),
    option(runs(Runs), Options, 2000),
    option(seed(Seed), Options, 1),
    option(max_len(MaxLen), Options, 6),
    set_random(seed(Seed)),
    i64_range_option(Options, Range),
    findall(Args, edge_inputs(Range, Params, Args), Edge),
    findall(Args, ( between(1, Runs, _), random_args(Range, Params, MaxLen, Args) ), Random),
    append(Edge, Random, Inputs),
    check_inputs(Inputs, Specs, Fn, Source, s(0,0,0,0,[]), s(N, H, R, S, Found0)),
    Stats = stats(N, H, R, S),
    reverse(Found0, Found1),
    first_per_kind(Found1, Firsts),
    maplist(shrink(Range, Specs, Fn, Source), Firsts, Cexs).

% In standalone mode a later out-of-fuel input must not erase a witness.
% The source-comparing API still searches for the first of each kind.
check_inputs(_, _, _, skip, State, State) :- State = s(_,_,_,_,[_|_]), !.
check_inputs([], _, _, _, State, State).
check_inputs([Args|Rest], Specs, Fn, Source, State0, State) :-
    check_one(Specs, Fn, Source, Args, State0, State1),
    check_inputs(Rest, Specs, Fn, Source, State1, State).

% The function to search: the one named by function(Name), else the file's
% only function.
option_function(RtText, Options, Fn) :-
    (   option(function(Name), Options)
    ->  rt_function(RtText, Name, Fn)
    ;   rt_function(RtText, Fn)
    ).

%% i64_range_option(+Options, -range(Lo, Hi)): the i64_range option, checked
%  (integers, Lo =< Hi, both in i64; else domain_error(i64_range, Lo-Hi)).
i64_range_option(Options, range(Lo, Hi)) :-
    i64_min(Min), i64_max(Max),
    (   memberchk(i64_range(Lo, Hi), Options) -> true ; Lo = Min, Hi = Max ),
    (   integer(Lo), integer(Hi), Min =< Lo, Lo =< Hi, Hi =< Max
    ->  true
    ;   throw(error(domain_error(i64_range, Lo-Hi), context(contract_search/5, _)))
    ).

check_present(Required, fn(_, _, Req, Ens, _)) :-
    (   memberchk(requires, Required), Req == none -> throw(rattle_fragment(missing_contract(requires)))
    ;   memberchk(ensures, Required), Ens == none -> throw(rattle_fragment(missing_contract(ensures)))
    ;   true
    ).

%% classify_input(+RtText, +SpecsText, :Source, +Args, -Verdict)
%  The verdict for one input: held(ok), held(cex(Kind, Detail)),
%  refused(stronger), refused(panics), refused(no_result), or
%  not_in_fragment(What). Args must be a proper list with the declared
%  arity and concrete values in each parameter's i64 or &[i64] domain.
classify_input(RtText, SpecsText, Source, Args, Verdict) :-
    classify_input(RtText, SpecsText, Source, Args, [], Verdict).

%% classify_input(+RtText, +SpecsText, :Source, +Args, +Options, -Verdict)
%  As classify_input/5; Options may name the function, function(Name).
classify_input(RtText, SpecsText, Source, Args, Options, Verdict) :-
    catch(( option_function(RtText, Options, Fn),
            search_scope(RtText, SpecsText, Fn, Specs),
            classify(Specs, Fn, compare(Source), Args, Verdict) ),
          rattle_fragment(R), Verdict = R).

check_one(Specs, Fn, Source, Args, s(N0,H0,R0,S0,F0), s(N,H,R,S,F)) :-
    N is N0 + 1,
    classify(Specs, Fn, Source, Args, Verdict),
    (   Verdict = held(ok)            -> H is H0+1, R = R0, S = S0, F = F0
    ;   Verdict = held(cex(K, D))     -> H is H0+1, R = R0, S = S0, F = [cex(K, Args, D)|F0]
    ;   Verdict = refused(stronger)   -> H = H0, R is R0+1, S is S0+1, F = F0
    ;   Verdict = refused(_)          -> H = H0, R is R0+1, S = S0, F = F0
    ).

% Check both contracts before running any input. An empty fold can leave a
% lambda unevaluated, and requires can exclude every input to ensures.
search_scope(RtText, SpecsText, fn(_, Params, Req, Ens, _), Specs) :-
    check_binders(Params),
    read_specs(SpecsText, search, Specs),
    rt_imports(RtText, Imports),
    Scope = scope(contract, Specs, Imports),
    check_clause(Req, Params, Scope),
    check_clause(Ens, [param(result, local)|Params], Scope).

check_clause(none, _, _) :- !.
check_clause(Text, Env, Scope) :-
    antt_term(Text, Term),
    check_term(Term, Env, Scope).

%% classify(+Specs, +Fn, +Source, +Args, -Verdict)
%  Source is skip or compare(Goal), also while shrinking a counter-example.
classify(Specs, Fn, Source, Args, Verdict) :-
    run_function(Fn, Args, [], Outcome),
    eval_contract(Specs, Fn, Args, requires, Req),
    (   Req == true
    ->  (   Outcome = panic(Why)
        ->  Verdict = held(cex(panic_under_requires, Why))
        ;   Outcome = no_result(_)
        ->  fragment_error(loop_out_of_fuel)
        ;   Outcome = returned(Result),
            eval_contract(Specs, Fn, Args, ensures(Result), Ens),
            (   Ens \== true
            ->  Verdict = held(cex(ensures_violated, result(Result)))
            ;   Source = compare(Goal), source_result(Goal, Args, Expected),
                Expected \== Result
            ->  Verdict = held(cex(source_mismatch, result(Result, source(Expected))))
            ;   Verdict = held(ok)
            )
        )
    ;   Outcome = returned(_)
    ->  Verdict = refused(stronger)
    ;   Outcome = no_result(_)
    ->  Verdict = refused(no_result)
    ;   Verdict = refused(panics)
    ).

source_result(Source, Args, Result) :-
    (   catch(call(Source, Args, R), E, (R = raised(E)))
    ->  Result = R
    ;   Result = failed
    ).

first_per_kind([], []).
first_per_kind([C|Cs], [C|Rest]) :-
    C = cex(K, _, _),
    exclude_kind(K, Cs, Others),
    first_per_kind(Others, Rest).

exclude_kind(_, [], []).
exclude_kind(K, [C|Cs], Out) :-
    ( C = cex(K, _, _) -> Out = Out1 ; Out = [C|Out1] ),
    exclude_kind(K, Cs, Out1).

%% shrink(+Range, +Specs, +Fn, +Source, +Cex0, -Cex): greedy, keeps the kind.
shrink(Range, Specs, Fn, Source, cex(K, Args0, D0), Cex) :-
    (   smaller(Args0, Args1),
        args_in_range(Range, Args1),
        shrink_verdict(Specs, Fn, Source, Args1, held(cex(K, D1)))
    ->  shrink(Range, Specs, Fn, Source, cex(K, Args1, D1), Cex)
    ;   Cex = cex(K, Args0, D0)
    ).

% A shorter candidate can exhaust the loop fuel even when the original
% input returned. Keep the concrete witness if that candidate can't run.
shrink_verdict(Specs, Fn, Source, Args, Verdict) :-
    catch(classify(Specs, Fn, Source, Args, Verdict), rattle_fragment(_), fail).

args_in_range(range(Lo, Hi), Args) :-
    forall(( member(A, Args), integer(A) ), ( A >= Lo, A =< Hi )).

% One step smaller: drop a list element, or move one integer toward 0.
smaller(Args0, Args) :-
    nth0(I, Args0, A0, Rest),
    smaller_value(A0, A),
    nth0(I, Args, A, Rest).

smaller_value(L0, L) :- is_list(L0), select(_, L0, L).
smaller_value(L0, L) :- is_list(L0), nth0(I, L0, X0, R), smaller_int(X0, X), nth0(I, L, X, R).
smaller_value(X0, X) :- integer(X0), smaller_int(X0, X).

smaller_int(X0, X) :-
    X0 =\= 0,
    member(X, [0, 1, -1]), abs(X) < abs(X0).
smaller_int(X0, X) :- abs(X0) > 1, X is X0 // 2.

%% ============================================================
%% Inputs
%% ============================================================

boundary(V) :-
    i64_min(Min), i64_max(Max),
    Min1 is Min+1, Max1 is Max-1, Half is 1 << 62, NHalf is -Half,
    member(V, [0, 1, -1, 2, -2, Max, Min, Max1, Min1, Half, NHalf]).

% Every combination of small lists and seeds from a few boundary values.
% With an i64 range, the boundary values outside it are left out and the
% range's own ends are added.
edge_inputs(Range, Params, Args) :-
    maplist(edge_value(Range), Params, Args).

edge_value(Range, param(_, i64), V) :-
    Range = range(Lo, Hi),
    i64_min(Min), i64_max(Max),
    (   Lo == Min, Hi == Max -> Ends = []
    ;   Lo1 is Lo + 1, Hi1 is Hi - 1, Ends = [Lo, Lo1, Hi1, Hi]
    ),
    findall(X, ( member(X, [0, 1, -1, 9223372036854775807, -9223372036854775808|Ends]),
                 X >= Lo, X =< Hi ), Xs0),
    list_to_set(Xs0, Xs),                % in this order, as before the range
    member(V, Xs).
edge_value(_, param(_, slice(i64)), L) :-
    member(L, [[], [1], [-1], [1,-1], [-1,1], [9223372036854775807],
               [-9223372036854775808], [9223372036854775807, -9223372036854775808]]).

random_args(Range, Params, MaxLen, Args) :-
    maplist(random_value(Range, MaxLen), Params, Args).

random_value(range(Lo, Hi), _, param(_, i64), V) :- random_i64_in(Lo, Hi, V).
random_value(_, MaxLen, param(_, slice(i64)), L) :-
    random_between(0, MaxLen, N),
    length(L, N),
    maplist(random_i64, L).

% An i64 in Lo..Hi: a boundary value in the range, a small one, or any.
random_i64_in(Lo, Hi, V) :-
    i64_min(Min), i64_max(Max),
    (   Lo == Min, Hi == Max
    ->  random_i64(V)
    ;   random_between(1, 10, K),
        findall(B, ( ( boundary(B) ; member(B, [Lo, Hi]) ), B >= Lo, B =< Hi ), Bs),
        SLo is max(Lo, -100), SHi is min(Hi, 100),
        (   K =< 3, Bs \== [] -> random_member(V, Bs)
        ;   K =< 7, SLo =< SHi -> random_between(SLo, SHi, V)
        ;   random_between(Lo, Hi, V)
        )
    ).

random_i64(V) :-
    random_between(1, 10, K),
    i64_min(Min), i64_max(Max),
    (   K =< 3 -> findall(B, boundary(B), Bs), random_member(V, Bs)
    ;   K =< 7 -> random_between(-100, 100, V)
    ;   random_between(Min, Max, V)
    ).

%% ============================================================
%% Rattle fragment: reading
%% ============================================================

%% rt_function(+RtText, -fn(Name, Params, Requires, Ensures, Body))
%  Requires and Ensures are AnTT term text, or none. The file must have one
%  function; a file with several gives not_in_fragment(functions(Names)), and
%  one function is read by name with rt_function/3.
rt_function(Text, Fn) :-
    rt_functions(Text, Fns),
    (   Fns = [Fn] -> true
    ;   findall(N, member(fn(N, _, _, _, _), Fns), Ns),
        fragment_error(functions(Ns))
    ).

%% rt_function(+RtText, +Name, -Fn): the function named Name.
rt_function(Text, Name, Fn) :-
    rt_functions(Text, Fns),
    (   memberchk(fn(Name, _, _, _, _), Fns)
    ->  Fn = fn(Name, _, _, _, _), memberchk(Fn, Fns)
    ;   fragment_error(no_function(Name))
    ).

%% rt_functions(+RtText, -Fns): every function, in file order. Two with one
%  name are refused.
rt_functions(Text, Fns) :-
    rt_parse(Text, _, Fns),
    findall(N, member(fn(N, _, _, _, _), Fns), Ns),
    (   msort(Ns, S), sort(Ns, S) -> true
    ;   fragment_error(duplicate_function)
    ).

%% rt_imports(+RtText, -Imports): the ghost imports, as import(Module, Name),
%  read by the same parse as the function (comments stripped first).
rt_imports(Text, Imports) :- rt_parse(Text, Imports, _).

rt_parse(Text, Imports, Fns) :-
    ( string(Text) -> string_codes(Text, Cs0) ; atom_codes(Text, Cs0) ),
    strip_line_comments(Cs0, Cs),
    (   phrase(rt_file(Imports, Fns), Cs)
    ->  true
    ;   fragment_error(rt_file)
    ).

strip_line_comments([], []).
strip_line_comments([0'/, 0'/|Cs], Out) :- !,
    ( append(_, [0'\n|Rest], Cs) -> Out = [0'\n|Out1], strip_line_comments(Rest, Out1) ; Out = [] ).
strip_line_comments([C|Cs], [C|Out]) :- strip_line_comments(Cs, Out).

rt_file(Imports, [Fn|Fns]) --> ws, ghosts(Imports), attrs, rt_fn(Fn), ws, rt_fns(Fns).

rt_fns([Fn|Fns]) --> attrs, rt_fn(Fn), !, ws, rt_fns(Fns).
rt_fns([]) --> [].

% `ghost { from std.List use foldl };` and the same for foldr - only those
% imports are understood.
ghosts(['import'('std.List', F)|Is]) -->
    "ghost", ws, "{", ws, "from", ws1, "std.List", ws1, "use", ws1, ghost_fold(F), ws, "}", ws, ";", ws, !,
    ghosts(Is).
ghosts([]) --> [].

ghost_fold(foldl) --> "foldl", \+ id_char.
ghost_fold(foldr) --> "foldr", \+ id_char.

attrs --> "#[", attr_name(_), "]", !, ws, attrs.
attrs --> [].

attr_name(N) --> ident(N), { memberchk(N, [partial]) -> true ; fragment_error(attribute(N)) }.

rt_fn(fn(Name, Params, Req, Ens, Body)) -->
    ( "pub", ws1 -> [] ; [] ),
    "fn", ws1, ident(Name), ws, "(", ws, params(Params), ws, ")", ws,
    "->", ws, ret_type(Ret), ws,
    contract(requires, Req), contract(ensures, Ens),
    "{", ws, stmts(Body), ws, "}",
    { check_tail_type(Params, Ret, Body) }.

ret_type(i64) --> "i64", \+ id_char, !.
ret_type(bool) --> "bool", \+ id_char, !.
ret_type(_) --> rt_type(T), { fragment_error(return_type(T)) }.

% The type of the tail expression, where the reader can tell it, must be the
% return type: a bool function can't return an i64, nor the other way.
check_tail_type(Params, Ret, Body) :-
    findall(N-T, member(param(N, T), Params), Env0),
    (   tail_type(Body, Env0, T), T \== unknown, T \== Ret
    ->  fragment_error(return_type_mismatch(Ret, T))
    ;   true
    ).

tail_type([tail(E)], Env, T) :- !, expr_type(E, Env, T).
tail_type([let(N, _, _)|Ss], Env, T) :- !, tail_type(Ss, [N-i64|Env], T).
tail_type([let(N, _, Ty, _)|Ss], Env, T) :- !, tail_type(Ss, [N-Ty|Env], T).
tail_type([_|Ss], Env, T) :- tail_type(Ss, Env, T).

% The structural reader above also serves the symbolic rewrite matcher,
% whose existing non-match diagnostics must be preserved. For a *concrete*
% run, check the entire existing body fragment before execution: Rust/Rattle
% checks types and names even in empty loops or short-circuited operands.
% Do not evaluate arithmetic here; an untaken expression may overflow if run.
check_body_before_run(Params, Body) :-
    findall(N-T, member(param(N, T), Params), Types),
    findall(mutability(N, imm), member(param(N, _), Params), Mutability),
    append(Types, Mutability, Env),
    static_stmts(Body, Env, TailType),
    (   TailType == none -> fragment_error(no_tail_expression)
    ;   memberchk(TailType, [i64, bool]) -> true
    ;   fragment_error(return_type(TailType))
    ).

% Environments use first-name lookup just as the interpreter does, including
% lexical shadowing. Bindings introduced in a loop body do not escape it.
static_stmts([], _, none).
static_stmts([tail(E)], Env, T) :- !, checked_expr_type(E, Env, T).
static_stmts([S|Ss], Env0, T) :-
    static_stmt(S, Env0, Env),
    static_stmts(Ss, Env, T).

static_stmt(let(N, M, E), Env, [N-i64, mutability(N, M)|Env]) :-
    expect_expr_type(E, Env, i64, type_error(let(N))).
static_stmt(let(N, M, bool, E), Env, [N-bool, mutability(N, M)|Env]) :-
    expect_expr_type(E, Env, bool, type_error(let(N))).
static_stmt(assign(N, Op, E), Env, Env) :-
    static_name(N, Env, T),
    (   memberchk(mutability(N, M), Env), M == mut -> true
    ;   fragment_error(assign_to_immutable(N))
    ),
    (   Op == set -> expect_expr_type(E, Env, T, type_error(assign(N)))
    ;   T == i64 -> expect_expr_type(E, Env, i64, non_integer_operands(Op))
    ;   fragment_error(non_integer_operands(Op))
    ).
static_stmt(for(X, Xs, Body), Env, Env) :-
    static_slice_loop(X, Xs, Body, Env).
static_stmt(rev_for(X, Xs, Body), Env, Env) :-
    static_slice_loop(X, Xs, Body, Env).
static_stmt(range_for(X, Lo, Hi, Body), Env, Env) :-
    expect_expr_type(Lo, Env, i64, range_bound_type),
    expect_expr_type(Hi, Env, i64, range_bound_type),
    static_loop_body(X, Body, Env).

static_slice_loop(X, Xs, Body, Env) :-
    static_name(Xs, Env, T),
    ( T == slice(i64) -> true ; fragment_error(for_over_non_slice(Xs)) ),
    static_loop_body(X, Body, Env).

static_loop_body(X, Body, Env) :-
    ( X == '_' -> Inner = Env ; Inner = [X-i64, mutability(X, imm)|Env] ),
    static_stmts(Body, Inner, T),
    ( T == none -> true ; fragment_error(tail_expression_in_loop) ).

static_name(N, Env, T) :-
    ( memberchk(N-T0, Env) -> T = T0 ; fragment_error(unbound(N)) ).

checked_expr_type(E, Env, T) :-
    forall(sub_expr(E, Sub), check_static(Sub, Env)),
    expr_type(E, Env, T).

expect_expr_type(E, Env, Want, Why) :-
    checked_expr_type(E, Env, T),
    ( T == Want -> true ; fragment_error(Why) ).

expr_type(int(_), _, i64).
expr_type(bool(_), _, bool).
expr_type(var(N), Env, T) :- ( memberchk(N-T0, Env) -> T = T0 ; T = unknown ).
expr_type(op(_, _, _), _, i64).
expr_type(not(_), _, bool).
expr_type(le(_, _), _, bool).
expr_type(and(_, _), _, bool).
expr_type(eq(_, _), _, bool).
expr_type(if(C, A, B), Env, T) :-
    % Only one branch runs, so what running it would refuse is refused here in
    % both: an operand of the wrong type, a name that isn't bound, and a
    % literal outside i64 (dot's review of d58dd4d).
    forall(sub_expr(if(C, A, B), E), check_static(E, Env)),
    expr_type(C, Env, TC),
    ( TC == bool -> true ; fragment_error(if_condition_type(TC)) ),
    expr_type(A, Env, TA), expr_type(B, Env, TB),
    (   TA == TB -> T = TA ; fragment_error(if_branch_types(TA, TB)) ).

sub_expr(E, E).
sub_expr(T, E) :-
    compound(T), T \= var(_), T \= int(_), T \= bool(_),
    T =.. [_|As], member(A, As), compound(A), sub_expr(A, E).

check_static(var(N), Env) :- !, ( memberchk(N-_, Env) -> true ; fragment_error(unbound(N)) ).
check_static(int(I), _) :- !,
    i64_min(Min), i64_max(Max),
    ( I >= Min, I =< Max -> true ; fragment_error(literal_outside_i64(I)) ).
check_static(op(Op, L, R), Env) :- !, operand_types([L, R], i64, Env, non_integer_operands(Op)).
check_static(le(L, R), Env) :- !, operand_types([L, R], i64, Env, non_integer_operands(le)).
check_static(eq(L, R), Env) :- !, operand_types([L, R], i64, Env, non_integer_operands(eq)).
check_static(and(L, R), Env) :- !, operand_types([L, R], bool, Env, non_bool_operand(and)).
check_static(not(E), Env) :- !, operand_types([E], bool, Env, non_bool_operand(not)).
check_static(_, _).

%% operand_types(+Es, +T, +Env, +Why): every operand has type T, else Why. An
%  unbound name's type is unknown; it has its own refusal above.
operand_types(Es, T, Env, Why) :-
    (   member(E, Es), expr_type(E, Env, TE), TE \== unknown, TE \== T
    ->  fragment_error(Why)
    ;   true
    ).

contract(Word, Text) -->
    { atom_codes(Word, Ws) }, Ws, ws, "{", !, balanced(Cs), "}", ws,
    { string_codes(Text, Cs) }.
contract(_, none) --> [].

balanced([]) --> [].
balanced([0'{|Cs]) --> "{", !, balanced(In), "}", { append(In, [0'}|Rest], Cs) }, balanced(Rest).
balanced([C|Cs]) --> [C], { C \== 0'}, C \== 0'{ }, balanced(Cs).

params([P|Ps]) --> param(P), ws, ( "," -> ws, params(Ps) ; { Ps = [] } ).
params([]) --> [].

param(param(N, T)) --> ident(N), ws, ":", ws, rt_type(T).

rt_type(i64) --> "i64", !.
rt_type(slice(i64)) --> "&[", ws, "i64", ws, "]", !.
rt_type(_) --> { fragment_error(type) }.

stmts([S|Ss]) --> stmt(S), !, ws, ( { S = tail(_) } -> { Ss = [] } ; stmts(Ss) ).
stmts([]) --> [].

stmt(L) --> "let", ws1, ( "mut", ws1 -> { M = mut } ; { M = imm } ), ident(N),
    { keyword(N) -> fragment_error(keyword(N)) ; true },
    ws, ":", ws, let_type(T), ws, "=", ws, bexpr(E), ws, ";",
    { T == i64 -> L = let(N, M, E) ; L = let(N, M, T, E) }.
stmt(S) --> "for", ws1, for_pat(P), ws1, "in", ws1, for_rest(P, S).
stmt(assign(N, Op, E)) --> ident(N), { \+ keyword(N) }, ws, assign_op(Op), ws, bexpr(E), ws, ";".
stmt(tail(E)) --> if_expr(E), !, ws, peek_close.
stmt(tail(E)) --> bexpr(E), ws, peek_close.

% `if C { A } else { B }` or `if C { A } else if ...`, as the tail only:
% if(C, A, B). Each block is one expression.
if_expr(if(C, A, B)) -->
    "if", ws1, bexpr(C), ws, if_block(A), ws, "else", \+ id_char, ws,
    ( if_expr(B) -> [] ; if_block(B) ).

if_block(E) --> "{", ws, bexpr(E), ws, "}".

% An i64 let is let(N, M, E), as before bool values were read; a bool let is
% let(N, M, bool, E).
let_type(i64) --> "i64", \+ id_char, !.
let_type(bool) --> "bool", \+ id_char, !.

peek_close, "}" --> "}".

% Over a slice, `&x` binds each item and `_` binds nothing; over an inclusive
% range, `i` binds each index and `_` binds nothing. A slice loop is
% for(X, Xs, Body) and a range loop range_for(X, Lo, Hi, Body), X being '_'
% for `_`; `&i` over a range and `x` over a slice are refused. Over
% `xs.iter().rev()` the loop is rev_for(X, Xs, Body), with the slice
% patterns; no other method chain is read.
for_pat(ref(X)) --> "&", !, ident(X), { X == '_' -> fragment_error(for_pattern('&_')) ; true }.
for_pat(wild) --> "_", \+ id_char, !.
for_pat(bind(X)) --> ident(X), { keyword(X) -> fragment_error(keyword(X)) ; true }.

for_rest(P, range_for(X, Lo, Hi, Body)) -->
    expr(Lo), ws, "..=", !, ws, expr(Hi), ws, "{", ws, stmts(Body), ws, "}",
    { range_pat(P, X) }.
for_rest(P, rev_for(X, Xs, Body)) -->
    ident(Xs), ".iter().rev()", !, ws, "{", ws, stmts(Body), ws, "}",
    { slice_pat(P, X) }.
for_rest(P, for(X, Xs, Body)) -->
    ident(Xs), ws, "{", ws, stmts(Body), ws, "}",
    { slice_pat(P, X) }.

range_pat(bind(X), X).
range_pat(wild, '_').
range_pat(ref(X), _) :- fragment_error(for_pattern(ref_over_range(X))).

slice_pat(ref(X), X).
slice_pat(wild, '_').
slice_pat(bind(X), _) :- fragment_error(for_pattern(bind_over_slice(X))).

id_char --> [C], { code_type(C, csym) }.

assign_op(add) --> "+=".
assign_op(sub) --> "-=".
assign_op(mul) --> "*=".
assign_op(set) --> "=", \+ "=".

keyword(K) :- memberchk(K, [let, for, in, mut, fn, pub, while, loop, if, else, match, return, true, false]).

% bexpr is a whole expression: `&&` over comparisons over sums. A range's
% ends are sums (expr), as `..=` takes them.
bexpr(E) --> cmp_expr(C), bexpr_rest(C, E).
bexpr_rest(L, E) --> ws, "&&", !, ws, cmp_expr(R), bexpr_rest(and(L, R), E).
bexpr_rest(E, E) --> [].
cmp_expr(E) --> expr(L),
    (   ws, cmp_op(Op)
    ->  ws, expr(R), { E =.. [Op, L, R] },
        ( ws, cmp_op(_) -> { fragment_error(chained_comparison) } ; [] )
    ;   { E = L }
    ).
cmp_op(le) --> "<=", \+ "=".
cmp_op(eq) --> "==", \+ "=".

expr(E) --> term(T), expr_rest(T, E).
expr_rest(L, E) --> ws, "+", \+ "=", !, ws, term(R), expr_rest(op(add, L, R), E).
expr_rest(L, E) --> ws, "-", \+ "=", !, ws, term(R), expr_rest(op(sub, L, R), E).
expr_rest(E, E) --> [].
term(T) --> factor(F), term_rest(F, T).
term_rest(L, T) --> ws, "*", \+ "=", !, ws, factor(R), term_rest(op(mul, L, R), T).
term_rest(T, T) --> [].
factor(int(I)) --> digits(Ds), !, { number_codes(I, Ds) }.
% A negative literal, `-` and its digits together (`acc * -2`). Rust reads it
% as the negation of a literal, and rustc takes -9223372036854775808 too.
% Negation of anything else is not read.
factor(int(I)) --> "-", digits(Ds), !, { number_codes(I0, Ds), I is -I0 }.
factor(E) --> "(", !, ws, bexpr(E), ws, ")".
factor(not(E)) --> "!", \+ "=", !, ws, factor(E).
factor(bool(true)) --> "true", \+ id_char, !.
factor(bool(false)) --> "false", \+ id_char, !.
factor(var(N)) --> ident(N), { keyword(N) -> fragment_error(keyword(N)) ; N == '_' -> fragment_error(wild_in_expression) ; true }.

ident(N) --> [C], { code_type(C, csymf) }, idrest(Cs), { atom_codes(N, [C|Cs]) }.
idrest([C|Cs]) --> [C], { code_type(C, csym) }, !, idrest(Cs).
idrest([]) --> [].

digits([D|Ds]) --> [D], { code_type(D, digit) }, digits0(Ds).
digits0([D|Ds]) --> [D], { code_type(D, digit) }, !, digits0(Ds).
digits0([]) --> [].

ws --> [C], { code_type(C, space) }, !, ws.
ws --> [].
ws1 --> [C], { code_type(C, space) }, ws.

%% ============================================================
%% Rattle fragment: running
%% ============================================================

%% run_function(+Fn, +Args, +Env0, -Outcome): returned(IntOrBool), panic(Why), or
%  no_result(Steps) when its loops take more than Steps iterations.
run_function(fn(_, Params, _, _, Body), Args, Env0, Outcome) :-
    check_arguments(Params, Args),
    check_body_before_run(Params, Body),
    bind_params(Params, Args, Env0, Env),
    loop_fuel(Fuel),
    b_setval(rattle_loop_fuel, Fuel),
    catch(( run_stmts(Body, Env, _, R),
            ( R = ret(V) -> Outcome = returned(V) ; fragment_error(no_tail_expression) ) ),
          Ball, run_outcome(Ball, Fuel, Outcome)).

run_outcome(rattle_panic(Why), _, panic(Why)) :- !.
run_outcome(rattle_out_of_fuel, Fuel, no_result(Fuel)) :- !.
run_outcome(Ball, _, _) :- throw(Ball).

loop_fuel(1000).

use_loop_fuel :-
    b_getval(rattle_loop_fuel, F0),
    (   F0 =< 0 -> throw(rattle_out_of_fuel) ; F is F0 - 1, b_setval(rattle_loop_fuel, F) ).

% Check the entire input domain before evaluating the body or contracts.
% A Prolog integer can fit an intermediate product (e.g. 0 * x) even when x
% is not an i64. That is a malformed invocation, not a Rattle counterexample
% or a valid input refused by requires. Do not bind variables to make it fit.
check_arguments(Params, Args) :-
    ( is_list(Args) -> true ; fragment_error(input_arguments) ),
    length(Params, Expected), length(Args, Actual),
    ( Expected =:= Actual -> true ; fragment_error(input_arity(Expected, Actual)) ),
    maplist(check_argument, Params, Args).

check_argument(param(Name, Type), Arg) :-
    ( input_value(Type, Arg) -> true ; fragment_error(input_type(Name, Type)) ).

input_value(i64, N) :-
    integer(N), i64_min(Min), i64_max(Max), Min =< N, N =< Max.
input_value(slice(i64), Items) :-
    is_list(Items), maplist(input_value(i64), Items).

bind_params([], [], Env, Env).
bind_params([param(N, _)|Ps], [A|As], Env0, Env) :-
    bind_params(Ps, As, [N=A, mutability(N, imm)|Env0], Env).

run_stmts([], Env, Env, none).
run_stmts([S|Ss], Env0, Env, R) :-
    run_stmt(S, Env0, Env1, R1),
    ( R1 = ret(_) -> Env = Env1, R = R1 ; run_stmts(Ss, Env1, Env, R) ).

run_stmt(let(N, M, E), Env, [N=V, mutability(N, M)|Env], none) :-
    eval_expr(E, Env, V),
    ( integer(V) -> true ; fragment_error(type_error(let(N))) ).
run_stmt(let(N, M, bool, E), Env, [N=V, mutability(N, M)|Env], none) :-
    eval_expr(E, Env, V),
    ( is_bool(V) -> true ; fragment_error(type_error(let(N))) ).
run_stmt(assign(N, Op, E), Env0, Env, none) :-
    lookup(N, Env0, Old),
    (   memberchk(mutability(N, M), Env0), M == mut -> true ; fragment_error(assign_to_immutable(N)) ),
    eval_expr(E, Env0, V),
    (   Op == set
    ->  ( same_kind(Old, V) -> New = V ; fragment_error(type_error(assign(N))) )
    ;   i64_op(Op, Old, V, New)
    ),
    set_var(N, New, Env0, Env).
run_stmt(for(X, Xs, Body), Env0, Env, none) :-
    lookup(Xs, Env0, List),
    ( is_list(List) -> true ; fragment_error(for_over_non_slice(Xs)) ),
    foldl(run_iteration(X, Body), List, Env0, Env).
run_stmt(rev_for(X, Xs, Body), Env0, Env, none) :-
    lookup(Xs, Env0, List),
    ( is_list(List) -> true ; fragment_error(for_over_non_slice(Xs)) ),
    reverse(List, Reversed),
    foldl(run_iteration(X, Body), Reversed, Env0, Env).
run_stmt(range_for(X, LoE, HiE, Body), Env0, Env, none) :-
    eval_expr(LoE, Env0, Lo),
    eval_expr(HiE, Env0, Hi),
    run_range(Lo, Hi, X, Body, Env0, Env).
run_stmt(tail(E), Env, Env, ret(V)) :- eval_expr(E, Env, V).

% Lo..=Hi, lazily: an i64 range can be far too long to list.
run_range(Lo, Hi, X, Body, Env0, Env) :-
    (   Lo > Hi
    ->  Env = Env0
    ;   run_iteration(X, Body, Lo, Env0, Env1),
        Next is Lo + 1,
        run_range(Next, Hi, X, Body, Env1, Env)
    ).

% Each iteration binds X afresh (nothing for `_`); names let inside the body
% go out of scope. Slice loops are bounded by the slice; they count against
% the fuel too.
run_iteration(X, Body, Item, Env0, Env) :-
    use_loop_fuel,
    (   X == '_' -> Env0b = Env0 ; Env0b = [X=Item, mutability(X, imm)|Env0] ),
    run_stmts(Body, Env0b, Env1, R),
    ( R == none -> true ; fragment_error(tail_expression_in_loop) ),
    length(Env0, N0), length(Env1, N1), Drop is N1 - N0,
    length(Inner, Drop), append(Inner, Env, Env1).

eval_expr(int(I), _, I) :- check_fits(literal, I).
eval_expr(bool(B), _, B).
eval_expr(var(N), Env, V) :- lookup(N, Env, V).
eval_expr(op(Op, L, R), Env, V) :-
    eval_expr(L, Env, A), eval_expr(R, Env, B), i64_op(Op, A, B, V).
eval_expr(not(E), Env, V) :-
    eval_expr(E, Env, A),
    (   A == true -> V = false
    ;   A == false -> V = true
    ;   fragment_error(non_bool_operand(not))
    ).
eval_expr(le(L, R), Env, V) :-
    eval_expr(L, Env, A), eval_expr(R, Env, B),
    (   integer(A), integer(B) -> ( A =< B -> V = true ; V = false )
    ;   fragment_error(non_integer_operands(le))
    ).
eval_expr(eq(L, R), Env, V) :-
    eval_expr(L, Env, A), eval_expr(R, Env, B),
    (   integer(A), integer(B) -> ( A =:= B -> V = true ; V = false )
    ;   fragment_error(non_integer_operands(eq))
    ).
% Only the branch taken is evaluated, as in Rust.
eval_expr(if(C, A, B), Env, V) :-
    eval_expr(C, Env, CV),
    (   CV == true -> eval_expr(A, Env, V)
    ;   CV == false -> eval_expr(B, Env, V)
    ;   fragment_error(non_bool_condition)
    ).
% && evaluates its right side only when its left is true, as Rust's does.
eval_expr(and(L, R), Env, V) :-
    eval_expr(L, Env, A),
    (   A == false -> V = false
    ;   A == true
    ->  eval_expr(R, Env, B),
        ( is_bool(B) -> V = B ; fragment_error(non_bool_operand(and)) )
    ;   fragment_error(non_bool_operand(and))
    ).

is_bool(V) :- ( V == true ; V == false ), !.

same_kind(A, B) :- integer(A), integer(B), !.
same_kind(A, B) :- is_bool(A), is_bool(B).

i64_op(add, A, B, V) :- integer(A), integer(B), !, V is A + B, check_fits(add, V).
i64_op(sub, A, B, V) :- integer(A), integer(B), !, V is A - B, check_fits(sub, V).
i64_op(mul, A, B, V) :- integer(A), integer(B), !, V is A * B, check_fits(mul, V).
i64_op(Op, _, _, _) :- fragment_error(non_integer_operands(Op)).

check_fits(Op, V) :-
    i64_min(Min), i64_max(Max),
    ( V >= Min, V =< Max -> true ; throw(rattle_panic(overflow(Op))) ).

% Parameters and loop variables are immutable: they get no mutability(_, mut).
% The first binding of a name shadows later ones, mutability included.
lookup(N, Env, V) :- ( memberchk(N=V0, Env) -> V = V0 ; fragment_error(unbound(N)) ).

set_var(N, V, [N=_|Env], [N=V|Env]) :- !.
set_var(N, V, [B|Env0], [B|Env]) :- set_var(N, V, Env0, Env).
set_var(N, _, [], _) :- fragment_error(unbound(N)).

%% ============================================================
%% AnTT fragment: terms
%% ============================================================

% Parsed terms: n(Name), param(P) for p.now, spec(Name), num(I),
% app(F, A), lam(X, T), bin(Op, L, R) with Op in plus, minus, times, cons,
% both, equiv. A `_` binder is lam('_', T).

antt_term(Text, Term) :-
    (   antt_tokens(term, Text, Toks0), is_list(Toks0)
    ->  true
    ;   fragment_error(antt_lex(Text))
    ),
    resolved_kinds(Text, Toks0, Toks1),
    exclude(layout_tok, Toks1, Toks),
    (   phrase(t_equiv(Term), Toks) -> true ; fragment_error(antt_term(Text)) ).

tok_kind(T, K) :- arg(1, T, K).

% The lexer gives a literal of 2^32 or more as `bignum`, without its value
% (maraca-pl's antt_syntax.pl, num_kind/3). Its value is read back from the
% text at the token's line and column: decimal digits, `_` allowed between
% them; anything else (a hex literal) is refused.
resolved_kinds(Text, Toks, Kinds) :-
    (   memberchk(k(bignum, _, _), Toks)
    ->  ( string(Text) -> T = Text ; atom_string(Text, T) ),
        split_string(T, "\n", "", Lines),
        maplist(resolved_kind(Lines), Toks, Kinds)
    ;   maplist(tok_kind, Toks, Kinds)
    ).

resolved_kind(Lines, k(bignum, L, C), num(V, true)) :- !,
    (   nth1(L, Lines, Line),
        sub_string(Line, C, _, 0, Rest),
        string_codes(Rest, Cs),
        phrase(big_digits(Ds), Cs, After),
        \+ ( After = [A|_], code_type(A, csym) ),
        Ds \== [],
        number_codes(V, Ds)
    ->  true
    ;   fragment_error(bignum_literal(L, C))
    ).
resolved_kind(_, T, K) :- tok_kind(T, K).

big_digits([D|Ds]) --> [D], { code_type(D, digit) }, !, big_digits_rest(Ds).
big_digits_rest(Ds) --> "_", [D], { code_type(D, digit) }, !, { Ds = [D|Ds1] }, big_digits_rest(Ds1).
big_digits_rest([D|Ds]) --> [D], { code_type(D, digit) }, !, big_digits_rest(Ds).
big_digits_rest([]) --> [].
layout_tok(K) :- memberchk(K, [vopen, vsep, vclose]).

% Lowest to highest: ≡, ×, ∷ (right), ≤ℤ (50, not associative), +ℤ and -ℤ
% (left, 65), *ℤ (left, 70), application.
t_equiv(T) --> t_both(L), ( [name('≡')] -> t_both(R), { T = bin(equiv, L, R) } ; { T = L } ).
t_both(T) --> t_cons(L), ( [rw('×')] -> t_both(R), { T = bin(both, L, R) } ; { T = L } ).
t_cons(T) --> t_le(L), ( [name('∷')] -> t_cons(R), { T = bin(cons, L, R) } ; { T = L } ).
t_le(T) --> t_plus(L),
    (   [name('≤ℤ')]
    ->  t_plus(R), { T = bin(le, L, R) },
        ( [name('≤ℤ')] -> { fragment_error(non_associative('≤ℤ')) } ; [] )
    ;   { T = L }
    ).
t_plus(T) --> t_times(L), t_plus_rest(L, T).
t_plus_rest(L, T) --> [name(N)], { add_op(N, Op) }, !, t_times(R), t_plus_rest(bin(Op, L, R), T).
t_plus_rest(T, T) --> [].
t_times(T) --> t_app(L), t_times_rest(L, T).
t_times_rest(L, T) --> [name('*ℤ')], !, t_app(R), t_times_rest(bin(times, L, R), T).
t_times_rest(T, T) --> [].

add_op('+ℤ', plus).
add_op('-ℤ', minus).
t_app(T) --> [rw('λ')], !, lam_names(Xs), { Xs \== [] }, [p('.')], t_equiv(B),
    { nest_lambdas(Xs, B, T) }.
t_app(T) --> t_atom(F), t_app_rest(F, T).
t_app_rest(F, T) --> t_atom(A), !, t_app_rest(app(F, A), T).
t_app_rest(T, T) --> [].

nest_lambdas([], B, B).
nest_lambdas([X|Xs], B, lam(X, T)) :- nest_lambdas(Xs, B, T).

lam_names([X|Xs]) --> [name(X)], { plain_name(X) }, !, lam_names(Xs).
lam_names(['_'|Xs]) --> [rw('_')], !, lam_names(Xs).
lam_names([]) --> [].

t_atom(T) --> [p('(')], !, t_equiv(T), [p(')')].
t_atom(num(I)) --> [num(I, _)], !.
t_atom(T) --> [qname(Q)], !, { qname_term(Q, T) }.
t_atom(n(N)) --> [name(N)], { plain_name(N) ; N == '[]' }.

% No operator parts or mixfix names as local binders. Otherwise the reader
% could silently use a prelude/imported operator under a shadowing lambda.
plain_name(N) :-
    \+ memberchk(N, ['≡', '∷', '+ℤ', '-ℤ', '*ℤ', '≤ℤ', 'λ', '×', '_', '[]']),
    \+ sub_atom(N, _, _, _, '◌').

% Constructors a specs pattern may use, with their arity and home module.
specs_ctor(zero, 0, 'Prim.Native.Nat').
specs_ctor(suc, 1, 'Prim.Native.Nat').
specs_ctor(pos, 1, 'RattleIntegers.Integer').
specs_ctor(negsuc, 1, 'RattleIntegers.Integer').

% Names that only a specs file may use (the .rt prelude has none of them).
specs_only_name(zero).
specs_only_name(suc).
specs_only_name(negsuc).

qname_term(Q, T) :-
    atomic_list_concat(Parts, '.', Q),
    (   Parts = [specs, Name] -> T = spec(Name)
    ;   Parts = [P, now] -> T = param(P)
    ;   fragment_error(qualified_name(Q))
    ).

%% ============================================================
%% AnTT fragment: specs file
%% ============================================================

%% specs_defs(+Text, -Defs): Defs = [Name-[eq(Pats, Body), ...], ...]
specs_defs(Text, Defs) :- read_specs(Text, rewrite, Defs).

read_specs(Text, Mode, Defs) :-
    read_specs(Text, Mode, Defs, Status),
    ( Status == ok -> true ; throw(rattle_fragment(Status)) ).

% The theorem may already explain an unresolved import as unknown or
% does_not_apply. Only the rewrite driver may defer this check until match.
specs_for_rewrite(Text, Defs, Status) :- read_specs(Text, rewrite, Defs, Status).

read_specs(Text, Mode, Defs, Status) :-
    (   antt_tokens(file, Text, Toks0), is_list(Toks0)
    ->  true
    ;   fragment_error(specs_lex)
    ),
    resolved_kinds(Text, Toks0, Toks),
    split_decls(Toks, Decls),
    foldl(read_decl, Decls, [], Eqs0),
    reverse(Eqs0, Eqs),
    decls_imports(Decls, Imports),
    findall(N, member(N-_, Eqs), Ns0), sort(Ns0, Ns),
    findall(N-Es, ( member(N, Ns), findall(E, member(N-E, Eqs), Es) ), Defs),
    check_specs_names(Eqs, scope(specs(Mode), Defs, Imports)),
    (   member(_-Eq, Eqs), equation_import(Eq, M, N),
        \+ memberchk('import'(M, N), Imports)
    ->  Status = not_in_fragment(not_imported(N))
    ;   Status = ok
    ).

% Unlike .rt contracts, specs have no implicit operator prelude. Inspect
% the parsed equations, including patterns and terms under lambdas. × is
% reserved syntax, not a name. The remaining fixities are fixed above.
equation_import(eq(Pats, _), 'std.List', '[]') :- member(nil, Pats).
equation_import(eq(Pats, _), 'std.List', '◌∷◌') :- member(cons(_, _), Pats).
equation_import(eq(_, Body), 'std.List', '[]') :- sub_term(n('[]'), Body).
equation_import(eq(_, Body), M, N) :-
    sub_term(bin(Op, _, _), Body), Op \== both,
    ( operator_import(Op, M, N) -> true ; fragment_error(unsupported_operator(Op)) ).

operator_import(plus,  'RattleIntegers.Integer', '◌+ℤ◌').
operator_import(minus, 'RattleIntegers.Integer', '◌-ℤ◌').
operator_import(times, 'RattleIntegers.Integer', '◌*ℤ◌').
operator_import(le,    'RattleIntegers.Integer', '◌≤ℤ◌').
operator_import(cons,  'std.List', '◌∷◌').
operator_import(equiv, 'std.Path', '◌≡◌').

% A `mutual` block (definitions that call each other) is read as its
% declarations: its layout block is dropped with the others, and the
% `mutual` word, which opens it, is taken off the block's first declaration.
split_decls(Toks, Decls) :-
    exclude([K]>>memberchk(K, [vopen, vclose]), Toks, Toks1),
    split_on_vsep(Toks1, Decls0),
    exclude(==([]), Decls0, Decls1),
    maplist(open_mutual, Decls1, Decls).

open_mutual([rw(mutual)|D], D) :- !, ( D == [] -> fragment_error(empty_mutual) ; true ).
open_mutual(D, D).

split_on_vsep([], [[]]).
split_on_vsep([vsep|Ts], [[]|Ds]) :- !, split_on_vsep(Ts, Ds).
split_on_vsep([T|Ts], [[T|D]|Ds]) :- split_on_vsep(Ts, [D|Ds]).

read_decl([rw(from)|Toks], Eqs, Eqs) :- !, import_decl(Toks, _).
read_decl(Decl, Eqs, Eqs) :- sig_decl(Decl, N, _), !, check_local_name(N).
read_decl([name(N)|Rest], Eqs, [N-eq(Pats, Body)|Eqs]) :-
    append(PatToks, [rw(=)|BodyToks], Rest), !,
    check_local_name(N),
    (   phrase(pats(Pats), PatToks), phrase(t_equiv(Body), BodyToks)
    ->  true
    ;   fragment_error(specs_equation(N))
    ).
read_decl(_, _, _) :- fragment_error(specs_declaration).

check_local_name(N) :-
    ( plain_name(N) -> true ; fragment_error(unsupported_operator(N)) ).

% Skip a signature when collecting equations only if the signature reader
% sees it too. Other declarations with a colon can introduce names as well.
sig_decl(Decl, N, Ty) :-
    ( Decl = [rw(pub)|Rest] -> true ; Rest = Decl ),
    Rest = [name(N), rw(:)|Ty], Ty = [_|_], \+ memberchk(rw(=), Ty).

% Check every equation with its own pattern binders and the complete set
% of definitions, including mutual calls. A signature alone has no value.
check_specs_names(Eqs, Scope) :-
    Scope = scope(_, _, Imports),
    forall(member(_-eq(Pats, Body), Eqs),
           ( forall((member(P, Pats), pat_ctor(P, C)),
                    (specs_ctor(C, _, M), require_import(Imports, M, C))),
             findall(param(X, local), (member(P, Pats), pat_binder(P, X)), Env),
             check_binders(Env),
             check_term(Body, Env, Scope) )).

% A single parameter list or pattern must not bind the same name twice.
% Nested lambdas introduce new scopes and may reuse an outer name.
check_binders([]).
check_binders([param(X, _)|Rest]) :-
    ( X \== '_', memberchk(param(X, _), Rest) -> fragment_error(duplicate_binder(X))
    ; check_binders(Rest)
    ).

pat_ctor(ctor(C, _), C).
pat_ctor(ctor(_, Args), C) :- member(A, Args), compound(A), pat_ctor(A, C).

pat_binder(var(X), X).
pat_binder(cons(X, _), X).
pat_binder(cons(_, X), X).
pat_binder(ctor(_, [Arg]), X) :-
    ( atom(Arg) -> X = Arg ; pat_binder(Arg, X) ).

% The first binding wins, as in eval_antt. A lambda can hide a parameter,
% so look up the nearest binding before testing whether p.now is a slice.
check_term(num(_), _, _).
check_term(n(N), Env, Scope) :-
    ( memberchk(param(N, _), Env) -> true ; check_free_name(N, Scope) ).
check_term(param(P), Env, _) :-
    (   memberchk(param(P, T), Env), T = slice(_)
    ->  true
    ;   fragment_error(now_of_non_reference(P))
    ).
check_term(spec(N), _, scope(_, Defs, _)) :-
    ( memberchk(N-_, Defs) -> true ; fragment_error(unknown_spec(N)) ).
check_term(lam(X, B), Env, Scope) :- check_term(B, [param(X, local)|Env], Scope).
check_term(app(F, A), Env, Scope) :- check_term(F, Env, Scope), check_term(A, Env, Scope).
check_term(bin(_, L, R), Env, Scope) :- check_term(L, Env, Scope), check_term(R, Env, Scope).

% Only specs.Name can cross from the specs file into a contract.
check_free_name(N, scope(contract, _, Imports)) :-
    (   specs_only_name(N) -> fragment_error(not_in_prelude(N))
    ;   memberchk(N, [foldl, foldr]), Imports \== unavailable -> require_import(Imports, 'std.List', N)
    ;   builtin(N, _) -> true
    ;   fragment_error(unknown_name(N))
    ).
check_free_name(N, scope(specs(Mode), Defs, Imports)) :-
    (   memberchk(N-_, Defs)
    ->  ( builtin(N, _) -> fragment_error(ambiguous_name(N)) ; true )
    ;   memberchk(N, [foldl, foldr]) -> require_import(Imports, 'std.List', N)
    ;   memberchk(N, [true, false]) -> require_import(Imports, 'std.Bool', N)
    ;   specs_only_name(N) -> specs_ctor(N, _, M), require_import(Imports, M, N)
    % The rewrite rules keep their own three-valued import obligations.
    % Search must resolve these names before using the builtins.
    ;   N == 'Fits', Mode == search -> require_import(Imports, 'Rattle.core.specs.Numbers.Int', N)
    ;   N == pos, Mode == search -> require_import(Imports, 'RattleIntegers.Integer', N)
    ;   builtin(N, _) -> true
    ;   fragment_error(unknown_name(N))
    ).

require_import(Imports, Module, N) :-
    ( memberchk('import'(Module, N), Imports) -> true ; fragment_error(not_imported(N)) ).

%% specs_imports(+Text, -Imports): every `from M use N, ...` line as
%  import(M, N). A line of another form, or a name imported from two
%  modules, is refused.
specs_imports(Text, Imports) :-
    (   antt_tokens(file, Text, Toks0), is_list(Toks0)
    ->  true
    ;   fragment_error(specs_lex)
    ),
    resolved_kinds(Text, Toks0, Toks),
    split_decls(Toks, Decls),
    decls_imports(Decls, Imports).

% Refuse a name imported from two modules or also declared locally, even
% when its local signature has no equation. specs_defs/2 uses this too.
decls_imports(Decls, Imports) :-
    findall(Is, ( member([rw(from)|D], Decls), import_decl(D, Is) ), Iss),
    append(Iss, Imports),
    (   member('import'(M1, N), Imports), member('import'(M2, N), Imports), M1 \== M2
    ->  fragment_error(ambiguous_import(N))
    ;   member(D, Decls), sig_decl(D, N, _), memberchk('import'(_, N), Imports)
    ->  fragment_error(ambiguous_import(N))
    ;   true
    ).

%% specs_signatures(+Text, -Sigs): each `[pub] Name : Type` declaration as
%  sig(Name, TypeTokens), the type as the lexer's token kinds.
specs_signatures(Text, Sigs) :-
    (   antt_tokens(file, Text, Toks0), is_list(Toks0)
    ->  true
    ;   fragment_error(specs_lex)
    ),
    resolved_kinds(Text, Toks0, Toks),
    split_decls(Toks, Decls),
    findall(sig(N, Ty), ( member(D, Decls), sig_decl(D, N, Ty) ), Sigs).

import_decl(Toks, Imports) :-
    (   Toks = [Mod, rw(use)|NameToks],
        ( Mod = qname(M) ; Mod = name(M) ),
        phrase(import_names(Ns), NameToks)
    ->  maplist(check_import_name, Ns),
        findall('import'(M, N), member(N, Ns), Imports)
    ;   fragment_error(specs_import)
    ).

% An unknown mixfix import could compete for operator parts. Admit only
% the fixed spellings here and check each use against its home module.
check_import_name('[]') :- !.
check_import_name(N) :- operator_import(_, _, N), !.
check_import_name(N) :- check_local_name(N).

import_names([N|Ns]) --> [name(N)], ( [p(',')] -> import_names(Ns) ; { Ns = [] } ).

pats([P|Ps]) --> pat(P), !, pats(Ps).
pats([]) --> [].
pat(nil) --> [name('[]')], !.
pat(num(I)) --> [num(I, _)], !.
pat(ctor(zero, [])) --> [name(zero)], !.
pat(ctor(C, [X])) --> [p('(')], [name(C)], { specs_ctor(C, 1, _) }, ctor_arg(C, X), [p(')')], !.
pat(cons(X, Xs)) --> [p('(')], pat_name(X), [name('∷')], pat_name(Xs), [p(')')], !.
pat(var(X)) --> pat_name(X).

% A constructor's argument is a binder; under suc it may also be zero or
% another (suc ...), so that (suc zero) and (suc (suc k)) are patterns (S2.4's
% Fibonacci). A nested pattern is ctor(zero, []) or ctor(suc, [Arg]).
ctor_arg(suc, ctor(zero, [])) --> [name(zero)], !.
ctor_arg(suc, ctor(suc, [X])) --> [p('(')], [name(suc)], !, ctor_arg(suc, X), [p(')')].
ctor_arg(_, X) --> pat_name(X).

% A binder may not be named zero: the reader takes `zero` for the constructor,
% so it can't also be a binder. (A binder named pos, suc or negsuc stays a
% binder to the reader, as before: those constructors take an argument, and
% the rewrite check refuses a binder that hides pos.)
pat_name(X) --> [name(X)], { plain_name(X), X \== zero }, !.
pat_name('_') --> [rw('_')].

%% ============================================================
%% AnTT fragment: evaluation
%% ============================================================

% Values: integers, lists, true/false for propositions, and closures
% clo(X, Body, Env), prim(Name, Arity, ArgsSoFar).

%% eval_contract(+Specs, +Fn, +Args, +Which, -Holds)
%  Which is requires or ensures(Result). A missing contract holds.
%  Holds is true or false.
eval_contract(Specs, fn(_, Params, Req, Ens, _), Args, Which, Holds) :-
    check_arguments(Params, Args),
    (   Which == requires -> Text = Req, Extra = [], Bound = Params
    ;   Which = ensures(Result) -> Text = Ens, Extra = [result=Result], Bound = [param(result, local)|Params]
    ),
    (   Text == none
    ->  Holds = true
    ;   antt_term(Text, Term),
        % This low-level API has no .rt imports. Search checks those up front.
        check_term(Term, Bound, scope(contract, Specs, unavailable)),
        findall(P=A, nth1_pair(Params, Args, P, _, A), ParamEnv),
        findall(P=A, nth1_pair(Params, Args, P, slice(_), A), NowEnv),
        append([Extra, ParamEnv, [now(NowEnv)]], Env),
        % Evaluated inside findall/3, which keeps only the value: the fuel and
        % the table of reused values are global variables, and their old
        % versions would otherwise stay on the trail for as long as the
        % caller doesn't backtrack (a thousand evaluations in a row did).
        findall(V0, eval_contract_term(Term, Specs, Env, V0), [V]),
        (   memberchk(V, [true, false]) -> Holds = V ; fragment_error(contract_not_a_proposition(V)) )
    ).

eval_contract_term(Term, Specs, Env, V) :-
    spec_fuel(Fuel),
    b_setval(rattle_spec_fuel, Fuel),
    empty_assoc(Memo0), b_setval(rattle_spec_memo, Memo0),
    catch(eval_antt(Term, Specs, Env, V), rattle_out_of_fuel,
          fragment_error(contract_out_of_fuel)), !.

nth1_pair(Params, Args, P, T, A) :- nth1(I, Params, param(P, T)), nth1(I, Args, A).

eval_antt(num(I), _, _, I).
eval_antt(param(P), _, Env, V) :-
    memberchk(now(Ps), Env),
    ( memberchk(P=V, Ps) -> true ; fragment_error(now_of_non_reference(P)) ).
eval_antt(n(N), Specs, Env, V) :-
    (   memberchk(N=V0, Env) -> V = V0
    ;   builtin(N, V0) -> V = V0
    ;   memberchk(N-_, Specs) -> spec_value(N, Specs, V)
    ;   fragment_error(unknown_name(N))
    ).
eval_antt(spec(N), Specs, _, V) :-
    ( memberchk(N-_, Specs) -> spec_value(N, Specs, V) ; fragment_error(unknown_spec(N)) ).
eval_antt(lam(X, B), _, Env, clo(X, B, Env)).
eval_antt(app(F, A), Specs, Env, V) :-
    eval_antt(F, Specs, Env, FV), eval_antt(A, Specs, Env, AV), apply_value(FV, AV, Specs, V).
eval_antt(bin(Op, L, R), Specs, Env, V) :-
    eval_antt(L, Specs, Env, A), eval_antt(R, Specs, Env, B), binop(Op, A, B, V).

builtin(foldl, prim(foldl, 3, [])).
builtin(foldr, prim(foldr, 3, [])).
builtin('Fits', prim(fits, 2, [])).
builtin('[]', []).
builtin(pos, prim(pos, 1, [])).
builtin(zero, 0).
builtin(suc, prim(suc, 1, [])).
builtin(negsuc, prim(negsuc, 1, [])).
builtin(true, true).
builtin(false, false).

spec_fuel(10000).

spec_value(N, Specs, prim(spec(N), Arity, [])) :-
    memberchk(N-[eq(Pats, _)|_], Specs), length(Pats, Arity).

apply_value(clo(X, B, Env), A, Specs, V) :- !, eval_antt(B, Specs, [X=A|Env], V).
apply_value(prim(P, Arity, Args0), A, Specs, V) :- !,
    append(Args0, [A], Args),
    (   length(Args, Arity) -> call_prim(P, Args, Specs, V) ; V = prim(P, Arity, Args) ).
apply_value(F, _, _, _) :- fragment_error(not_a_function(F)).

call_prim(foldl, [F, Z, L], Specs, V) :- !,
    ( is_list(L) -> true ; fragment_error(foldl_over(L)) ),
    foldl(fold_step(F, Specs), L, Z, V).
call_prim(foldr, [F, Z, L], Specs, V) :- !,
    ( is_list(L) -> true ; fragment_error(foldr_over(L)) ),
    reverse(L, R),
    foldl(foldr_step(F, Specs), R, Z, V).
call_prim(pos, [N], _, V) :- !,
    ( integer(N), N >= 0 -> V = N ; fragment_error(pos_of(N)) ).
call_prim(suc, [N], _, V) :- !,
    ( integer(N), N >= 0 -> V is N + 1 ; fragment_error(suc_of(N)) ).
call_prim(negsuc, [N], _, V) :- !,
    ( integer(N), N >= 0 -> V is -N - 1 ; fragment_error(negsuc_of(N)) ).
call_prim(fits, [Bits, N], _, V) :- !,
    ( integer(Bits), Bits > 0, integer(N) -> true ; fragment_error(fits_arguments) ),
    Least is -(1 << (Bits-1)), Greatest is (1 << (Bits-1)) - 1,
    ( N >= Least, N =< Greatest -> V = true ; V = false ).
% A definition is pure, so its value for arguments it has had before is
% taken from a table kept for one contract's evaluation (S2.4: FibNat calls
% itself twice per step, and FibNat 92 would otherwise take about 10^19
% applications). Only first-order arguments are kept: integers, true and
% false, and lists of them. The fuel counts the applications evaluated, not
% those read from the table.
call_prim(spec(N), Args, Specs, V) :-
    (   memo_key(Args)
    ->  b_getval(rattle_spec_memo, Memo0),
        (   get_assoc(N-Args, Memo0, V0)
        ->  V = V0
        ;   apply_spec(N, Args, Specs, V),
            b_getval(rattle_spec_memo, Memo1),
            put_assoc(N-Args, Memo1, V, Memo2),
            b_setval(rattle_spec_memo, Memo2)
        )
    ;   apply_spec(N, Args, Specs, V)
    ).

apply_spec(N, Args, Specs, V) :-
    b_getval(rattle_spec_fuel, F0),
    (   F0 =< 0 -> throw(rattle_out_of_fuel) ; F is F0 - 1, b_setval(rattle_spec_fuel, F) ),
    memberchk(N-Eqs, Specs),
    (   member(eq(Pats, Body), Eqs), match_pats(Pats, Args, [], Env)
    ->  eval_antt(Body, Specs, Env, V)
    ;   fragment_error(no_equation_matches(N))
    ).

memo_key(Args) :- maplist(first_order_value, Args).

first_order_value(V) :- integer(V), !.
first_order_value(V) :- is_bool(V), !.
first_order_value(V) :- is_list(V), maplist(first_order_value, V).

fold_step(F, Specs, X, Acc0, Acc) :-
    apply_value(F, Acc0, Specs, G), apply_value(G, X, Specs, Acc).

% foldr f z (x ∷ xs) = f x (foldr f z xs): the item first, then the fold of
% the rest, so walking the reversed list gives f x1 (f x2 (... (f xn z))).
foldr_step(F, Specs, X, Acc0, Acc) :-
    apply_value(F, X, Specs, G), apply_value(G, Acc0, Specs, Acc).

match_pats([], [], Env, Env).
match_pats([P|Ps], [A|As], Env0, Env) :- match_pat(P, A, Env0, Env1), match_pats(Ps, As, Env1, Env).

match_pat(var('_'), _, Env, Env) :- !.
match_pat(var(X), A, Env, [X=A|Env]).
match_pat(nil, [], Env, Env).
match_pat(num(I), I, Env, Env).
match_pat(ctor(zero, []), 0, Env, Env).
match_pat(ctor(suc, [X]), I, Env0, Env) :- integer(I), I > 0, K is I - 1, match_arg(X, K, Env0, Env).
match_pat(ctor(pos, [X]), I, Env0, Env) :- integer(I), I >= 0, match_pat(var(X), I, Env0, Env).
match_pat(ctor(negsuc, [X]), I, Env0, Env) :- integer(I), I < 0, K is -I - 1, match_pat(var(X), K, Env0, Env).
match_pat(cons(X, Xs), [H|T], Env0, Env) :-
    match_pat(var(X), H, Env0, Env1), match_pat(var(Xs), T, Env1, Env).

% A constructor's argument: a binder, or a nested pattern (zero, suc ...).
match_arg(X, A, Env0, Env) :- atom(X), !, match_pat(var(X), A, Env0, Env).
match_arg(P, A, Env0, Env) :- match_pat(P, A, Env0, Env).

binop(plus, A, B, V) :- integer(A), integer(B), !, V is A + B.
binop(minus, A, B, V) :- integer(A), integer(B), !, V is A - B.
binop(times, A, B, V) :- integer(A), integer(B), !, V is A * B.
binop(le, A, B, V) :- integer(A), integer(B), !, ( A =< B -> V = true ; V = false ).
binop(cons, A, B, [A|B]) :- is_list(B), !.
binop(both, A, B, V) :- memberchk(A, [true, false]), memberchk(B, [true, false]), !,
    ( A == true, B == true -> V = true ; V = false ).
binop(equiv, A, B, V) :- \+ is_function_value(A), \+ is_function_value(B), !,
    ( A == B -> V = true ; V = false ).
binop(Op, _, _, _) :- fragment_error(operands(Op)).

is_function_value(clo(_, _, _)).
is_function_value(prim(_, _, _)).
