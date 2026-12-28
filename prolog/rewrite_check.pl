:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
% Copyright (c) 2025 John William Creighton (@s243a)
%
% rewrite_check.pl - rewrite check for generated Rattle contracts (slices R1, R2, R3, R5, R6)
%
% Design: docs/proposals/RATTLE_REWRITE_PROOFS.md in UnifyWeaver
% (https://github.com/s243a/UnifyWeaver). This module rewrites the
% generated function with named theorems and compares the result with its
% `ensures`. A match is reported as
%     rewrite matched under checker rules; not Rattle-proved
% It trusts the theorems: until each is mirrored by an AnTT lemma that a
% Rattle build checks, a match is not a proof.
%
% R1 covers one shape, the generated accumulator fold (test_sum, S2.1's steps
% and G1's step expressions):
%     let mut a: i64 = Init; for &x in xs { a = E; } a
%     let mut a: i64 = Init; for _ in xs { a = E; } a
% (or `a op= E'`, which is a = a op (E')), with E an expression of one or more
% +, - and * over a, x and i64 literals, and two theorems, applied in order:
%   T1 loop to left fold. The loop becomes `foldl (λ a x. E?) Init xs`
%      in Either Panic: every i64 operation stays checked, so the panic path
%      and the order of iteration are kept (the binder for `_` is `_`). T1
%      says nothing about overflow.
%   T3 i64 to ℤ. Under a requires that is the resolved prefix-fits
%      definition for this fold, no checked step panics, and each `op?`
%      becomes `opℤ` (+ℤ, -ℤ or *ℤ); an integer literal n becomes the ℤ
%      literal `pos n`, and -n becomes `pos 0 -ℤ pos n`. The definition
%      bounds every value the fold evaluates: each running value, the seed
%      included, and each intermediate value of a step with more than one
%      operation, since `(a + x) - x` can panic though its value is a. For *,
%      that is every product (Rattle's i64 `*` panics only if the ℤ product
%      doesn't fit: core/src/ops/mul.rt, line 163, at the pinned commit).
% R2 (S2.3's right folds) covers the reversed loop:
%     let mut a: i64 = B; for &x in xs.iter().rev() { a = E; } a
%     let mut a: i64 = B; for _ in xs.iter().rev() { a = E; } a
% with E as in R1 and B an integer literal of 0 or more:
%   T2 reversed loop to right fold. The loop becomes
%      `foldr (λ x a. E?) B xs` in Either Panic, with the same side
%      conditions as T1.
%   T3 as above, with the right prefix-fits definition: under a requires that
%      is that definition (every value the right fold evaluates, the base
%      included, fits in i64), each `op?` becomes `opℤ` and the base B
%      becomes `pos B`.
% R5 (S2.5's mutual pair, is_even/1 and is_odd/1) covers the flip loop:
%     let mut s: bool = B; for _ in 1..=n { s = !s; } 0 <= n && s
% with B `true` or `false` and n an i64 parameter, and two theorems:
%   T5 flip loop to a case split on n. The range is empty when n < 0 and
%      runs n times otherwise, and the body only negates s, so the result is
%      `int_cases n (λ k. iterate k not B) false`: for n = pos k, k flips of
%      B; for n = negsuc _, false (the guard 0 <= n). Nothing in the loop is
%      i64 arithmetic, so nothing can panic and no T3 step is needed.
%      (int_cases and iterate are the checker's notation, not AnTT names.)
%   T6 mutual pair to the same case split. If the ensures is
%      `result ≡ specs.P n`, P's resolved definition is
%          P (pos k) = PN k;  P (negsuc _) = false
%      and PN and QN are a mutual pair
%          PN zero = C;  PN (suc k) = QN k;  QN zero = not C;  QN (suc k) = PN k
%      (C `true` or `false`, the other one written out), then PN k ≡ iterate
%      k not C for every k, by induction on k together with QN k ≡ iterate
%      k not (not C), so specs.P n ≡ int_cases n (λ k. iterate k not C) false.
%   The two sides match when B is C.
% R3 (S2.4's Fibonacci, test_fib/2) covers the two-value loop:
%     let mut p: i64 = P0; let mut c: i64 = C0;
%     for _ in 1..=n { let t: i64 = p + c; p = c; c = t; } c
% (or c + p), with P0 and C0 literals, n an i64 parameter, and a requires
% exactly `pos 0 ≤ℤ n × n ≤ℤ pos H`. One theorem, applied to each side:
%   T4 two-variable loop to recurrence. Write s for the sequence
%      s 0 = C0, s 1 = P0 + C0, s (k + 2) = s (k + 1) + s k.
%      The first step takes (p, c) from (P0, C0) to (s 0, s 1); after that,
%      if (p, c) is (s (k - 1), s k) before a step, it is (s k, s (k + 1))
%      after it. So after k steps c is s k, with no s (-1) needed (dot's
%      review of #4557: the first step is taken on its own, then the
%      invariant from step 1). The step's one checked + at step k evaluates
%      s k, so for n from 0 to H the loop evaluates s 1, ..., s n and never
%      s (n + 1); it can't panic when s 1, ..., s H all fit in i64
%      (stops_before_next; for Fibonacci from (1, 0), H at most 92; only
%      the additions the loop runs are bounded, so with H = 0, P0 + C0 may
%      be outside i64). H must also be at most 1000, the search's loop fuel
%      (bound_within_cap), so the checker never walks or samples a huge
%      range: a larger H is "not shown". Under
%      the requires the result is `on_nat n (λ k. linrec S0 S1 k)`, s n
%      for n = pos k, with S0 = C0 and S1 = P0 + C0. (on_nat and linrec are
%      the checker's notation, not AnTT names.)
%   T4's specs side. If the ensures is `result ≡ specs.P n`, P's resolved
%      definition is
%          P (pos k) = PN k;  P (negsuc _) = pos 0
%      and PN is the recurrence
%          PN zero = pos B0;  PN (suc zero) = pos B1;
%          PN (suc (suc k)) = PN (suc k) +ℤ PN k     (either operand order)
%      then PN k is the k-th value of the sequence from B0 and B1 (by
%      induction on k, two steps at a time), so under the requires
%      specs.P n ≡ on_nat n (λ k. linrec B0 B1 k).
%   The two sides match when S0 = B0 and S1 = B1.
% R6 (G2's two-call recursions, F1 op F2) covers the window loop: K state
% variables w1, ..., wK (K at least 1), oldest first,
%     let mut w1: i64 = B0; ... let mut wK: i64 = B(K-1);
%     for _ in M..=n { let t: i64 = wi op wj; w1 = w2; ...; wK = t; }
%     if n == L { B0 } else if n == L + 1 { B1 } ... else { wK }
% with M = L + K at most 8, op one of +, - and *, the B's literals, n an i64
% parameter, the `if` chain one branch for each of the first K - 1 values
% (so just `wK` when K is 1), and a requires exactly `pos L ≤ℤ n × n ≤ℤ pos H`,
% or `pos L ≤ℤ n` alone. One theorem, applied to each side:
%   T7 window loop to recurrence. Write s for the sequence from L with
%      s (L + i) = Bi for i < K, and s m = s (m - a) op s (m - b) for m at
%      least M, where a = K + 1 - i and b = K + 1 - j are how far back wi and
%      wj are (their lags, so 1 for wK), op's operands in the code's order.
%      Before the step for m the window is s (m - K), ..., s (m - 1), from
%      the start values at m = M, and the step makes it s (m - K + 1), ...,
%      s m. So for n at least M - 1 the loop ends with wK = s n; for a
%      smaller n it doesn't run and the chain returns s n = B(n - L). The
%      step's one checked operation gives s m, so the values evaluated are
%      s M, ..., s n and never s (n + 1). They must all fit in i64 for every n
%      the requires allows (values_fit): the checker walks the sequence up to
%      H, or, when there is no H or it is far, until a whole window comes
%      again, after which nothing new can appear (F1 - F2 from 0 and 1 has
%      period 6; the whole window, in order, is the recurrence's state, so one
%      value that comes again is not enough). This shows that no operation
%      leaves i64, not that the loop ends soon: it still runs n - M + 1 times.
%      At most 1000 steps are walked (walk_within_cap); a
%      sequence that neither ends nor repeats by then is "not shown".
%      Under the requires the result is
%      `from_nat n (λ k. winrec op a b L [B0, ...] k)`, s n for n = pos k.
%      (from_nat and winrec are the checker's notation, not AnTT names.)
%   T7's specs side. If the ensures is `result ≡ specs.P n`, P's resolved
%      definition is
%          P (pos k) = PN k;  P (negsuc _) = pos 0
%      and PN has one equation for each index below M, written zero,
%      (suc zero), (suc (suc zero)), ..., each a ℤ literal, and the step
%          PN (suc^M k) = PN (suc^(M-a) k) opℤ PN (suc^(M-b) k)
%      with a and b from 1 to K, so that the step never reads an index below
%      L: then PN k is s k for every k at least L, by induction on k. The
%      equations below L are outside the requires and may hold any literal.
%      A literal is `pos B`, or `pos 0 -ℤ pos B` for a negative one.
%   The two sides match when op, a, b and the start values are the same, the
%   operands in the same order (for + and * too, though it wouldn't matter).
% The rewritten term must equal the `ensures` right-hand side after renaming
% bound variables. Anything else is "not shown", never "not equivalent": the
% checker did not establish the claim, either way. It may be a limit of the
% theorem library or a mismatch between the code and its contract.
%
% Deciding whether a theorem applies
%   An extractor reads the parsed function (contract_search.pl's reader,
%   which refuses anything outside its fragment) and states facts, and
%   known_false(Fact) where the complete parse shows the opposite. Each side
%   condition is a goal read in three values, after PyroLogi's maybe/2 (no
%   PyroLogi code is used here):
%     just(true)   the fact is stated,
%     just(false)  known_false(Fact) is stated,
%     nothing      neither is stated (open world: no \+ on facts).
%   Both stated is a checker error, never a pass. A theorem applies when
%   every side condition is just(true), doesn't apply when one is
%   just(false), and is unknown otherwise. Unknown never becomes a claim:
%   the contract falls back to the counter-example search.
%
% The theorems' own statements are also sampled (theorem_samples/4): on
% boundary and random inputs, T1's checked fold must give the same result or
% the same panic as running the code, and under the requires T3's ℤ fold must
% equal it; T5's case split must equal running the code, and T6's must equal
% the specs' value; T4's sequence value must equal running the code, and
% the specs' must make the ensures hold, on every n the requires allows;
% T7's likewise, on every n up to H, or without one on every n through the
% first repeat of the window.
% Sampling a theorem shows it on those inputs only.
%
% A file with several functions is checked one function at a time, named by
% the option function(Name).

:- module(rattle_rewrite_check, [
    rewrite_check/4,        % +RtText, +SpecsText, +Options, -Report
    rewrite_claim/2,        % +Report, -ClaimText
    theorem_samples/4       % +RtText, +SpecsText, +Options, -Report
]).

:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(yall)).
:- use_module(library(option)).
:- use_module(library(random)).
:- use_module(library(assoc)).
:- use_module(contract_search, [rt_function/2, rt_function/3, run_function/4, eval_contract/5,
                                i64_range_option/2,
                                antt_term/2, specs_defs/2, specs_for_rewrite/3, rt_imports/2,
                                specs_imports/2, specs_signatures/2]).

%% ============================================================
%% Entry point
%% ============================================================

%% rewrite_check(+RtText, +SpecsText, +Options, -Report)
%  Report is one of
%    rewrite(matched, Steps)
%    rewrite(not_shown(Why), Steps)  Why = does_not_apply(Theorem, Conds)
%                                    | unknown(Theorem, Conds)
%                                    | no_match(Rewritten, Ensures)
%    checker_error(conflict(Fact))
%    not_in_fragment(What)
%  Steps lists the rewrites made: t1(Term) or t2(Term), then t3(Term); or
%  t5(Term), then t6(Term); t4(Term), then t4_specs(Term); or t7(Term), then
%  t7_specs(Term).
%  Options: function(Name), the function to check in a file that has several;
%  and test hooks for the extractor: drop_facts(Fs) removes facts the
%  extractor stated, extra_facts(Fs) adds facts; both default to [].
rewrite_check(RtText, SpecsText, Options, Report) :-
    catch(rewrite_check_(RtText, SpecsText, Options, Report0),
          Error, error_report(Error, Report0)),
    Report = Report0.

error_report(rattle_fragment(R), R) :- !.
error_report(rewrite_checker(E), checker_error(E)) :- !.
error_report(E, _) :- throw(E).

rewrite_check_(RtText, SpecsText, Options, Report) :-
    option_function(RtText, Options, Fn),
    specs_for_rewrite(SpecsText, Specs, Operators),
    extract_any(Fn, RtText, SpecsText, Specs, Facts0, Parts),
    option(drop_facts(Drop), Options, []),
    option(extra_facts(Extra), Options, []),
    subtract(Facts0, Drop, Facts1),
    append(Facts1, Extra, Facts),
    (   Parts = flip(_)
    ->  run_flip_theorems(Facts, Parts, Report)
    ;   Parts = two_value(_)
    ->  run_two_value_theorems(Facts, Parts, Report)
    ;   Parts = window(_)
    ->  run_window_theorems(Facts, Parts, Report)
    ;   run_theorems(Facts, Parts, Report)
    ),
    % Preserve the theorem's own import diagnostics on a non-match.
    ( Report = rewrite(matched, _), Operators \== ok -> throw(rattle_fragment(Operators)) ; true ).

option_function(RtText, Options, Fn) :-
    (   option(function(Name), Options)
    ->  rt_function(RtText, Name, Fn)
    ;   rt_function(RtText, Fn)
    ).

% The flip loop (R5), the window loop (R6) or the two-value loop (R3) when the
% body has its outline, else the folds (R1, R2).
extract_any(Fn, RtText, SpecsText, Specs, Facts, Parts) :-
    (   flip_extract(Fn, SpecsText, Specs, Facts0, Parts0)
    ->  Facts = Facts0, Parts = Parts0
    ;   window_extract(Fn, SpecsText, Specs, Facts0, Parts0)
    ->  Facts = Facts0, Parts = Parts0
    ;   two_value_extract(Fn, SpecsText, Specs, Facts0, Parts0)
    ->  Facts = Facts0, Parts = Parts0
    ;   extract(Fn, RtText, SpecsText, Specs, Facts1, Parts),
        Facts = [known_false(loop_shape(flip_loop)), known_false(loop_shape(two_value_loop)),
                 known_false(loop_shape(window_loop))|Facts1]
    ).

% The loop theorem is T1 for a left fold and T2 for a right fold (the loop
% over xs.iter().rev()); a function with neither shape is reported against T1.
run_theorems(Facts, Parts, Report) :-
    parts_dir(Parts, Dir),
    fold_theorem(Dir, TL),
    conditions(TL, Facts, R1),
    (   R1 \== ok
    ->  Report = rewrite(not_shown(R1), [])
    ;   \+ loop_rewrite(Parts, _)          % facts added by hand, no loop to rewrite
    ->  Report = checker_error(facts_without_shape(TL))
    ;   loop_rewrite(Parts, Term1),
        Step1 =.. [TL, Term1],
        conditions(t3, Facts, R3),
        (   R3 \== ok
        ->  Report = rewrite(not_shown(R3), [Step1])
        ;   t3_rewrite(Term1, Term3),
            Steps = [Step1, t3(Term3)],
            conditions(compare(Dir), Facts, RC),
            Parts = parts(_, _, _, _, _, _, Ensures),
            (   RC \== ok
            ->  Report = rewrite(not_shown(RC), Steps)
            ;   ensures_rhs(Ensures, Rhs), alpha_equal(Term3, Rhs)
            ->  Report = rewrite(matched, Steps)
            ;   Report = rewrite(not_shown(no_match(Term3, Ensures)), Steps)
            )
        )
    ).

parts_dir(parts(Dir, _, _, _, _, _, _), Dir) :- !.
parts_dir(none, left).

fold_theorem(left, t1).
fold_theorem(right, t2).

%% rewrite_claim(+Report, -Text): the words a report may use. Never
%  "proved" or "verified".
rewrite_claim(rewrite(matched, _), "rewrite matched under checker rules; not Rattle-proved") :- !.
rewrite_claim(rewrite(not_shown(_), _), "not shown by rewrite; the counter-example search still applies") :- !.
rewrite_claim(checker_error(_), "checker error; no claim") :- !.
rewrite_claim(_, "outside the checker's fragment; no claim").

%% ============================================================
%% Three-valued side conditions
%% ============================================================

side_conditions(t1, [loop_shape(left_fold)|Cs]) :- loop_conditions(Cs).
side_conditions(t2, [loop_shape(right_fold)|Cs]) :- loop_conditions(Cs).
side_conditions(t3, [requires_is_fits_fold, fits_resolved, operators_resolved,
                     def_signature_matches, fits_def_matches_step,
                     step_reads_acc_and_item, step_literals_unshadowed]).
side_conditions(compare(left), [ensures_is_result_equation, foldl_resolved, prelude_names_unshadowed]).
side_conditions(compare(right), [ensures_is_result_equation, foldr_resolved, prelude_names_unshadowed]).
side_conditions(t5, [loop_shape(flip_loop), flip_signature(fn), names_distinct(flip), init_bool_literal(state),
                     flip_range(loop), flip_step(loop), no_exit(loop), result_guard(flip)]).
side_conditions(t6, [ensures_is_result_equation, ensures_spec_of_param, sign_split_def,
                     mutual_pair_def, bool_resolved, ctors_resolved, def_signatures_match,
                     prelude_names_unshadowed]).
side_conditions(t4, [loop_shape(two_value_loop), two_value_signature(fn), names_distinct(two_value),
                     init_pair(state), two_value_range(loop), two_value_step(loop), no_exit(loop),
                     result_curr(two_value), requires_bounds(two_value), bound_within_cap(two_value),
                     stops_before_next(two_value)]).
side_conditions(t4_specs, [ensures_is_result_equation, ensures_spec_of_param, sign_split_def,
                           recurrence_def, int_names_resolved, def_signatures_match,
                           prelude_names_unshadowed]).

side_conditions(t7, [loop_shape(window_loop), window_signature(fn), names_distinct(window),
                     init_literals(window), window_range(loop), window_step(loop), no_exit(loop),
                     early_results(window), requires_bounds(window), walk_within_cap(window),
                     values_fit(window)]).
side_conditions(t7_specs, [ensures_is_result_equation, ensures_spec_of_param, sign_split_def,
                           window_recurrence_def, int_names_resolved, def_signatures_match,
                           prelude_names_unshadowed]).

loop_conditions([names_distinct(loop), assigns_only(loop, acc), no_exit(loop),
                 one_statement_step(loop), step_reads_allowed(loop),
                 step_arith_only(loop), init_pure(acc)]).

% compare(Dir) is reported as compare.
theorem_name(compare(_), compare) :- !.
theorem_name(T, T).

%% maybe(+Facts, +Goal, -Value): just(true), just(false) or nothing.
%  A goal stated both ways is a checker error.
maybe(Facts, Goal, Value) :-
    (   memberchk(Goal, Facts) -> T = true ; T = none ),
    (   memberchk(known_false(Goal), Facts) -> F = true ; F = none ),
    (   T == true, F == true -> throw(rewrite_checker(conflict(Goal)))
    ;   T == true -> Value = just(true)
    ;   F == true -> Value = just(false)
    ;   Value = nothing
    ).

%% conditions(+Theorem, +Facts, -Result): ok when every side condition is
%  just(true); does_not_apply(Theorem, Conds) when any is just(false) (those
%  listed); else unknown(Theorem, Conds) with the ones that are nothing.
conditions(Key, Facts, Result) :-
    side_conditions(Key, Conds),
    theorem_name(Key, Theorem),
    maplist(maybe(Facts), Conds, Values),
    pairs_keys_values(Pairs, Conds, Values),
    findall(C, member(C-just(false), Pairs), False),
    findall(C, member(C-nothing, Pairs), Unknown),
    (   False \== [] -> Result = does_not_apply(Theorem, False)
    ;   Unknown \== [] -> Result = unknown(Theorem, Unknown)
    ;   Result = ok
    ).

%% ============================================================
%% Extractor
%% ============================================================

% Facts name roles, not variables: `acc` is the accumulator the function
% returns, `loop` its loop. The reader (contract_search.pl) accepts no
% `return`, `break`, `continue`, call or `while`, and refuses the whole
% function otherwise, so a complete parse is positive evidence of their
% absence; that is the only reason no_exit(loop) and step_arith_only(loop)
% are stated. (step_arith_only(loop) also needs every literal, and every part
% made of literals only, to be an i64.)

%% extract(+Fn, +RtText, +SpecsText, +Specs, -Facts, -Parts)
%  Parts = parts(Dir, Acc, InitTerm, X, Xs, Step, EnsuresTerm), Dir left or
%  right, or none when neither loop shape is there.
extract(Fn, RtText, SpecsText, Specs, Facts, Parts) :-
    Fn = fn(_, Params, Req, Ens, Body),
    (   loop_parts(Body, Params, Dir, Acc, Init, X, Xs, LoopBody)
    ->  findall(P, member(param(P, _), Params), PNames),
        fact_if(distinct_names([Acc, X|PNames]), names_distinct(loop), F0),
        loop_facts(Dir, Params, Acc, Init, X, LoopBody, InitTerm, Step, F1a),
        F1 = [F0|F1a],
        t3_facts(Dir, Params, Specs, SpecsText, Req, Acc, Init, X, Xs, Step, F2),
        compare_facts(Dir, RtText, Specs, Params, Ens, EnsTerm, F3),
        dir_shape(Dir, Shape, Other),
        append([[loop_shape(Shape), known_false(loop_shape(Other))], F1, F2, F3], Facts),
        Parts = parts(Dir, Acc, InitTerm, X, Xs, Step, EnsTerm)
    ;   Facts = [known_false(loop_shape(left_fold)), known_false(loop_shape(right_fold))],
        Parts = none
    ).

dir_shape(left, left_fold, right_fold).
dir_shape(right, right_fold, left_fold).

% Body is exactly `let mut acc: i64 = Init; for &x in xs { ... } acc` (a left
% fold) or the same over `xs.iter().rev()` (a right fold), xs a slice
% parameter. Nothing else before the loop: a `let` there could shadow a
% parameter the contracts name (dot's review of 9c3d090).
loop_parts([let(Acc, mut, Init), Loop, tail(var(Acc))], Params, Dir, Acc, Init, X, Xs, LoopBody) :-
    (   Loop = for(X, Xs, LoopBody) -> Dir = left
    ;   Loop = rev_for(X, Xs, LoopBody) -> Dir = right
    ),
    memberchk(param(Xs, slice(i64)), Params).

loop_facts(Dir, Params, Acc, Init, X, LoopBody, InitTerm, Step, Facts) :-
    assigned_vars(LoopBody, Vs0), sort(Vs0, Vs),
    fact_if(Vs == [Acc], assigns_only(loop, acc), F1),
    F2 = no_exit(loop),
    (   LoopBody = [assign(Acc, Op, E)]
    ->  Step = step(Op, E), F3 = one_statement_step(loop)
    ;   Step = none, F3 = known_false(one_statement_step(loop))
    ),
    i64_params(Params, Ps),
    (   Step = step(_, E1)
    ->  findall(V, sub_term(var(V), E1), Rs),
        fact_if(subset(Rs, [Acc, X|Ps]), step_reads_allowed(loop), F4),
        fact_if(arith_expr(E1), step_arith_only(loop), F5)
    ;   F4 = known_false(step_reads_allowed(loop)),
        F5 = known_false(step_arith_only(loop))
    ),
    (   init_term(Dir, Init, Ps, InitTerm) -> F6 = init_pure(acc)
    ;   InitTerm = none, F6 = known_false(init_pure(acc))
    ),
    Facts = [F1, F2, F3, F4, F5, F6].

fact_if(Cond, Fact, Out) :- ( call(Cond) -> Out = Fact ; Out = known_false(Fact) ).

i64_params(Params, Ps) :- findall(P, member(param(P, i64), Params), Ps).

% The seed is an i64 parameter or an integer literal; nothing else in R1.
% A right fold's base is an integer literal of 0 or more (R2), written pos B
% in its contract.
% A literal must also be an i64 (dot's review of bd0ba3b): rustc refuses one
% outside it, so the rewrite must not claim a fold from it.
init_term(left, var(P), Ps, n(P)) :- memberchk(P, Ps).
init_term(left, int(I), _, num(I)) :- i64_literal(I).
init_term(right, int(I), _, num(I)) :- I >= 0, i64_literal(I).

i64_literal(I) :- integer(I), I >= -9223372036854775808, I =< 9223372036854775807.

% The seed as the requires and ensures write it: a parameter by its name, a
% literal I of 0 or more as the ℤ literal pos I (a bare I is a natural number).
z_init_term(_, var(P), Ps, n(P)) :- memberchk(P, Ps).
z_init_term(_, int(I), _, Z) :- z_literal(I, Z).

assigned_vars([], []).
assigned_vars([S|Ss], Vs) :-
    (   S = assign(N, _, _) -> V1 = [N]
    ;   S = for(_, _, B) -> assigned_vars(B, V1)
    ;   S = rev_for(_, _, B) -> assigned_vars(B, V1)
    ;   V1 = []
    ),
    assigned_vars(Ss, V2), append(V1, V2, Vs).

arith_expr(var(_)).
arith_expr(int(I)) :- i64_literal(I).
arith_expr(op(Op, L, R)) :-
    memberchk(Op, [add, sub, mul]), arith_expr(L), arith_expr(R),
    ( constant_value(op(Op, L, R), V) -> i64_literal(V) ; true ).

% The value of an expression made of literals only; fails for any other. rustc
% refuses code with such a part outside i64 (its arithmetic_overflow lint), so
% the rewrite claims nothing for it, even under a requires that admits only
% inputs on which it never runs (dot's review of 89e1a29).
constant_value(int(I), I).
constant_value(op(Op, L, R), V) :-
    constant_value(L, A), constant_value(R, B), arith(Op, A, B, V).

%% T3's facts. The requires must be `specs.N Seed xs.now`, with Seed the
%  loop's seed and xs its list, and N's resolved definition the prefix-fits
%  definition for this fold:
%      N t [] = Fits 64 t
%      N t (x ∷ r) = Fits 64 t × Fits 64 I1 × ... × Fits 64 Ik × N E r
%  with E the step over ℤ (t the accumulator, x the item, `_` when the step
%  doesn't read it) and I1, ..., Ik its intermediate values: every operation
%  in E but the outermost, in the order the code evaluates them (left operand,
%  right operand, then the operation; one that occurs twice is listed twice).
%  E's own value is the next running value, which N E r bounds. For a step of
%  one operation there is no Ii. Fits must be the one imported from
%  Rattle.core.specs.Numbers.Int (signed range), not a local definition. The
%  definition is matched, not its name.
%  For a right fold (R2), the right prefix-fits definition:
%      N b [] = Fits 64 b
%      N b (x ∷ r) = N b r × Fits 64 I1 × ... × Fits 64 Ik × Fits 64 E
%  with the accumulator in I1, ..., Ik and E written foldr L b r, L being the
%  step's ℤ lambda (λ x a. E) and foldr std.List's.
t3_facts(Dir, Params, Specs, SpecsText, Req, Acc, Init, X, Xs, Step, Facts) :-
    i64_params(Params, Ps),
    (   Req \== none,
        antt_term(Req, ReqT),
        ReqT = app(app(Head, SeedT), param(Xs)),
        spec_head(Head, Specs, DefName),
        z_init_term(Dir, Init, Ps, SeedT0), SeedT == SeedT0
    ->  F1 = requires_is_fits_fold, Def = DefName
    ;   F1 = known_false(requires_is_fits_fold), Def = none
    ),
    specs_imports(SpecsText, Imports),
    (   memberchk('Fits'-_, Specs) -> F2 = [known_false(fits_resolved)]
    ;   memberchk('import'(Mod, 'Fits'), Imports)
    ->  ( Mod == 'Rattle.core.specs.Numbers.Int' -> F2 = [fits_resolved] ; F2 = [known_false(fits_resolved)] )
    ;   F2 = []                                  % no evidence either way
    ),
    (   step_expr(Step, Acc, X, SE) -> F4 = step_reads_acc_and_item ; SE = none, F4 = known_false(step_reads_acc_and_item) ),
    % T3 introduces pos under both lambda binders. If either binds pos,
    % alpha comparison could accept a call to an integer as a constructor.
    fact_if(\+ (step_part(SE, int(_)), memberchk(pos, [Acc, X])), step_literals_unshadowed, F5),
    imports_fact(Dir, Imports, Specs, SE, F2b),
    signature_fact(SpecsText, Def, F2c),
    (   Def == none -> F3 = []                   % nothing to match against
    ;   SE \== none,
        memberchk(Def-Eqs, Specs), fits_def(Dir, Def, Eqs, SE)
    ->  F3 = [fits_def_matches_step]
    ;   F3 = [known_false(fits_def_matches_step)]
    ),
    append([[F1], F2, F2b, F2c, F3, [F4, F5]], Facts).

% The other names the definition and the ℤ fold use, each with the module the
% generated specs import it from (dot's review of f7d80bc). R1 checks this
% import set; it is not a general name resolver. A name imported from another
% module, or defined locally, doesn't apply; a missing import is unknown. The
% step's operators are required (◌+ℤ◌, ◌-ℤ◌ and ◌*ℤ◌, those it uses), pos
% when the step has a literal, and ◌-ℤ◌ when it has a negative one, which is
% written pos 0 -ℤ pos n; with no step shape, only the common names.
%  A right fold's definition also names foldr, from std.List.
required_import(_, _, 'RattleIntegers.Integer', 'ℤ').
required_import(_, SE, 'RattleIntegers.Integer', Name) :- step_part(SE, op(Op, _, _)), zop_import(Op, Name).
required_import(_, SE, 'RattleIntegers.Integer', pos) :- step_part(SE, int(_)).
required_import(_, SE, 'RattleIntegers.Integer', '◌-ℤ◌') :- step_part(SE, int(I)), I < 0.
required_import(_, _, 'std.List', 'List').
required_import(_, _, 'std.List', '[]').
required_import(_, _, 'std.List', '◌∷◌').
required_import(right, _, 'std.List', foldr).

zop_import(add, '◌+ℤ◌').
zop_import(sub, '◌-ℤ◌').
zop_import(mul, '◌*ℤ◌').

imports_fact(Dir, Imports, Specs, SE, Facts) :-
    findall(V, ( required_import(Dir, SE, M, N), import_value(Imports, Specs, M, N, V) ), Vs),
    (   memberchk(false, Vs) -> Facts = [known_false(operators_resolved)]
    ;   memberchk(missing, Vs) -> Facts = []
    ;   Facts = [operators_resolved]
    ).

import_value(Imports, Specs, M, N, V) :-
    (   memberchk(N-_, Specs) -> V = false
    ;   memberchk('import'(M1, N), Imports) -> ( M1 == M -> V = true ; V = false )
    ;   V = missing
    ).

% Exactly one `[pub] N : ℤ → List ℤ → Type 0` for the requires' definition.
% As in def_signature_facts/3, a missing signature leaves the fact unknown.
signature_fact(_, none, []) :- !.
signature_fact(SpecsText, Def, Facts) :-
    specs_signatures(SpecsText, Sigs),
    findall(Ty, member(sig(Def, Ty), Sigs), Tys),
    (   Tys == [] -> Facts = []
    ;   Tys == [[name('ℤ'), rw('→'), name('List'), name('ℤ'), rw('→'), rw('Type'), num(0, true)]]
    ->  Facts = [def_signature_matches]
    ;   Facts = [known_false(def_signature_matches)]
    ).

spec_head(spec(N), Specs, N) :- memberchk(N-_, Specs).

%% step_expr(+Step, +Acc, +X, -SE)
%  The step as an expression over its roles: acc, item, int(I) and
%  op(Op, L, R), Op one of add, sub and mul, with the code's own tree. It has
%  one operation or more, and reads only the accumulator, the item and i64
%  literals: the prefix-fits definition is given nothing else, so a step that
%  reads another parameter fails here. `a op= E` is a = a op (E).
step_expr(step(set, E), Acc, X, SE) :- !, role_expr(E, Acc, X, SE), SE = op(_, _, _).
step_expr(step(Op, E), Acc, X, op(Op, acc, SE)) :- memberchk(Op, [add, sub, mul]), role_expr(E, Acc, X, SE).

role_expr(var(V), Acc, X, SE) :-
    (   V == Acc -> SE = acc
    ;   V == X, X \== '_', SE = item
    ).
role_expr(int(I), _, _, int(I)) :- i64_literal(I).
role_expr(op(Op, L, R), Acc, X, op(Op, SL, SR)) :-
    memberchk(Op, [add, sub, mul]),
    role_expr(L, Acc, X, SL), role_expr(R, Acc, X, SR).

% Each node of a step expression (none for no step shape).
step_part(op(Op, L, R), P) :- ( P = op(Op, L, R) ; step_part(L, P) ; step_part(R, P) ).
step_part(acc, acc).
step_part(item, item).
step_part(int(I), int(I)).

step_reads(SE, Role) :- once(step_part(SE, Role)).

%% intermediates(+SE, -Es): the operations under SE's outermost one, in the
%  order the code evaluates them.
intermediates(op(_, L, R), Es) :- evaluated(L, E1), evaluated(R, E2), append(E1, E2, Es).

evaluated(op(Op, L, R), Es) :- !, intermediates(op(Op, L, R), Es0), append(Es0, [op(Op, L, R)], Es).
evaluated(_, []).

%% step_z(+SE, +AccT, +ItemT, -Z): SE over ℤ, with the terms AccT and ItemT
%  for the accumulator and the item.
step_z(acc, A, _, A).
step_z(item, _, Y, Y).
step_z(int(I), _, _, Z) :- z_literal(I, Z).
step_z(op(Op, L, R), A, Y, bin(ZOp, ZL, ZR)) :- zop(Op, ZOp), step_z(L, A, Y, ZL), step_z(R, A, Y, ZR).

fits64(T, app(app(n('Fits'), num(64)), T)).

% The propositions P1 × (P2 × (... × Pn)), as × associates to the right.
both_all([P], P) :- !.
both_all([P|Ps], bin(both, P, T)) :- both_all(Ps, T).

% ℤ operations the AnTT fragment has.
zop(add, plus).
zop(sub, minus).
zop(mul, times).

%  The definition t3_facts describes for a left fold, with y the item.
%  A pattern binder may not be named like a name the bodies read from outside
%  the equation (Fits, pos, or N itself in an unqualified self-call): it would
%  hide that name, and the bodies would only look like the rule (dot's review
%  of f7d5e92). y is `_` exactly when the step doesn't read the item.
prefix_fits_def(N, [eq([var(T1), nil], B1), eq([var(T2), cons(Y, R)], B2)], SE) :-
    distinct_names([T2, Y, R]),
    \+ ( member(B, [T1, T2, Y, R]), memberchk(B, ['Fits', pos, N]) ),
    \+ memberchk('_', [T1, T2, R]),
    item_binder(SE, Y),
    fits64(n(T1), B1),
    ( Self = n(N) ; Self = spec(N) ),
    findall(F, ( ( E = acc ; intermediates(SE, Es), member(E, Es) ),
                 step_z(E, n(T2), n(Y), Z), fits64(Z, F) ), Fs),
    step_z(SE, n(T2), n(Y), Next),
    append(Fs, [app(app(Self, Next), n(R))], Ps),
    both_all(Ps, Want), B2 == Want, !.

item_binder(SE, Y) :- ( step_reads(SE, item) -> Y \== '_' ; Y == '_' ).

fits_def(left, N, Eqs, SE) :- prefix_fits_def(N, Eqs, SE).
fits_def(right, N, Eqs, SE) :- right_fits_def(N, Eqs, SE).

%  The definition t3_facts describes for a right fold: each value is written
%  with foldr L b r for the accumulator, every such L equal to the step's
%  lambda λ y' t. E after renaming (alpha_equal compares the whole body, so
%  the lambdas may name their binders as they like). No pattern binder may
%  hide Fits, pos, foldr or N.
right_fits_def(N, [eq([var(B1), nil], E1), eq([var(B2), cons(Y, R)], E2)], SE) :-
    distinct_names([B2, Y, R]),
    \+ ( member(B, [B1, B2, Y, R]), memberchk(B, ['Fits', pos, foldr, N]) ),
    \+ memberchk('_', [B1, B2, R]),
    item_binder(SE, Y),
    fits64(n(B1), E1),
    ( Self = n(N) ; Self = spec(N) ),
    step_z(SE, n(t), n(y), LamBody),
    Fold = app(app(app(n(foldr), lam(y, lam(t, LamBody))), n(B2)), n(R)),
    findall(F, ( ( intermediates(SE, Es), member(E, Es) ; E = SE ),
                 step_z(E, Fold, n(Y), Z), fits64(Z, F) ), Fs),
    both_all([app(app(Self, n(B2)), n(R))|Fs], Want),
    alpha_equal(E2, Want), !.

% The ℤ literal for an integer: pos n for a natural number n (a bare n is a
% natural number, not a ℤ), and pos 0 -ℤ pos n for -n, as the .rt prelude has
% no literal for a negative ℤ.
z_literal(I, app(n(pos), num(I))) :- integer(I), I >= 0.
z_literal(I, bin(minus, app(n(pos), num(0)), app(n(pos), num(K)))) :- integer(I), I < 0, K is -I.

distinct_names(Ns) :- sort(Ns, S), length(Ns, L), length(S, L).

%% Facts for the comparison: the ensures is `result ≡ Rhs`, foldl is
%  std.List's (the ghost import), not a local definition, and no parameter
%  hides a name the ℤ fold reads from the prelude or the import (a parameter
%  named pos would; Rattle's statements README, "The prelude").
compare_facts(Dir, RtText, Specs, Params, Ens, EnsTerm, Facts) :-
    (   Ens \== none, antt_term(Ens, EnsTerm), EnsTerm = bin(equiv, n(result), _)
    ->  F1 = ensures_is_result_equation
    ;   EnsTerm = none, F1 = known_false(ensures_is_result_equation)
    ),
    rt_imports(RtText, Ghosts),
    dir_fold(Dir, Fold, Resolved),
    (   memberchk(Fold-_, Specs) -> F2 = [known_false(Resolved)]
    ;   memberchk('import'('std.List', Fold), Ghosts) -> F2 = [Resolved]
    ;   F2 = []
    ),
    findall(P, member(param(P, _), Params), PNames),
    fact_if(\+ ( member(P, PNames), memberchk(P, [pos, foldl, foldr, result]) ), prelude_names_unshadowed, F3),
    Facts = [F1, F3|F2].

dir_fold(left, foldl, foldl_resolved).
dir_fold(right, foldr, foldr_resolved).

ensures_rhs(bin(equiv, n(result), Rhs), Rhs).

%% ============================================================
%% R5: the flip loop and its mutual pair (S2.5)
%% ============================================================

%% flip_extract(+Fn, +SpecsText, +Specs, -Facts, -Parts)
%  Succeeds when the body is `let ... bool ...; for ... in ..=... { ... } Tail`,
%  the flip loop's outline; each part of the exact shape is then a fact or
%  its known_false. Parts = flip(f(N, S, B, C)): the range's parameter, the
%  state, its start and the base of the ensures' mutual pair (none where not
%  known).
%  R5 is narrow: the function takes exactly one i64 parameter and has no
%  requires (flip_signature(fn)), since T5 and its sampling read the result
%  for that one n (dot's review of 449d76a).
flip_extract(fn(_, Params, Req, Ens, Body), SpecsText, Specs, Facts, flip(f(N, S, B, C))) :-
    Body = [let(S, M, bool, Init), range_for(X, Lo, Hi, LoopBody), tail(Tail)],
    fact_if(( Params = [param(_, i64)], Req == none ), flip_signature(fn), F0),
    findall(PN, member(param(PN, _), Params), PNames),
    fact_if(( \+ memberchk(S, PNames), S \== X ), names_distinct(flip), F1),
    (   M == mut, Init = bool(B0) -> B = B0, F2 = init_bool_literal(state)
    ;   B = none, F2 = known_false(init_bool_literal(state))
    ),
    (   Hi = var(N0), memberchk(param(N0, i64), Params) -> N = N0 ; N = none ),
    fact_if(( X == '_', Lo == int(1), N \== none ), flip_range(loop), F3),
    fact_if(LoopBody == [assign(S, set, not(var(S)))], flip_step(loop), F4),
    fact_if(( N \== none, Tail == and(le(int(0), var(N)), var(S)) ), result_guard(flip), F5),
    flip_compare_facts(Params, N, Ens, SpecsText, Specs, C, F6),
    append([[loop_shape(flip_loop), known_false(loop_shape(left_fold)),
             known_false(loop_shape(right_fold)), known_false(loop_shape(two_value_loop)),
             known_false(loop_shape(window_loop)), F0, F1, F2, F3, F4, no_exit(loop), F5], F6], Facts).

% T6's facts: the ensures is `result ≡ specs.P n` with n the loop's
% parameter; P splits n by sign into PN and false; PN and a QN are a mutual
% pair with opposite bases; their names resolve to the generated imports.
flip_compare_facts(Params, N, Ens, SpecsText, Specs, C, Facts) :-
    (   Ens \== none, antt_term(Ens, EnsT), EnsT = bin(equiv, n(result), Rhs)
    ->  F1 = ensures_is_result_equation,
        (   Rhs = app(spec(P0), n(N1)), N1 == N, memberchk(P0-_, Specs)
        ->  P = P0, F2 = ensures_spec_of_param
        ;   P = none, F2 = known_false(ensures_spec_of_param)
        )
    ;   F1 = known_false(ensures_is_result_equation), P = none,
        F2 = known_false(ensures_spec_of_param)
    ),
    (   P == none
    ->  F3 = [], F4 = [], Defs = [], C = none      % nothing to match against
    ;   memberchk(P-PEqs, Specs),
        (   sign_split(P, PEqs, PN)
        ->  F3 = [sign_split_def],
            (   memberchk(PN-PNEqs, Specs), mutual_pair(PN, PNEqs, QN, C0, Specs)
            ->  F4 = [mutual_pair_def], Defs = [P-z, PN-n, QN-n], C = C0
            ;   F4 = [known_false(mutual_pair_def)], Defs = [P-z], C = none
            )
        ;   F3 = [known_false(sign_split_def)], F4 = [], Defs = [P-z], C = none
        )
    ),
    specs_imports(SpecsText, Imports),
    flip_imports_facts(Imports, Specs, F5),
    flip_signature_facts(SpecsText, Defs, F6),
    findall(Q, member(param(Q, _), Params), PNames),
    fact_if(\+ memberchk(result, PNames), prelude_names_unshadowed, F7),
    append([[F1, F2], F3, F4, F5, F6, [F7]], Facts).

%  P (pos k) = PN k;  P (negsuc _) = false, in either order. The binder k may
%  not hide a name the bodies read (PN, P, false).
sign_split(P, Eqs, PN) :- sign_split(P, Eqs, PN, n(false), [false, true]).

%  The same with the negsuc equation's body NegBody, and Hidden the other
%  names a binder may not hide.
sign_split(P, Eqs, PN, NegBody, Hidden) :-
    msort(Eqs, Sorted),
    length(Sorted, 2),
    select(eq([ctor(pos, [K])], PosBody), Sorted, [eq([ctor(negsuc, ['_'])], NegBody)]),
    atom(K), K \== '_',
    PosBody = app(Head, n(K1)), K1 == K,
    def_head(Head, PN), PN \== P,
    \+ memberchk(K, [PN, P|Hidden]), !.

def_head(n(N), N).
def_head(spec(N), N).

%% mutual_pair(+PN, +PNEqs, -QN, -C, +Specs)
%  PN zero = C;  PN (suc k) = QN k;  QN zero = C';  QN (suc k) = PN k, with C
%  and C' the two Bool constructors (true and false, one each), equations in
%  either order, PN and QN two definitions. Binders may not hide PN, QN,
%  true or false.
mutual_pair(PN, PNEqs, QN, C, Specs) :-
    pair_eqs(PNEqs, C, QN),
    QN \== PN,
    memberchk(QN-QNEqs, Specs),
    pair_eqs(QNEqs, C1, PN1), PN1 == PN,
    bool_constant(C), bool_constant(C1), C \== C1, !.

pair_eqs(Eqs, C, Next) :-
    length(Eqs, 2),
    member(eq([ctor(zero, [])], n(C)), Eqs),
    member(eq([ctor(suc, [K])], app(Head, n(K1))), Eqs),
    K \== '_', K1 == K,
    def_head(Head, Next),
    \+ memberchk(K, [Next, true, false]).

bool_constant(true).
bool_constant(false).

% The names T6 reads, each from the module the generated specs import it
% from; defined locally, or imported from another module, doesn't apply; a
% missing import is unknown.
flip_import(bool_resolved, 'std.Bool', 'Bool').
flip_import(bool_resolved, 'std.Bool', true).
flip_import(bool_resolved, 'std.Bool', false).
flip_import(ctors_resolved, 'Prim.Native.Nat', zero).
flip_import(ctors_resolved, 'Prim.Native.Nat', suc).
flip_import(ctors_resolved, 'Prim.Native.Nat', 'ℕ').
flip_import(ctors_resolved, 'RattleIntegers.Integer', pos).
flip_import(ctors_resolved, 'RattleIntegers.Integer', negsuc).
flip_import(ctors_resolved, 'RattleIntegers.Integer', 'ℤ').

flip_imports_facts(Imports, Specs, Facts) :-
    findall(F, ( member(Fact, [bool_resolved, ctors_resolved]),
                 findall(V, ( flip_import(Fact, M, N), import_value(Imports, Specs, M, N, V) ), Vs),
                 (   memberchk(false, Vs) -> F = known_false(Fact)
                 ;   memberchk(missing, Vs) -> fail
                 ;   F = Fact
                 ) ),
            Facts).

%  P : ℤ → Bool, and PN, QN : ℕ → Bool. A missing signature is unknown; a
%  name with two signatures doesn't apply, even when they agree, as the
%  checker reads one declaration per name (dot's review of 449d76a).
flip_signature_facts(SpecsText, Defs, Facts) :-
    findall(D-Dom-'Bool', member(D-Dom, Defs), Defs1),
    def_signature_facts(SpecsText, Defs1, Facts).

%  The same for definitions D-Dom-Cod, each D : Dom → Cod (Cod a type's name).
def_signature_facts(_, [], []) :- !.
def_signature_facts(SpecsText, Defs, Facts) :-
    specs_signatures(SpecsText, Sigs),
    findall(V, ( member(D-Dom-Cod, Defs),
                 findall(Ty, member(sig(D, Ty), Sigs), Tys),
                 (   Tys == [] -> V = missing
                 ;   Tys = [Ty]
                 ->  dom_name(Dom, DN),
                     ( Ty == [name(DN), rw('→'), name(Cod)] -> V = true ; V = false )
                 ;   V = false
                 ) ),
            Vs),
    (   memberchk(false, Vs) -> Facts = [known_false(def_signatures_match)]
    ;   memberchk(missing, Vs) -> Facts = []
    ;   Facts = [def_signatures_match]
    ).

dom_name(z, 'ℤ').
dom_name(n, 'ℕ').

%% run_flip_theorems(+Facts, +Parts, -Report)
%  Facts added by hand (a test hook) can claim a part the code or specs don't
%  have; that is a checker error, never a match.
run_flip_theorems(Facts, flip(f(N, _S, B, C)), Report) :-
    conditions(t5, Facts, R5),
    (   R5 \== ok
    ->  Report = rewrite(not_shown(R5), [])
    ;   ( N == none ; B == none )
    ->  Report = checker_error(facts_without_shape(t5))
    ;   t5_term(N, B, T5),
        conditions(t6, Facts, R6),
        (   R6 \== ok
        ->  Report = rewrite(not_shown(R6), [t5(T5)])
        ;   C == none
        ->  Report = checker_error(facts_without_shape(t6))
        ;   t6_term(N, C, T6),
            Steps = [t5(T5), t6(T6)],
            (   alpha_equal(T5, T6)
            ->  Report = rewrite(matched, Steps)
            ;   Report = rewrite(not_shown(no_match(T5, T6)), Steps)
            )
        )
    ).

%  T5: the loop as int_cases n (λ k. iterate k not B) false. T6 gives the
%  same form from the specs, with the pair's base C.
t5_term(N, B, T) :- int_cases_term(N, B, T).
t6_term(N, C, T) :- int_cases_term(N, C, T).

int_cases_term(N, B, int_cases(n(N), lam(k, app(app(app(n(iterate), n(not)), n(B)), n(k))), n(false))).

%% ============================================================
%% R3: the two-value loop of S2.4 (Fibonacci)
%% ============================================================

%% two_value_extract(+Fn, +SpecsText, +Specs, -Facts, -Parts)
%  Succeeds when the body is `let ... i64 ...; let ... i64 ...; for ... in
%  ..=... { ... } Tail`, the two-value loop's outline; each part of the
%  exact shape is then a fact or its known_false. Parts =
%  two_value(t(N, Seq, Hi, SpecSeq)): the range's parameter, the sequence the
%  loop gives (seq(S0, S1)), the requires' upper bound, and the sequence the
%  ensures' recurrence gives; none where not known.
two_value_extract(fn(_, Params, Req, Ens, Body), SpecsText, Specs, Facts,
                  two_value(t(N, Seq, Hi, SpecSeq))) :-
    Body = [let(P, Mp, I1), let(C, Mc, I2), range_for(X, Lo, HiE, LoopBody), tail(Tail)],
    fact_if(Params = [param(_, i64)], two_value_signature(fn), F0),
    (   HiE = var(N0), memberchk(param(N0, i64), Params) -> N = N0 ; N = none ),
    (   LoopBody = [let(T0, _, _)|_] -> T = T0 ; T = none ),
    findall(PN, member(param(PN, _), Params), PNames),
    fact_if(( T \== none, distinct_names([P, C, T|PNames]) ), names_distinct(two_value), F1),
    (   Mp == mut, Mc == mut, I1 = int(P0), I2 = int(C0), i64_literal(P0), i64_literal(C0)
    ->  S1 is P0 + C0, Seq = seq(C0, S1), F2 = init_pair(state)
    ;   Seq = none, F2 = known_false(init_pair(state))
    ),
    fact_if(( X == '_', Lo == int(1), N \== none ), two_value_range(loop), F3),
    fact_if(two_value_step(LoopBody, P, C), two_value_step(loop), F4),
    fact_if(Tail == var(C), result_curr(two_value), F5),
    two_value_bound_facts(Req, N, Seq, Hi, F6),
    two_value_compare_facts(Params, N, Ens, SpecsText, Specs, SpecSeq, F7),
    append([[loop_shape(two_value_loop), known_false(loop_shape(flip_loop)),
             known_false(loop_shape(window_loop)),
             known_false(loop_shape(left_fold)), known_false(loop_shape(right_fold)),
             F0, F1, F2, F3, F4, no_exit(loop), F5], F6, F7], Facts).

% The body is exactly `let t: i64 = p + c; p = c; c = t;` (or c + p), t an
% immutable let.
two_value_step([let(T, imm, Sum), assign(P, set, var(C1)), assign(C, set, var(T1))], P, C) :-
    C1 == C, T1 == T,
    ( Sum == op(add, var(P), var(C)) -> true ; Sum == op(add, var(C), var(P)) ).

%  The requires is exactly `pos 0 ≤ℤ n × n ≤ℤ pos H`, n the loop's
%  parameter, H a natural number literal. The loop's one checked operation
%  at step k (k from 1 to n) gives the sequence's value s k, so under the
%  requires the values it evaluates are s 1, ..., s n, and it never
%  computes s (n + 1): stops_before_next holds when every one of s 1, ...,
%  s H fits in i64 (for Fibonacci from (1, 0), H at most 92). Only the
%  additions the loop runs are bounded: with H = 0 nothing is added, so
%  P0 + C0 may be outside i64.
%  R3 is a small slice: H must be at most the search's loop fuel (1000), so
%  that the checker walks s 1, ..., s H and samples every n in 0..H without
%  a large H hanging it or exhausting memory (dot's review of a24725f). A
%  larger H is known_false(bound_within_cap(two_value)), "not shown", and
%  the sequence is not walked.
two_value_cap(1000).

two_value_bound_facts(Req, N, Seq, Hi, Facts) :-
    (   Req \== none, N \== none,
        antt_term(Req, ReqT),
        ReqT = bin(both, bin(le, app(n(pos), num(0)), n(N1)), bin(le, n(N2), app(n(pos), num(H)))),
        N1 == N, N2 == N, integer(H), H >= 0
    ->  two_value_cap(Cap),
        (   H =< Cap
        ->  Hi = H,
            (   Seq = seq(S0, S1)
            ->  fact_if(seq_fits(S0, S1, H), stops_before_next(two_value), F2),
                Facts = [requires_bounds(two_value), bound_within_cap(two_value), F2]
            ;   Facts = [requires_bounds(two_value), bound_within_cap(two_value)]   % no seeds: nothing to bound
            )
        ;   Hi = none,
            Facts = [requires_bounds(two_value), known_false(bound_within_cap(two_value))]
        )
    ;   Hi = none, Facts = [known_false(requires_bounds(two_value))]
    ).

% s 1, ..., s H all fit in i64, s 0 = S0, s 1 = S1, s (k + 2) = s (k + 1) + s k.
seq_fits(_, _, 0) :- !.
seq_fits(S0, S1, H) :-
    i64_literal(S1),
    H1 is H - 1, S2 is S0 + S1,
    seq_fits(S1, S2, H1).

%% seq_value(+S0, +S1, +K, -V): s K.
seq_value(S0, _, 0, S0) :- !.
seq_value(S0, S1, K, V) :- K1 is K - 1, S2 is S0 + S1, seq_value(S1, S2, K1, V).

%  T4's specs side: the ensures is `result ≡ specs.P n`; P splits n by sign
%  into PN and pos 0; PN is the recurrence
%      PN zero = pos B0;  PN (suc zero) = pos B1;
%      PN (suc (suc k)) = PN (suc k) +ℤ PN k      (or PN k +ℤ PN (suc k))
%  and its names resolve to the generated imports.
two_value_compare_facts(Params, N, Ens, SpecsText, Specs, SpecSeq, Facts) :-
    (   Ens \== none, antt_term(Ens, EnsT), EnsT = bin(equiv, n(result), Rhs)
    ->  F1 = ensures_is_result_equation,
        (   N \== none, Rhs = app(spec(P0), n(N1)), N1 == N, memberchk(P0-_, Specs)
        ->  P = P0, F2 = ensures_spec_of_param
        ;   P = none, F2 = known_false(ensures_spec_of_param)
        )
    ;   F1 = known_false(ensures_is_result_equation), P = none,
        F2 = known_false(ensures_spec_of_param)
    ),
    (   P == none
    ->  F3 = [], F4 = [], Defs = [], SpecSeq = none
    ;   memberchk(P-PEqs, Specs),
        (   sign_split(P, PEqs, PN, app(n(pos), num(0)), [pos])
        ->  F3 = [sign_split_def],
            (   memberchk(PN-PNEqs, Specs), recurrence(PN, PNEqs, B0, B1)
            ->  F4 = [recurrence_def], Defs = [P-z-'ℤ', PN-n-'ℤ'], SpecSeq = seq(B0, B1)
            ;   F4 = [known_false(recurrence_def)], Defs = [P-z-'ℤ'], SpecSeq = none
            )
        ;   F3 = [known_false(sign_split_def)], F4 = [], Defs = [P-z-'ℤ'], SpecSeq = none
        )
    ),
    specs_imports(SpecsText, Imports),
    two_value_imports_facts(Imports, Specs, F5),
    def_signature_facts(SpecsText, Defs, F6),
    findall(Q, member(param(Q, _), Params), PNames),
    fact_if(\+ ( member(Q, PNames), memberchk(Q, [result, pos]) ), prelude_names_unshadowed, F7),
    append([[F1, F2], F3, F4, F5, F6, [F7]], Facts).

%  Three equations, in any order: the two bases and the step. The binder k
%  may not hide PN, pos or suc.
recurrence(PN, Eqs, B0, B1) :-
    length(Eqs, 3),
    member(eq([ctor(zero, [])], app(n(pos), num(B0))), Eqs),
    member(eq([ctor(suc, [ctor(zero, [])])], app(n(pos), num(B1))), Eqs),
    member(eq([ctor(suc, [ctor(suc, [K])])], bin(plus, A, B)), Eqs),
    atom(K), K \== '_',
    \+ memberchk(K, [PN, pos, suc]),
    (   rec_call(A, PN, suc(K)), rec_call(B, PN, K)
    ;   rec_call(A, PN, K), rec_call(B, PN, suc(K))
    ), !.

rec_call(app(Head, app(n(suc), n(K1))), PN, suc(K)) :- K1 == K, def_head(Head, PN).
rec_call(app(Head, n(K1)), PN, K) :- atom(K), K1 == K, def_head(Head, PN).

two_value_import('Prim.Native.Nat', zero).
two_value_import('Prim.Native.Nat', suc).
two_value_import('Prim.Native.Nat', 'ℕ').
two_value_import('RattleIntegers.Integer', pos).
two_value_import('RattleIntegers.Integer', negsuc).
two_value_import('RattleIntegers.Integer', 'ℤ').
two_value_import('RattleIntegers.Integer', '◌+ℤ◌').

two_value_imports_facts(Imports, Specs, Facts) :-
    findall(V, ( two_value_import(M, N), import_value(Imports, Specs, M, N, V) ), Vs),
    (   memberchk(false, Vs) -> Facts = [known_false(int_names_resolved)]
    ;   memberchk(missing, Vs) -> Facts = []
    ;   Facts = [int_names_resolved]
    ).

%% run_two_value_theorems(+Facts, +Parts, -Report)
run_two_value_theorems(Facts, two_value(t(N, Seq, Hi, SpecSeq)), Report) :-
    conditions(t4, Facts, R4),
    (   R4 \== ok
    ->  Report = rewrite(not_shown(R4), [])
    ;   ( N == none ; Seq == none ; Hi == none )
    ->  Report = checker_error(facts_without_shape(t4))
    ;   seq_term(N, Seq, T4),
        conditions(t4_specs, Facts, RS),
        (   RS \== ok
        ->  Report = rewrite(not_shown(RS), [t4(T4)])
        ;   SpecSeq == none
        ->  Report = checker_error(facts_without_shape(t4_specs))
        ;   seq_term(N, SpecSeq, TS),
            Steps = [t4(T4), t4_specs(TS)],
            (   alpha_equal(T4, TS)
            ->  Report = rewrite(matched, Steps)
            ;   Report = rewrite(not_shown(no_match(T4, TS)), Steps)
            )
        )
    ).

%  For n = pos k (the requires keeps n at 0 or more), s k of the sequence
%  s 0 = S0, s 1 = S1, s (k + 2) = s (k + 1) +ℤ s k: on_nat n (λ k. linrec
%  S0 S1 k). (on_nat and linrec are the checker's notation, not AnTT names.)
seq_term(N, seq(S0, S1), on_nat(n(N), lam(k, app(app(app(n(linrec), num(S0)), num(S1)), n(k))))).

%% two_value_samples(+Fn, +Specs, +Facts, +Parts, +Options, -Report)
%  Every n the requires allows (0 to its bound; at most 93 for Fibonacci),
%  and the edge values around it: where the requires holds, the code must
%  return T4's value (kind t4), and the ensures must hold of the specs'
%  sequence value (kind t4_specs). Mutants: t4_off_by_one (s (k + 1)) and
%  t4_specs_other_base (the specs' sequence from S1 + 1).
%  Report = samples(stats(Checked, RequiresHeld), Mismatches,
%  checked(every(0, Hi), edges(Es))). An n whose loop runs past the fuel is
%  inconclusive, not a mismatch: with no mismatch on the other inputs the
%  report is then not_in_fragment(loop_out_of_fuel). (H is at most the cap,
%  so this is a guard, not a case the slice meets.)
two_value_samples(Fn, Specs, Facts, two_value(t(N, Seq, Hi, SpecSeq)), Options, Report) :-
    conditions(t4, Facts, R4), conditions(t4_specs, Facts, RS),
    (   R4 == ok, RS == ok, N \== none, Seq \== none, Hi \== none, SpecSeq \== none
    ->  option(mutate(Mutate), Options, none),
        Hi1 is Hi + 1,
        Edge = [-9223372036854775808, -1, Hi1, 9223372036854775807],
        numlist(0, Hi, Every),
        append(Every, Edge, Ns),
        foldl(two_value_sample_one(Specs, Fn, Seq, SpecSeq, Mutate), Ns,
              s(0, 0, [], false), s(Count, H, Found0, OutOfFuel)),
        reverse(Found0, Found),
        first_mismatch_per_kind(Found, Firsts),
        (   Firsts == [], OutOfFuel == true
        ->  Report = not_in_fragment(loop_out_of_fuel)
        ;   Report = samples(stats(Count, H), Firsts, checked(every(0, Hi), edges(Edge)))
        )
    ;   R4 \== ok -> Report = rewrite(not_shown(R4), [])
    ;   RS \== ok -> Report = rewrite(not_shown(RS), [])
    ;   Report = checker_error(facts_without_shape(t4))
    ).

% once/1: the code's run leaves choice points, and a thousand runs in a row
% would keep them all.
two_value_sample_one(Specs, Fn, seq(S0, S1), seq(B0, B1), Mutate, N, s(K0, H0, F0, O0), S) :-
    once(eval_contract(Specs, Fn, [N], requires, Req)),
    (   Req == true
    ->  once(run_function(Fn, [N], [], Code)),
        (   Code = no_result(_)
        ->  S = s(K0, H0, F0, true)
        ;   K is K0 + 1, H is H0 + 1,
            two_value_sample_check(Specs, Fn, seq(S0, S1), seq(B0, B1), Mutate, N, Code, F0, F),
            S = s(K, H, F, O0)
        )
    ;   K is K0 + 1, S = s(K, H0, F0, O0)
    ).

two_value_sample_check(Specs, Fn, seq(S0, S1), seq(B0, B1), Mutate, N, Code, F0, F) :-
        ( Mutate == t4_off_by_one -> N4 is N + 1 ; N4 = N ),
        seq_value(S0, S1, N4, V4),
        (   Code == returned(V4) -> F1 = F0 ; F1 = [mismatch(t4, [N], code(Code, seq(V4)))|F0] ),
        ( Mutate == t4_specs_other_base -> B1m is B1 + 1 ; B1m = B1 ),
        seq_value(B0, B1m, N, VS),
        once(eval_contract(Specs, Fn, [N], ensures(VS), Holds)),
        (   Holds == true -> F = F1 ; F = [mismatch(t4_specs, [N], specs_differ(seq(VS)))|F1] ).

%% ============================================================
%% R6: the window loop of G2 (two calls, F1 op F2)
%% ============================================================

%% window_extract(+Fn, +SpecsText, +Specs, -Facts, -Parts)
%  Succeeds when the body is one or more `let ... i64 ...;`, `for ... in
%  ..=... { ... }` and a tail, in the window loop's outline: with one let,
%  a loop body of a let and an assignment; with more, a tail `if`. (Two lets
%  and another tail is the two-value loop's outline.) Each part of the exact
%  shape is then a fact or its known_false. Parts = window(w(N, Seq, Walk,
%  SpecSeq)): the range's parameter; Seq = seq(L, Bs, op(Op, A, B)), the first
%  index, the K start values, the operation and its operands' lags;
%  SpecSeq the same from the ensures' recurrence; and Walk = to(H), the walk
%  reached the requires' bound, or repeats(Q), the window that ends at Q is
%  one that came before. none where not known.
window_extract(fn(_, Params, Req, Ens, Body), SpecsText, Specs, Facts,
               window(w(N, Seq, Walk, SpecSeq))) :-
    append(Lets, [range_for(X, Lo, HiE, LoopBody), tail(Tail)], Body),
    Lets \== [],
    forall(member(S, Lets), S = let(_, _, _)),
    (   Lets = [_] -> LoopBody = [let(_, _, _), assign(_, _, _)] ; Tail = if(_, _, _) ),
    length(Lets, K),
    findall(W, member(let(W, _, _), Lets), Ws),
    fact_if(Params = [param(_, i64)], window_signature(fn), F0),
    (   HiE = var(N0), memberchk(param(N0, i64), Params) -> N = N0 ; N = none ),
    (   LoopBody = [let(T0, _, _)|_] -> T = T0 ; T = none ),
    findall(PN, member(param(PN, _), Params), PNames),
    append([T|Ws], PNames, Names),
    fact_if(( T \== none, distinct_names(Names) ), names_distinct(window), F1),
    (   findall(B, ( member(let(_, mut, int(B)), Lets), i64_literal(B) ), Bs0), length(Bs0, K)
    ->  Bs = Bs0, F2 = init_literals(window)
    ;   Bs = none, F2 = known_false(init_literals(window))
    ),
    window_max_start(MaxM),
    (   X == '_', Lo = int(M), M >= K, M =< MaxM, N \== none
    ->  L is M - K, F3 = window_range(loop)
    ;   L = none, F3 = known_false(window_range(loop))
    ),
    (   window_step(LoopBody, Ws, K, Step0)
    ->  Step = Step0, F4 = window_step(loop)
    ;   Step = none, F4 = known_false(window_step(loop))
    ),
    (   ( L == none ; Bs == none )               % nothing to compare the chain with
    ->  F5 = []
    ;   last(Ws, WK),
        fact_if(window_tail(Tail, N, L, Bs, WK), early_results(window), F5a), F5 = [F5a]
    ),
    (   L \== none, Bs \== none, Step \== none -> Seq = seq(L, Bs, Step) ; Seq = none ),
    window_bound_facts(Req, N, L, Seq, Walk, F6),
    window_compare_facts(Params, N, L, K, Ens, SpecsText, Specs, SpecSeq, F7),
    append([[loop_shape(window_loop), known_false(loop_shape(two_value_loop)),
             known_false(loop_shape(flip_loop)),
             known_false(loop_shape(left_fold)), known_false(loop_shape(right_fold)),
             F0, F1, F2, F3, F4, no_exit(loop)], F5, F6, F7], Facts).

% The loop's first index is at most 8, UnifyWeaver's own limit: the specs need
% an equation for each index below it, and larger patterns were not tried
% (dot's review of d58dd4d). So K and L are at most 8 too.
window_max_start(8).

% The body is exactly `let t: i64 = wi op wj; w1 = w2; ...; wK = t;`, t an
% immutable let. The step is op(Op, A, B) with A and B the operands' lags, 1
% for wK and K for w1.
window_step([let(T, imm, op(Op, var(WA), var(WB)))|Shifts], Ws, K, op(Op, A, B)) :-
    memberchk(Op, [add, sub, mul]),
    window_shifts(Ws, T, Want), Shifts == Want,
    once(( nth1(IA, Ws, WA0), WA0 == WA )), once(( nth1(IB, Ws, WB0), WB0 == WB )),
    A is K + 1 - IA, B is K + 1 - IB.

window_shifts([W], T, [assign(W, set, var(T))]) :- !.
window_shifts([W, V|Ws], T, [assign(W, set, var(V))|As]) :- window_shifts([V|Ws], T, As).

% `if n == L { B0 } else if n == L + 1 { B1 } ... else { wK }`, a branch for
% each start value but the last.
window_tail(var(W), _, _, [_], WK) :- !, W == WK.
window_tail(if(eq(var(N1), int(I)), int(B1), Else), N, I0, [B|Bs], WK) :-
    N1 == N, I == I0, B1 == B, I1 is I0 + 1,
    window_tail(Else, N, I1, Bs, WK).

%  The requires is exactly `pos L ≤ℤ n × n ≤ℤ pos H` with H at least L, or
%  `pos L ≤ℤ n`, n the loop's parameter and L the loop's start less K.
%  values_fit holds when the loop's operations give an i64 for every n the
%  requires allows (window_walk/3); past the walk's cap nothing is said of
%  it, and walk_within_cap is false.
window_cap(1000).

window_bound_facts(Req, N, L, Seq, Walk, Facts) :-
    (   Req \== none, ( N == none ; L == none )
    ->  Walk = none, Facts = []              % nothing to compare the requires with
    ;   Req \== none,
        antt_term(Req, ReqT),
        (   ReqT = bin(both, Low, bin(le, n(N2), app(n(pos), num(H)))), N2 == N, integer(H), H >= L
        ->  true
        ;   ReqT = Low, H = none
        ),
        Low = bin(le, app(n(pos), num(L1)), n(N1)), N1 == N, L1 == L
    ->  (   Seq == none
        ->  Walk = none, Facts = [requires_bounds(window)]      % no sequence to walk
        ;   window_walk(Seq, H, Walk0),
            (   Walk0 == past_cap
            ->  Walk = none, Facts = [requires_bounds(window), known_false(walk_within_cap(window))]
            ;   Walk0 = overflow(_)
            ->  Walk = none, Facts = [requires_bounds(window), walk_within_cap(window),
                                      known_false(values_fit(window))]
            ;   Walk = Walk0,
                Facts = [requires_bounds(window), walk_within_cap(window), values_fit(window)]
            )
        )
    ;   Walk = none, Facts = [known_false(requires_bounds(window))]
    ).

%% window_walk(+Seq, +H, -Walk)
%  Follows the sequence from its start values: overflow(M), s M is the first
%  value outside i64 and the requires allows n = M; to(H), every value up to
%  the bound H fits; repeats(Q), the window s (Q - K + 1), ..., s Q is one
%  already met, all values so far fit, and later ones only repeat them; or
%  past_cap, none of these within 1000 steps. H is none when n has no bound.
%  Repeats are looked for only when the walk can't reach a bound.
window_walk(seq(L, Bs, Step), H, Walk) :-
    length(Bs, K),
    M is L + K,
    window_cap(Cap),
    (   integer(H), H - L =< Cap -> Seen = none ; list_to_assoc([Bs-true], Seen) ),
    window_walk(Cap, M, Bs, Step, H, Seen, Walk).

window_walk(Fuel, M, Win, Step, H, Seen, Walk) :-
    (   integer(H), M > H -> Walk = to(H)
    ;   Fuel =< 0 -> Walk = past_cap
    ;   window_next(Step, Win, V, Win1),
        (   \+ i64_literal(V) -> Walk = overflow(M)
        ;   Seen \== none, get_assoc(Win1, Seen, _) -> Walk = repeats(M)
        ;   ( Seen == none -> Seen1 = none ; put_assoc(Win1, Seen, true, Seen1) ),
            Fuel1 is Fuel - 1, M1 is M + 1,
            window_walk(Fuel1, M1, Win1, Step, H, Seen1, Walk)
        )
    ).

%% window_next(+Step, +Win, -V, -Win1): the next value and the window after it.
window_next(op(Op, A, B), Win, V, Win1) :-
    length(Win, K),
    IA is K + 1 - A, IB is K + 1 - B,
    nth1(IA, Win, X), nth1(IB, Win, Y),
    arith(Op, X, Y, V),
    Win = [_|Rest], append(Rest, [V], Win1).

%% window_values(+Seq, +N, -Vs): s L, ..., s N, for N at least L.
window_values(seq(L, Bs, Step), N, Vs) :-
    Count is N - L + 1,
    length(Bs, K),
    (   Count =< K
    ->  length(Vs, Count), append(Vs, _, Bs)
    ;   More is Count - K,
        window_more(More, Bs, Step, Vs1),
        append(Bs, Vs1, Vs)
    ).

window_more(0, _, _, []) :- !.
window_more(C, Win, Step, [V|Vs]) :-
    window_next(Step, Win, V, Win1),
    C1 is C - 1,
    window_more(C1, Win1, Step, Vs).

%  T7's specs side: the ensures is `result ≡ specs.P n`; P splits n by sign
%  into PN and pos 0; PN is the window recurrence; and its names resolve to
%  the generated imports.
window_compare_facts(Params, N, L, K, Ens, SpecsText, Specs, SpecSeq, Facts) :-
    (   Ens \== none, antt_term(Ens, EnsT), EnsT = bin(equiv, n(result), Rhs)
    ->  F1 = ensures_is_result_equation,
        (   N \== none, Rhs = app(spec(P0), n(N1)), N1 == N, memberchk(P0-_, Specs)
        ->  P = P0, F2 = ensures_spec_of_param
        ;   P = none, F2 = known_false(ensures_spec_of_param)
        )
    ;   F1 = known_false(ensures_is_result_equation), P = none,
        F2 = known_false(ensures_spec_of_param)
    ),
    (   P == none
    ->  F3 = [], F4 = [], Defs = [], SpecSeq = none
    ;   memberchk(P-PEqs, Specs),
        (   sign_split(P, PEqs, PN, app(n(pos), num(0)), [pos])
        ->  F3 = [sign_split_def],
            (   L == none                       % no first index to read it from
            ->  F4 = [], Defs = [P-z-'ℤ'], SpecSeq = none
            ;   memberchk(PN-PNEqs, Specs), window_recurrence(PN, PNEqs, L, K, SpecSeq0)
            ->  F4 = [window_recurrence_def], Defs = [P-z-'ℤ', PN-n-'ℤ'], SpecSeq = SpecSeq0
            ;   F4 = [known_false(window_recurrence_def)], Defs = [P-z-'ℤ'], SpecSeq = none
            )
        ;   F3 = [known_false(sign_split_def)], F4 = [], Defs = [P-z-'ℤ'], SpecSeq = none
        )
    ),
    specs_imports(SpecsText, Imports),
    window_imports_facts(Imports, Specs, SpecSeq, F5),
    def_signature_facts(SpecsText, Defs, F6),
    findall(Q, member(param(Q, _), Params), PNames),
    fact_if(\+ ( member(Q, PNames), memberchk(Q, [result, pos]) ), prelude_names_unshadowed, F7),
    append([[F1, F2], F3, F4, F5, F6, [F7]], Facts).

%  L + K literal equations and the step, in any order (they don't overlap).
%  The binder k may not hide PN, pos or suc.
window_recurrence(PN, Eqs, L, K, seq(L, Bs, op(Op, A, B))) :-
    M is L + K,
    Len is M + 1, length(Eqs, Len),
    M1 is M - 1,
    findall(V, ( between(0, M1, I), suc_pattern(I, zero, Pat),
                 once(( member(eq([Pat], Lit), Eqs), literal_z(Lit, V) )) ), Vs),
    length(Vs, M),
    length(Fill, L), append(Fill, Bs, Vs),
    member(eq([StepPat], bin(ZOp, CA, CB)), Eqs),
    suc_pattern(M, var(X), StepPat),
    atom(X), X \== '_',
    \+ memberchk(X, [PN, pos, suc]),
    zop(Op, ZOp),
    rec_call_lag(CA, PN, X, M, A), rec_call_lag(CB, PN, X, M, B),
    A >= 1, A =< K, B >= 1, B =< K, !.

%  suc^I zero, or suc^I X with I at least 1, as the reader gives patterns.
suc_pattern(0, zero, ctor(zero, [])) :- !.
suc_pattern(1, var(X), ctor(suc, [X])) :- !.
suc_pattern(I, Base, ctor(suc, [P])) :- I > 0, I1 is I - 1, suc_pattern(I1, Base, P).

literal_z(app(n(pos), num(V)), V) :- !.
literal_z(bin(minus, app(n(pos), num(0)), app(n(pos), num(V0))), V) :- V0 > 0, V is -V0.

%  PN (suc^J X), read as the lag M - J.
rec_call_lag(app(Head, Arg), PN, X, M, Lag) :-
    def_head(Head, PN),
    suc_term(Arg, X, J),
    Lag is M - J.

suc_term(n(Y), X, 0) :- !, Y == X.
suc_term(app(n(suc), T), X, J) :- suc_term(T, X, J0), J is J0 + 1.

%  The operation's own name is one of those that must resolve, and -ℤ's when
%  a literal is negative (a start value or an equation below L, which is why
%  any -ℤ in the file asks for it).
window_imports_facts(Imports, Specs, SpecSeq, Facts) :-
    findall(V, ( ( two_value_import(M, N), N \== '◌+ℤ◌'
                 ; SpecSeq = seq(_, _, op(Op, _, _)), zop_import(Op, N), M = 'RattleIntegers.Integer'
                 ; uses_minus(Specs), N = '◌-ℤ◌', M = 'RattleIntegers.Integer'
                 ),
                 import_value(Imports, Specs, M, N, V) ), Vs),
    (   memberchk(false, Vs) -> Facts = [known_false(int_names_resolved)]
    ;   memberchk(missing, Vs) -> Facts = []
    ;   Facts = [int_names_resolved]
    ).

uses_minus(Specs) :- member(_-Eqs, Specs), member(eq(_, Body), Eqs), has_minus(Body), !.
has_minus(bin(minus, _, _)) :- !.
has_minus(T) :- compound(T), arg(_, T, A), has_minus(A), !.

%% run_window_theorems(+Facts, +Parts, -Report)
run_window_theorems(Facts, window(w(N, Seq, Walk, SpecSeq)), Report) :-
    conditions(t7, Facts, R7),
    (   R7 \== ok
    ->  Report = rewrite(not_shown(R7), [])
    ;   ( N == none ; Seq == none ; Walk == none )
    ->  Report = checker_error(facts_without_shape(t7))
    ;   window_term(N, Seq, T7),
        conditions(t7_specs, Facts, RS),
        (   RS \== ok
        ->  Report = rewrite(not_shown(RS), [t7(T7)])
        ;   SpecSeq == none
        ->  Report = checker_error(facts_without_shape(t7_specs))
        ;   window_term(N, SpecSeq, TS),
            Steps = [t7(T7), t7_specs(TS)],
            (   alpha_equal(T7, TS)
            ->  Report = rewrite(matched, Steps)
            ;   Report = rewrite(not_shown(no_match(T7, TS)), Steps)
            )
        )
    ).

%  For n = pos k (the requires keeps n at L or more, and L is 0 or more), s k:
%  from_nat n (λ k. winrec op a b L [B0, ...] k).
window_term(N, seq(L, Bs, op(Op, A, B)),
            from_nat(n(N), lam(k, app(winrec(Op, num(A), num(B), num(L), Bs), n(k))))).

%% window_samples(+Fn, +Specs, +Facts, +Parts, +Options, -Report)
%  With a bound H, every n from L to H; without one, every n from L to the
%  end of the first repeat, and at least 20 of them; and the edge values
%  around it. Where the requires holds, the code must return T7's value (kind
%  t7), and the ensures must hold of the specs' sequence value (kind
%  t7_specs). A bound past the walk's cap (the window repeated before it) is
%  sampled as if there were none. Mutants: t7_off_by_one (s (k + 1)),
%  t7_swapped (the operands' lags exchanged) and t7_specs_other_base (the
%  specs' last start value plus 1).
%  Report = samples(stats(Checked, RequiresHeld), Mismatches, Range), Range =
%  checked(every(L, H), edges(Es)) or sampled(range(L, Q), edges(Es)).
window_samples(Fn, Specs, Facts, window(w(N, Seq, Walk, SpecSeq)), Options, Report) :-
    conditions(t7, Facts, R7), conditions(t7_specs, Facts, RS),
    (   R7 == ok, RS == ok, N \== none, Seq \== none, Walk \== none, SpecSeq \== none
    ->  option(mutate(Mutate), Options, none),
        Seq = seq(L, _, _),
        (   Walk = to(Hi)
        ->  Range = checked(every(L, Hi), edges(Edge))
        ;   Walk = repeats(Q), Hi is max(Q, L + 19),
            Range = sampled(range(L, Hi), edges(Edge))
        ),
        L1 is L - 1, H1 is Hi + 1,
        findall(V, ( member(V, [-9223372036854775808, -1, L1, H1, 9223372036854775807]),
                     (   Walk = to(_) -> true ; V < L ) ), Edge0),
        sort(Edge0, Edge),
        numlist(L, Hi, Ns0), append(Edge, Ns0, Ns),
        window_mutant(Mutate, Seq, Seq1), window_values(Seq1, H1, Vs0),
        (   Mutate == t7_off_by_one -> Vs0 = [_|Vs] ; Vs = Vs0 ),
        window_mutant(Mutate, specs(SpecSeq), SpecSeq1), window_values(SpecSeq1, Hi, SVs),
        foldl(window_sample_one(Specs, Fn, L, Hi, Vs, SVs), Ns, s(0, 0, [], false), s(Count, H, Found0, OutOfFuel)),
        reverse(Found0, Found),
        first_mismatch_per_kind(Found, Firsts),
        (   Firsts == [], OutOfFuel == true
        ->  Report = not_in_fragment(loop_out_of_fuel)
        ;   Report = samples(stats(Count, H), Firsts, Range)
        )
    ;   R7 \== ok -> Report = rewrite(not_shown(R7), [])
    ;   RS \== ok -> Report = rewrite(not_shown(RS), [])
    ;   Report = checker_error(facts_without_shape(t7))
    ).

window_mutant(t7_swapped, seq(L, Bs, op(Op, A, B)), seq(L, Bs, op(Op, B, A))) :- !.
window_mutant(t7_specs_other_base, specs(seq(L, Bs0, Step)), seq(L, Bs, Step)) :- !,
    append(Init, [B0], Bs0), B is B0 + 1, append(Init, [B], Bs).
window_mutant(_, specs(Seq), Seq) :- !.
window_mutant(_, Seq, Seq).

window_sample_one(Specs, Fn, L, Hi, Vs, SVs, N, s(K0, H0, F0, O0), S) :-
    once(eval_contract(Specs, Fn, [N], requires, Req)),
    (   Req == true, N >= L, N =< Hi
    ->  once(run_function(Fn, [N], [], Code)),
        (   Code = no_result(_)
        ->  S = s(K0, H0, F0, true)
        ;   K is K0 + 1, H is H0 + 1, I is N - L,
            nth0(I, Vs, V7), nth0(I, SVs, VS), !,
            (   Code == returned(V7) -> F1 = F0 ; F1 = [mismatch(t7, [N], code(Code, seq(V7)))|F0] ),
            once(eval_contract(Specs, Fn, [N], ensures(VS), Holds)),
            (   Holds == true -> F = F1 ; F = [mismatch(t7_specs, [N], specs_differ(seq(VS)))|F1] ),
            S = s(K, H, F, O0)
        )
    ;   Req == true                             % an n outside L..Hi the requires should refuse
    ->  K is K0 + 1, S = s(K, H0, [mismatch(t7, [N], requires_holds_outside(L, Hi))|F0], O0)
    ;   K is K0 + 1, S = s(K, H0, F0, O0)
    ).

%% ============================================================
%% Rewrites
%% ============================================================

%% T1: `let mut a = s; for &x in xs { a op= e; } a` becomes
%  `foldl (λ a x. a op? e) s xs` in Either Panic. op? is checked i64.
%  T2: `let mut a = b; for &x in xs.iter().rev() { a = e; } a` becomes
%  `foldr (λ x a. e?) b xs` in Either Panic, the item bound first, as in
%  foldr's step.
loop_rewrite(parts(left, Acc, InitT, X, Xs, step(Op, E), _),
             in_either_panic(app(app(app(n(foldl), lam(Acc, lam(X, CE))), InitT), param(Xs)))) :-
    step_body(Op, Acc, E, CE).
loop_rewrite(parts(right, Acc, InitT, X, Xs, step(Op, E), _),
             in_either_panic(app(app(app(n(foldr), lam(X, lam(Acc, CE))), InitT), param(Xs)))) :-
    step_body(Op, Acc, E, CE).

step_body(set, _, E, CE) :- !, checked_expr(E, CE).
step_body(Op, Acc, E, checked(Op, n(Acc), CE)) :- checked_expr(E, CE).

checked_expr(var(N), n(N)).
checked_expr(int(I), num(I)).
checked_expr(op(Op, L, R), checked(Op, A, B)) :- checked_expr(L, A), checked_expr(R, B).

%% T3: under the matched requires no step panics; drop Either Panic and
%  turn each checked operation into its ℤ operation.
t3_rewrite(in_either_panic(T1), T3) :- to_z(T1, T3a), z_base(T3a, T3).

% A literal seed or base is written pos I in the contract.
z_base(app(app(app(n(F), L), num(I)), Xs), app(app(app(n(F), L), Z), Xs)) :-
    memberchk(F, [foldl, foldr]), z_literal(I, Z), !.
z_base(T, T).

to_z(checked(Op, L, R), bin(ZOp, A, B)) :- !, zop(Op, ZOp), to_z_operand(L, A), to_z_operand(R, B).
to_z(T, T) :- atomic(T), !.
to_z(T0, T) :- T0 =.. [F|As0], maplist(to_z, As0, As), T =.. [F|As].

% An operand of a ℤ operation: a literal becomes pos n.
to_z_operand(num(I), Z) :- !, z_literal(I, Z).
to_z_operand(T, Z) :- to_z(T, Z).

%% Equal after renaming bound variables (λ names become de Bruijn indices).
alpha_equal(A, B) :- debruijn(A, [], DA), debruijn(B, [], DB), DA == DB.

debruijn(lam(X, B), S, lam(DB)) :- !, debruijn(B, [X|S], DB).
debruijn(n(X), S, D) :- !, ( nth0(I, S, Y), Y == X -> D = bound(I) ; D = free(X) ).
debruijn(T, _, T) :- atomic(T), !.
debruijn(T0, S, T) :- T0 =.. [F|As0], maplist({S}/[A0,A]>>debruijn(A0, S, A), As0, As), T =.. [F|As].

%% ============================================================
%% Sampling the theorems' statements
%% ============================================================

%% theorem_samples(+RtText, +SpecsText, +Options, -Report)
%  For each boundary and random input: T1's (or T2's) checked fold must
%  return the same value, or panic the same way, as running the code; where
%  the requires holds, T3's ℤ fold must equal the code's result.
%  Report = samples(stats(Checked, RequiresHeld), Mismatches), with the first
%  mismatch of each kind as mismatch(Kind, Args, Detail), or the rewrite
%  report when the theorems don't apply.
%  Options: runs(N) (default 2000), seed(S) (default 1), max_len(L) (default
%  6), and mutate(M), a deliberately wrong theorem the sampling must catch:
%  t1_right_fold (T1 folding from the right), t2_left_fold (T2 folding from
%  the left) or t3_ignore_requires (T3 used on every input, not only where
%  the requires holds). A mismatch's kind is the theorem: t1, t2 or t3.
%  For the flip loop (R5): T5's case split must equal the code's result, and
%  the specs' value (the ensures with T6's case split as the result) must
%  hold; kinds t5 and t6. The code's loop runs n times, so n is drawn from
%  i64_range(Lo, Hi) (default i64::MIN..999, under the search's loop fuel of
%  1000; checked as the search checks it), and the report says so:
%  samples(Stats, Mismatches, sampled(range(Lo, Hi), edges(Ns))), Ns the
%  edge values sampled before the random ones. An n whose loop runs past the
%  fuel is inconclusive, not a mismatch, and is skipped: with no mismatch on
%  the other inputs the report is then not_in_fragment(loop_out_of_fuel); a
%  mismatch on any input still gives the samples report with it. Mutants: t5_no_sign_split (the case
%  split without its negsuc case, so a negative n gives B), t5_off_by_one
%  (k + 1 flips) and t6_other_base (the pair's other base). Options also
%  take function(Name).
%  For the two-value loop (R3): every n the requires allows is checked, as
%  two_value_samples/6 says; the report is samples(Stats, Mismatches,
%  checked(every(0, H), edges(Es))). For the window loop (R6), as
%  window_samples/6 says.
theorem_samples(RtText, SpecsText, Options, Report) :-
    catch(theorem_samples_(RtText, SpecsText, Options, Report0),
          Error, error_report(Error, Report0)),
    Report = Report0.

theorem_samples_(RtText, SpecsText, Options, Report) :-
    option_function(RtText, Options, Fn),
    specs_defs(SpecsText, Specs),
    extract_any(Fn, RtText, SpecsText, Specs, Facts, Parts),
    (   Parts = flip(_)
    ->  flip_samples(Fn, Specs, Facts, Parts, Options, Report)
    ;   Parts = two_value(_)
    ->  two_value_samples(Fn, Specs, Facts, Parts, Options, Report)
    ;   Parts = window(_)
    ->  window_samples(Fn, Specs, Facts, Parts, Options, Report)
    ;   fold_samples(Fn, Specs, Facts, Parts, Options, Report)
    ).

fold_samples(Fn, Specs, Facts, Parts, Options, Report) :-
    parts_dir(Parts, Dir), fold_theorem(Dir, TL),
    conditions(TL, Facts, R1), conditions(t3, Facts, R3),
    (   R1 == ok, R3 == ok
    ->  loop_rewrite(Parts, T1), t3_rewrite(T1, T3),
        option(mutate(Mutate), Options, none),
        option(runs(Runs), Options, 2000),
        option(seed(Seed), Options, 1),
        option(max_len(MaxLen), Options, 6),
        set_random(seed(Seed)),
        Fn = fn(_, Params, _, _, _),
        findall(Args, maplist(edge_value, Params, Args), Edge),
        findall(Args, ( between(1, Runs, _), maplist(random_value(MaxLen), Params, Args) ), Random),
        append(Edge, Random, Inputs),
        foldl(sample_one(Specs, Fn, TL, T1, T3, Mutate), Inputs, s(0, 0, []), s(N, H, Found0)),
        reverse(Found0, Found),
        first_mismatch_per_kind(Found, Firsts),
        Report = samples(stats(N, H), Firsts)
    ;   R1 \== ok -> Report = rewrite(not_shown(R1), [])
    ;   Report = rewrite(not_shown(R3), [])
    ).

sample_one(Specs, Fn, TL, T1, T3, Mutate, Args, s(N0, H0, F0), s(N, H, F)) :-
    N is N0 + 1,
    Fn = fn(_, Params, _, _, _),
    findall(P=A, ( nth1(I, Params, param(P, _)), nth1(I, Args, A) ), Env),
    run_function(Fn, Args, [], Code),
    (   memberchk(Mutate, [t1_right_fold, t2_left_fold]) -> Order = reversed ; Order = own ),
    eval_loop(T1, Env, Order, Fold),
    (   Fold == Code -> F1 = F0 ; F1 = [mismatch(TL, Args, code(Code, fold(Fold)))|F0] ),
    eval_contract(Specs, Fn, Args, requires, Req),
    (   Req == true -> H is H0 + 1 ; H = H0 ),
    (   ( Req == true ; Mutate == t3_ignore_requires )
    ->  eval_z(T3, Env, Z),
        (   Code == returned(Z) -> F = F1 ; F = [mismatch(t3, Args, code(Code, z(Z)))|F1] )
    ;   F = F1
    ).

flip_samples(Fn, Specs, Facts, flip(f(N, _, B, C)), Options, Report) :-
    conditions(t5, Facts, R5), conditions(t6, Facts, R6),
    (   R5 == ok, R6 == ok, N \== none, B \== none, C \== none
    ->  option(mutate(Mutate), Options, none),
        option(runs(Runs), Options, 2000),
        option(seed(Seed), Options, 1),
        (   memberchk(i64_range(_, _), Options) -> Opts1 = Options
        ;   Opts1 = [i64_range(-9223372036854775808, 999)|Options]
        ),
        i64_range_option(Opts1, range(Lo, Hi)),
        set_random(seed(Seed)),
        Lo1 is Lo + 1, Hi1 is Hi - 1,
        findall(V, ( member(V, [Lo, Lo1, -2, -1, 0, 1, 2, 3, Hi1, Hi]),
                     V >= Lo, V =< Hi ), Edge0),
        sort(Edge0, Edge),
        findall(V, ( between(1, Runs, _), random_in(Lo, Hi, V) ), Random),
        append(Edge, Random, Ns),
        foldl(flip_sample_one(Specs, Fn, B, C, Mutate), Ns, s(0, 0, [], false), s(Count, H, Found0, OutOfFuel)),
        reverse(Found0, Found),
        first_mismatch_per_kind(Found, Firsts),
        (   Firsts == [], OutOfFuel == true
        ->  Report = not_in_fragment(loop_out_of_fuel)
        ;   Report = samples(stats(Count, H), Firsts, sampled(range(Lo, Hi), edges(Edge)))
        )
    ;   R5 \== ok -> Report = rewrite(not_shown(R5), [])
    ;   R6 \== ok -> Report = rewrite(not_shown(R6), [])
    ;   Report = checker_error(facts_without_shape(t5))
    ).

% A small value half the time, else any in the range.
random_in(Lo, Hi, V) :-
    SLo is max(Lo, -100), SHi is min(Hi, 100),
    (   SLo =< SHi, random_between(0, 1, 0) -> random_between(SLo, SHi, V)
    ;   random_between(Lo, Hi, V)
    ).

% An input whose loop runs past the fuel is skipped and remembered.
flip_sample_one(Specs, Fn, B, C, Mutate, N, s(K0, H0, F0, O0), S) :-
    run_function(Fn, [N], [], Code),
    (   Code = no_result(_)
    ->  S = s(K0, H0, F0, true)
    ;   K is K0 + 1, H is H0 + 1,                % no requires: it holds
        flip_sample_check(Specs, Fn, B, C, Mutate, N, Code, F0, F),
        S = s(K, H, F, O0)
    ).

flip_sample_check(Specs, Fn, B, C, Mutate, N, Code, F0, F) :-
    int_cases_value(N, B, Mutate, V5),
    (   Code == returned(V5) -> F1 = F0 ; F1 = [mismatch(t5, [N], code(Code, cases(V5)))|F0] ),
    (   Mutate == t6_other_base -> other_bool(C, C1) ; C1 = C ),
    int_cases_value(N, C1, none, V6),
    eval_contract(Specs, Fn, [N], ensures(V6), Holds),
    (   Holds == true -> F = F1 ; F = [mismatch(t6, [N], specs_differ(cases(V6)))|F1] ).

% int_cases n (λ k. iterate k not B) false: k flips of B for n = pos k, false
% for a negative n.
int_cases_value(N, B, Mutate, V) :-
    (   N < 0, Mutate \== t5_no_sign_split -> V = false
    ;   K0 is max(N, 0),
        ( Mutate == t5_off_by_one -> K is K0 + 1 ; K = K0 ),
        ( K mod 2 =:= 0 -> V = B ; other_bool(B, V) )
    ).

other_bool(true, false).
other_bool(false, true).

first_mismatch_per_kind(Ms, Firsts) :-
    findall(K, member(mismatch(K, _, _), Ms), Ks0), sort(Ks0, Ks),
    findall(M, ( member(K, Ks), once(( member(M, Ms), M = mismatch(K, _, _) )) ), Firsts).

% The checked fold in Either Panic: returned(V) or panic(overflow(Op)), the
% outcomes run_function/4 gives for the code. foldl's step binds the
% accumulator first and walks the list from its first item; foldr's binds the
% item first and walks from its last. Order reversed walks the other way (the
% mutants).
eval_loop(in_either_panic(app(app(app(n(Fold), lam(P1, lam(P2, Body))), InitT), param(Xs))),
          Env, Order, Outcome) :-
    value(InitT, Env, Z0),
    memberchk(Xs=List0, Env),
    fold_walk(Fold, Order, List0, List),
    catch(( foldl({Fold, P1, P2, Env, Body}/[Item, Acc0, Acc]>>( fold_env(Fold, P1, P2, Acc0, Item, Env, E),
                                       checked_value(Body, E, Acc) ),
                  List, Z0, V),
            Outcome = returned(V) ),
          rewrite_panic(Why), Outcome = panic(Why)).

fold_walk(foldl, own, L, L).
fold_walk(foldl, reversed, L, R) :- reverse(L, R).
fold_walk(foldr, own, L, R) :- reverse(L, R).
fold_walk(foldr, reversed, L, L).

fold_env(foldl, A, X, Acc0, Item, Env, [A=Acc0, X=Item|Env]).
fold_env(foldr, X, A, Acc0, Item, Env, [A=Acc0, X=Item|Env]).

checked_value(checked(Op, L, R), Env, V) :- !,
    checked_value(L, Env, A), checked_value(R, Env, B),
    arith(Op, A, B, V),
    (   V >= -9223372036854775808, V =< 9223372036854775807 -> true
    ;   throw(rewrite_panic(overflow(Op)))
    ).
checked_value(T, Env, V) :- value(T, Env, V).

eval_z(app(app(app(n(Fold), lam(P1, lam(P2, Body))), InitT), param(Xs)), Env, V) :-
    z_value(InitT, Env, Z0),
    memberchk(Xs=List0, Env),
    fold_walk(Fold, own, List0, List),
    foldl({Fold, P1, P2, Env, Body}/[Item, Acc0, Acc]>>( fold_env(Fold, P1, P2, Acc0, Item, Env, E), z_value(Body, E, Acc) ),
          List, Z0, V).

z_value(bin(Op, L, R), Env, V) :- !, z_value(L, Env, A), z_value(R, Env, B), z_arith(Op, A, B, V).
z_value(app(n(pos), num(I)), _, I) :- !.
z_value(T, Env, V) :- value(T, Env, V).

z_arith(plus, A, B, V) :- V is A + B.
z_arith(minus, A, B, V) :- V is A - B.
z_arith(times, A, B, V) :- V is A * B.

value(num(I), _, I).
value(n(N), Env, V) :- memberchk(N=V, Env).

arith(add, A, B, V) :- V is A + B.
arith(sub, A, B, V) :- V is A - B.
arith(mul, A, B, V) :- V is A * B.

% Inputs, as in contract_search.pl: boundary values, then random ones.
edge_value(param(_, i64), V) :- member(V, [0, 1, -1, 9223372036854775807, -9223372036854775808]).
edge_value(param(_, slice(i64)), L) :-
    member(L, [[], [1], [-1], [1,-1], [-1,1], [9223372036854775807],
               [-9223372036854775808], [9223372036854775807, -9223372036854775808]]).

random_value(_, param(_, i64), V) :- random_i64(V).
random_value(MaxLen, param(_, slice(i64)), L) :-
    random_between(0, MaxLen, N), length(L, N), maplist(random_i64, L).

random_i64(V) :-
    random_between(1, 10, K),
    (   K =< 3 -> random_member(V, [0, 1, -1, 2, -2, 9223372036854775807, -9223372036854775808,
                                    9223372036854775806, -9223372036854775807,
                                    4611686018427387904, -4611686018427387904])
    ;   K =< 7 -> random_between(-100, 100, V)
    ;   random_between(-9223372036854775808, 9223372036854775807, V)
    ).
