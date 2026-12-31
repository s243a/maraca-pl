:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
% Copyright (c) 2025 John William Creighton (@s243a)
%
% Tests of the rewrite checker (prolog/rewrite_check.pl) and of
% scripts/rewrite_check.pl. Run from the repository's root:
%     swipl -g run_tests -t halt tests/test_rewrite.pl
%
% The checks below were written in UnifyWeaver's tests/test_rattle_target.pl,
% where they run on the code the Rattle target generates. Here they run on
% that code as files in tests/fixtures/rewrite/: the same text, so the same
% edits make the same mutants. Each file there equals UnifyWeaver's golden
% file of that name (len_from_max, a test predicate with base i64::MAX, has
% no golden file and was written out from the generator). The standalone
% counter-example search checks the contracts without the Prolog source.

% Load library(yall) first, as a host program may: then the lambdas in the
% modules below are compiled at load time, and a lambda's global variables
% must be declared ({Free}/[X]>>Goal) or they are lost. UnifyWeaver's tests
% load the modules in that state.
:- use_module(library(yall)).
:- use_module('../prolog/rewrite_check').
:- use_module('../prolog/contract_search').
:- use_module('../prolog/rewrite_outcome').
:- use_module(library(plunit)).
:- use_module(library(readutil)).
:- use_module(library(process)).
:- use_module(library(apply)).
:- use_module(library(lists)).

fixture(Name, Ext, Path) :-
    source_file(user:fixture(_, _, _), Here),
    file_directory_name(Here, TestDir),
    format(atom(Path), '~w/fixtures/rewrite/~w~w', [TestDir, Name, Ext]).

golden_rt(Name, Text) :-
    fixture(Name, '.rt', F), read_file_to_string(F, Text, [encoding(utf8)]).
golden_specs(Name, Text) :-
    fixture(Name, '_specs.antt', F), read_file_to_string(F, Text, [encoding(utf8)]).

plain_step(Pred, Code, Specs) :- golden_rt(Pred, Code), golden_specs(Pred, Specs).
list_plain(Pred, Code, Specs) :- golden_rt(Pred, Code), golden_specs(Pred, Specs).
fact_plain(Code, Specs) :- golden_rt(factorial, Code), golden_specs(factorial, Specs).
step_golden(Pred, Rt, Sp) :- golden_rt(Pred, Rt), golden_specs(Pred, Sp).

% The UnifyWeaver checks report each case by label; a failed case is
% recorded, and the plunit test that ran it fails and lists it.
:- dynamic failed/1.
check(T, Goal) :-
    (   catch(Goal, E, (print_message(error, E), fail))
    ->  true
    ;   assertz(failed(T))
    ).
check_fmt(Fmt, Args, Goal) :- format(atom(T), Fmt, Args), check(T, Goal).

no_failures(Goal) :-
    retractall(failed(_)),
    with_output_to(string(_), call(Goal)),
    findall(T, failed(T), Fs),
    (   Fs == [] -> true
    ;   forall(member(T, Fs), format(user_error, "  failed: ~w~n", [T])), fail
    ).

%% ============================================================
%% Checks ported from UnifyWeaver
%% ============================================================

edit(none, S, S).
edit(append_line(Line), S0, S) :- atomics_to_string([S0, "\n", Line, "\n"], S).

edit(Old-New, S0, S) :-
    once(sub_string(S0, B, _, A, Old)),
    sub_string(S0, 0, B, _, Pre), sub_string(S0, _, A, 0, Post),
    atomics_to_string([Pre, New, Post], S).



% step_pred(Step, Pred, Loop): a predicate of each new step, and the loop it gets.
step_pred(add_one, count_items, "    for _ in items {\n        acc += 1;\n    }\n").

step_pred(sub, sub_fold, "    for &item in items {\n        acc -= item;\n    }\n").

step_pred(mul, mul_fold, "    for &item in items {\n        acc *= item;\n    }\n").

% The rewrite check on each step: T1 then T3, matched against the ensures,
% the theorems sampled, then mutants it must not pass.
step_rewrite(Pred, CodeEdits, SpecsEdits, Opts, Report) :-
    plain_step(Pred, Code0, Specs0),
    foldl(edit, CodeEdits, Code0, Code),
    foldl(edit, SpecsEdits, Specs0, Specs),
    rewrite_check(Code, Specs, Opts, Report).

step_rewrite_expect(Pred, Label, CodeEdits, SpecsEdits, Opts, Pattern) :-
    format(atom(T), 'Rattle: rewrite ~w (~w/3)', [Label, Pred]),
    check(T,
        ( step_rewrite(Pred, CodeEdits, SpecsEdits, Opts, R),
          (   subsumes_term(Pattern, R) -> true
          ;   format('  expected ~q,~n  got ~q~n', [Pattern, R]), fail
          ) )).

% step_t3(Pred, T3): the ℤ fold T3 must give.
step_t3(count_items, app(app(app(n(foldl), lam(acc, lam('_', bin(plus, n(acc), app(n(pos), num(1)))))), n(seed)), param(items))).

step_t3(sub_fold, app(app(app(n(foldl), lam(acc, lam(item, bin(minus, n(acc), n(item))))), n(seed)), param(items))).

step_t3(mul_fold, app(app(app(n(foldl), lam(acc, lam(item, bin(times, n(acc), n(item))))), n(seed)), param(items))).

test_steps_rewrite_check :-
    forall(step_t3(Pred, Want),
        (   format(atom(T), 'Rattle: rewrite of ~w/3 by T1 and T3 matches its ensures', [Pred]),
            check(T,
                ( step_rewrite(Pred, [], [], [], R),
                  R = rewrite(matched, [t1(_), t3(T3)]), T3 == Want,
                  step_golden(Pred, Rt, Sp), rewrite_check(Rt, Sp, [], rewrite(matched, _)) ))
        )).

test_steps_theorem_samples :-
    forall(step_pred(_, Pred, _),
        check_fmt('Rattle: T1 and T3 agree with the ~w/3 code on sampled inputs', [Pred],
            ( plain_step(Pred, Code, Specs),
              theorem_samples(Code, Specs, [runs(2000), seed(1)], R),
              (   R = samples(stats(N, H), []), H > 0
              ->  format('  ~d sampled inputs, requires held on ~d~n', [N, H])
              ;   format('  ~q~n', [R]), fail
              ) ))),
    % For - and *, the order of the fold shows only in where it panics: from
    % i64::MAX, [1, -1] returns left to right and overflows right to left.
    % (Acc + 1 can't tell the order, so it has no such check.)
    forall(member(Pred, [sub_fold, mul_fold]),
        check_fmt('Rattle: sampling catches T1 folding ~w/3 from the right', [Pred],
            ( plain_step(Pred, Code, Specs),
              theorem_samples(Code, Specs, [mutate(t1_right_fold)], R),
              R = samples(_, Ms),
              memberchk(mismatch(t1, _, code(_, fold(_))), Ms) ))),
    forall(step_pred(_, Pred, _),
        check_fmt('Rattle: sampling catches T3 used without its requires (~w/3)', [Pred],
            ( plain_step(Pred, Code, Specs),
              theorem_samples(Code, Specs, [mutate(t3_ignore_requires)], R),
              R = samples(_, Ms),
              memberchk(mismatch(t3, _, code(panic(_), z(_))), Ms) ))).

test_steps_rewrite_mutants :-
    % A requires that checks only the final value: T3 doesn't apply.
    step_rewrite_expect(sub_fold, 'T3 does not apply when the requires checks only the final value',
        [], ["Fits 64 total × PrefixDifferencesFit"-"PrefixDifferencesFit"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t1(_)])),
    step_rewrite_expect(mul_fold, 'T3 does not apply when the requires checks only the final product',
        [], ["Fits 64 total × PrefixProductsFit"-"PrefixProductsFit"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t1(_)])),
    % A prefix rule for another step: sums are not products.
    step_rewrite_expect(mul_fold, 'T3 does not apply when the requires bounds running sums',
        [], ["PrefixProductsFit (total *ℤ x)"-"PrefixProductsFit (total +ℤ x)"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t1(_)])),
    step_rewrite_expect(mul_fold, 'T3 does not apply to a body that adds',
        ["acc *= item"-"acc += item"], [], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t1(_)])),
    step_rewrite_expect(count_items, 'T3 does not apply when the rule counts by two',
        [], ["PrefixCountsFit (total +ℤ pos 1)"-"PrefixCountsFit (total +ℤ pos 2)"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t1(_)])),
    step_rewrite_expect(count_items, 'T3 does not apply when the rule names the item it ignores',
        [], ["PrefixCountsFit total (_ ∷ rest)"-"PrefixCountsFit total (x ∷ rest)"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t1(_)])),
    % Swapped operands: H - Acc is a step the checker reads, but not the rule's.
    step_rewrite_expect(sub_fold, 'T3 does not apply when the body swaps the operands',
        ["acc -= item"-"acc = item - acc"], [], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t1(_)])),
    step_rewrite_expect(sub_fold, 'does not match an ensures that adds',
        ["total -ℤ x"-"total +ℤ x"], [], [],
        rewrite(not_shown(no_match(_, _)), [t1(_), t3(_)])),
    step_rewrite_expect(mul_fold, 'does not match an ensures with the operands swapped',
        ["total *ℤ x"-"x *ℤ total"], [], [],
        rewrite(not_shown(no_match(_, _)), [t1(_), t3(_)])),
    % A bare 1 is a natural number in AnTT, not the ℤ literal pos 1. The
    % counter-example search can't tell them apart; the rewrite can.
    step_rewrite_expect(count_items, 'does not match an ensures with the bare literal 1',
        ["+ℤ pos 1"-"+ℤ 1"], [], [],
        rewrite(not_shown(no_match(_, _)), [t1(_), t3(_)])),
    % Imports of the step's operator, and of pos.
    step_rewrite_expect(sub_fold, 'T3 is unknown when the -ℤ import is missing',
        [], ["use ℤ, ◌-ℤ◌"-"use ℤ"], [],
        rewrite(not_shown(unknown(t3, [operators_resolved])), [t1(_)])),
    step_rewrite_expect(mul_fold, 'T3 does not apply when *ℤ comes from another module',
        [], ["from RattleIntegers.Integer use ℤ, ◌*ℤ◌"-"from RattleIntegers.Integer use ℤ\nfrom Other.Integer use ◌*ℤ◌"], [],
        rewrite(not_shown(does_not_apply(t3, [operators_resolved])), [t1(_)])),
    step_rewrite_expect(count_items, 'T3 is unknown when the pos import is missing',
        [], ["use ℤ, pos, ◌+ℤ◌"-"use ℤ, ◌+ℤ◌"], [],
        rewrite(not_shown(unknown(t3, [operators_resolved])), [t1(_)])),
    % dot's review of f7d5e92: a pattern binder named pos hides the imported
    % pos, so `pos +ℤ pos 1` would only look like the rule; and one named like
    % the definition stands in for its unqualified self-call.
    step_rewrite_expect(count_items, 'T3 does not apply when a rule binder is named pos',
        [], ["PrefixCountsFit total (_ ∷ rest) = Fits 64 total × PrefixCountsFit (total +ℤ pos 1) rest"-
             "PrefixCountsFit pos (_ ∷ rest) = Fits 64 pos × PrefixCountsFit (pos +ℤ pos 1) rest"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t1(_)])),
    step_rewrite_expect(sub_fold, 'T3 does not apply when a rule binder is named like the definition',
        [], ["PrefixDifferencesFit total (x ∷ rest) = Fits 64 total × PrefixDifferencesFit (total -ℤ x) rest"-
             "PrefixDifferencesFit total (x ∷ PrefixDifferencesFit) = Fits 64 total × PrefixDifferencesFit (total -ℤ x) PrefixDifferencesFit"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t1(_)])),
    % A parameter named pos hides the prelude's pos in the ensures.
    step_rewrite_expect(count_items, 'does not compare when a parameter hides pos',
        ["seed: i64"-"pos: i64", "= seed;"-"= pos;", "PrefixCountsFit seed"-"PrefixCountsFit pos",
         ") seed items.now }"-") pos items.now }"], [], [],
        rewrite(not_shown(does_not_apply(compare, [prelude_names_unshadowed])), [t1(_), t3(_)])),
    % The reader refuses an item pattern it can't read, rather than guess.
    step_rewrite_expect(count_items, 'is outside the fragment for a body that reads `_`',
        ["acc += 1"-"acc += _"], [], [],
        not_in_fragment(_)).

% The rewrite check (R1) covers accumulator folds only, so it claims nothing
% for factorial's loop; its contract rests on the search alone.
test_factorial_rewrite_claims_nothing :-
    check('Rattle: rewrite check claims nothing for factorial/2',
        ( fact_plain(Code, Specs), rewrite_check(Code, Specs, [], R),
          R = rewrite(not_shown(_), []) )).

% The rewrite check on each right fold (slice R2): T2 then T3, matched against
% the ensures, the theorems sampled, then mutants it must not pass.
list_rewrite(Pred, CodeEdits, SpecsEdits, Opts, Report) :-
    list_plain(Pred, Code0, Specs0),
    foldl(edit, CodeEdits, Code0, Code),
    foldl(edit, SpecsEdits, Specs0, Specs),
    rewrite_check(Code, Specs, Opts, Report).

list_rewrite_expect(Pred, Label, CodeEdits, SpecsEdits, Opts, Pattern) :-
    format(atom(T), 'Rattle: rewrite ~w (~w/2)', [Label, Pred]),
    check(T,
        ( list_rewrite(Pred, CodeEdits, SpecsEdits, Opts, R),
          (   subsumes_term(Pattern, R) -> true
          ;   format('  expected ~q,~n  got ~q~n', [Pattern, R]), fail
          ) )).

% list_t2(Pred, T2, T3): the checked right fold T2 must give, and the ℤ fold
% T3 must give.
list_t2(list_length,
    in_either_panic(app(app(app(n(foldr), lam('_', lam(acc, checked(add, n(acc), num(1))))), num(0)), param(items))),
    app(app(app(n(foldr), lam('_', lam(acc, bin(plus, n(acc), app(n(pos), num(1)))))), app(n(pos), num(0))), param(items))).

list_t2(sum_right,
    in_either_panic(app(app(app(n(foldr), lam(item, lam(acc, checked(add, n(item), n(acc))))), num(0)), param(items))),
    app(app(app(n(foldr), lam(item, lam(acc, bin(plus, n(item), n(acc))))), app(n(pos), num(0))), param(items))).

list_t2(sub_right,
    in_either_panic(app(app(app(n(foldr), lam(item, lam(acc, checked(sub, n(item), n(acc))))), num(1)), param(items))),
    app(app(app(n(foldr), lam(item, lam(acc, bin(minus, n(item), n(acc))))), app(n(pos), num(1))), param(items))).

list_t2(mul_right,
    in_either_panic(app(app(app(n(foldr), lam(item, lam(acc, checked(mul, n(item), n(acc))))), num(1)), param(items))),
    app(app(app(n(foldr), lam(item, lam(acc, bin(times, n(item), n(acc))))), app(n(pos), num(1))), param(items))).

test_list_fold_rewrite_check :-
    forall(list_t2(Pred, Want2, Want3),
        check_fmt('Rattle: rewrite of ~w/2 by T2 and T3 matches its ensures', [Pred],
            ( list_rewrite(Pred, [], [], [], R),
              R = rewrite(matched, [t2(T2), t3(T3)]), T2 == Want2, T3 == Want3,
              rewrite_claim(R, Claim),
              Claim == "rewrite matched under checker rules; not Rattle-proved",
              format(atom(RtF), 'tests/fixtures/rewrite/~w.rt', [Pred]),
              format(atom(AnttF), 'tests/fixtures/rewrite/~w_specs.antt', [Pred]),
              read_file_to_string(RtF, Rt, [encoding(utf8)]),
              read_file_to_string(AnttF, Sp, [encoding(utf8)]),
              rewrite_check(Rt, Sp, [], rewrite(matched, _)) ))),
    check('Rattle: rewrite of len_from_max/2 (base i64::MAX) by T2 and T3 matches its ensures',
        ( list_rewrite(len_from_max, [], [], [], rewrite(matched, [t2(_), t3(_)])) )).

test_list_fold_theorem_samples :-
    forall(member(Pred, [list_length, sum_right, sub_right, mul_right, len_from_max]),
        check_fmt('Rattle: T2 and T3 agree with the ~w/2 code on sampled inputs', [Pred],
            ( list_plain(Pred, Code, Specs),
              theorem_samples(Code, Specs, [runs(2000), seed(1)], R),
              (   R = samples(stats(N, H), []), H > 0
              ->  format('  ~d sampled inputs, requires held on ~d~n', [N, H])
              ;   format('  ~q~n', [R]), fail
              ) ))),
    % The order of the fold shows in the result for - and in where it panics
    % for + and *. (Acc + 1 can't tell the order, so it has no such check.)
    forall(member(Pred, [sum_right, sub_right, mul_right]),
        check_fmt('Rattle: sampling catches T2 folding ~w/2 from the left', [Pred],
            ( list_plain(Pred, Code, Specs),
              theorem_samples(Code, Specs, [mutate(t2_left_fold)], R),
              R = samples(_, Ms),
              memberchk(mismatch(t2, _, code(_, fold(_))), Ms) ))),
    check('Rattle: sampling catches T2 folding sub_right/2 from the left on [1, -1]',
        ( list_plain(sub_right, Code1, Specs1),
          theorem_samples(Code1, Specs1, [mutate(t2_left_fold)], R1),
          R1 = samples(_, Ms1),
          memberchk(mismatch(t2, [[1, -1]], code(returned(3), fold(returned(-1)))), Ms1) )),
    forall(member(Pred, [sum_right, sub_right, mul_right, len_from_max]),
        check_fmt('Rattle: sampling catches T3 used without its requires (~w/2)', [Pred],
            ( list_plain(Pred, Code, Specs),
              theorem_samples(Code, Specs, [mutate(t3_ignore_requires)], R),
              R = samples(_, Ms),
              memberchk(mismatch(t3, _, code(panic(_), z(_))), Ms) ))).

test_list_fold_rewrite_mutants :-
    list_rewrite_expect(sum_right, 'T2 does not apply when the loop also writes another variable',
        ["acc = item + acc;"-"let mut count: i64 = 0;\n        count += 1;\n        acc = item + acc;"], [], [],
        rewrite(not_shown(does_not_apply(t2, [assigns_only(loop, acc), one_statement_step(loop),
                                              step_reads_allowed(loop), step_arith_only(loop)])), [])),
    list_rewrite_expect(sum_right, 'is unknown when the extractor misses a fact',
        [], [], [drop_facts([no_exit(loop)])],
        rewrite(not_shown(unknown(t2, [no_exit(loop)])), [])),
    list_rewrite_expect(sum_right, 'gives a checker error on a contradictory fact',
        [], [], [extra_facts([known_false(foldr_resolved)])],
        checker_error(conflict(foldr_resolved))),
    list_rewrite_expect(sum_right, 'T3 does not apply when the requires checks only the final sum',
        [], ["RightSumsFit base (x ∷ rest) = RightSumsFit base rest × Fits 64"-"RightSumsFit base (x ∷ rest) = Fits 64"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t2(_)])),
    list_rewrite_expect(sub_right, 'T3 does not apply when the rule folds with another step',
        [], ["foldr (λ item total. item -ℤ total) base rest"-"foldr (λ item total. item +ℤ total) base rest"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t2(_)])),
    list_rewrite_expect(sub_right, 'T3 does not apply when the rule swaps the step operands',
        [], ["Fits 64 (x -ℤ foldr (λ item total. item -ℤ total) base rest)"-"Fits 64 (foldr (λ item total. item -ℤ total) base rest -ℤ x)"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t2(_)])),
    list_rewrite_expect(mul_right, 'T3 does not apply when the rule bounds running sums',
        [], ["Fits 64 (x *ℤ foldr"-"Fits 64 (x +ℤ foldr"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t2(_)])),
    list_rewrite_expect(sum_right, 'T3 does not apply when a rule binder is named foldr',
        [], ["RightSumsFit base (x ∷ rest) = RightSumsFit base rest × Fits 64 (x +ℤ foldr (λ item total. item +ℤ total) base rest)"-
             "RightSumsFit foldr (x ∷ rest) = RightSumsFit foldr rest × Fits 64 (x +ℤ foldr (λ item total. item +ℤ total) foldr rest)"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t2(_)])),
    list_rewrite_expect(sub_right, 'T3 does not apply when the requires names another base',
        ["specs.RightDifferencesFit (pos 1)"-"specs.RightDifferencesFit (pos 2)"], [], [],
        rewrite(not_shown(does_not_apply(t3, [requires_is_fits_fold])), [t2(_)])),
    list_rewrite_expect(sub_right, 'T3 does not apply without a requires',
        ["    requires { specs.RightDifferencesFit (pos 1) items.now }\n"-""], [], [],
        rewrite(not_shown(does_not_apply(t3, [requires_is_fits_fold])), [t2(_)])),
    % Swapped operands in the body: `acc = acc - item` is not the right fold's
    % step, the item on the left.
    list_rewrite_expect(sub_right, 'T3 does not apply when the body swaps the operands',
        ["acc = item - acc"-"acc = acc - item"], [], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t2(_)])),
    % Walking the list from left to right makes it T1's loop, and the right
    % prefix-fits rule is not the left one.
    list_rewrite_expect(sub_right, 'T3 does not apply when the body walks from left to right',
        ["items.iter().rev()"-"items"], [], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t1(_)])),
    list_rewrite_expect(sum_right, 'T3 does not apply to the left-to-right loop of acc += item',
        ["for &item in items.iter().rev() {\n        acc = item + acc;"-"for &item in items {\n        acc += item;"], [], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t1(_)])),
    list_rewrite_expect(sub_right, 'does not match an ensures with the operands swapped',
        ["ensures { result ≡ foldr (λ item total. item -ℤ total)"-"ensures { result ≡ foldr (λ item total. total -ℤ item)"], [], [],
        rewrite(not_shown(no_match(_, _)), [t2(_), t3(_)])),
    list_rewrite_expect(sum_right, 'does not match an ensures with the operands swapped (no commutation rule)',
        ["ensures { result ≡ foldr (λ item total. item +ℤ total)"-"ensures { result ≡ foldr (λ item total. total +ℤ item)"], [], [],
        rewrite(not_shown(no_match(_, _)), [t2(_), t3(_)])),
    list_rewrite_expect(sub_right, 'does not match an ensures with another base',
        ["total) (pos 1) items.now }"-"total) (pos 2) items.now }"], [], [],
        rewrite(not_shown(no_match(_, _)), [t2(_), t3(_)])),
    % A bare 1 is a natural number in AnTT, not the ℤ literal pos 1; the search
    % can't tell them apart, the rewrite can.
    list_rewrite_expect(sub_right, 'does not match an ensures with the bare base 1',
        ["total) (pos 1) items.now }"-"total) 1 items.now }"], [], [],
        rewrite(not_shown(no_match(_, _)), [t2(_), t3(_)])),
    list_rewrite_expect(sub_right, 'is unknown when the ensures folds from the left',
        ["ghost { from std.List use foldr }"-"ghost { from std.List use foldl }",
         "foldr (λ item total. item -ℤ total)"-"foldl (λ total item. item -ℤ total)"], [], [],
        rewrite(not_shown(unknown(compare, [foldr_resolved])), [t2(_), t3(_)])),
    list_rewrite_expect(sub_right, 'is unknown when the foldr ghost import is commented out',
        ["ghost { from std.List use foldr };"-"// ghost { from std.List use foldr };"], [], [],
        rewrite(not_shown(unknown(compare, [foldr_resolved])), [t2(_), t3(_)])),
    list_rewrite_expect(sub_right, 'is outside the fragment when the specs do not import foldr',
        [], ["use List, [], foldr, ◌∷◌"-"use List, [], ◌∷◌"], [],
        not_in_fragment(not_imported(foldr))),
    list_rewrite_expect(sub_right, 'T3 is unknown when the -ℤ import is missing',
        [], ["use ℤ, ◌-ℤ◌"-"use ℤ"], [],
        rewrite(not_shown(unknown(t3, [operators_resolved])), [t2(_)])),
    list_rewrite_expect(list_length, 'T3 is unknown when the pos import is missing',
        [], ["use ℤ, pos, ◌+ℤ◌"-"use ℤ, ◌+ℤ◌"], [],
        rewrite(not_shown(unknown(t3, [operators_resolved])), [t2(_)])),
    list_rewrite_expect(list_length, 'T3 does not apply when the rule counts by two',
        [], ["base rest +ℤ pos 1)"-"base rest +ℤ pos 2)"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t2(_)])),
    list_rewrite_expect(list_length, 'T3 does not apply when the rule names the item it ignores',
        [], ["RightCountsFit base (_ ∷ rest)"-"RightCountsFit base (x ∷ rest)"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t2(_)])),
    % A parameter named foldr hides std.List's foldr in the ensures.
    list_rewrite_expect(sub_right, 'does not compare when a parameter hides foldr',
        ["items: &[i64]"-"foldr: &[i64]", "in items.iter()"-"in foldr.iter()",
         "(pos 1) items.now }"-"(pos 1) foldr.now }", "(pos 1) items.now }"-"(pos 1) foldr.now }"], [], [],
        rewrite(not_shown(does_not_apply(compare, [prelude_names_unshadowed])), [t2(_), t3(_)])),
    % dot's review of bd0ba3b: a literal outside i64 (which rustc refuses) is
    % not a seed or a step the rewrite claims a fold from, whatever the contract
    % says. The largest i64 base still matches.
    list_rewrite_expect(list_length, 'T2 does not apply to a base outside i64',
        ["acc: i64 = 0;"-"acc: i64 = 9223372036854775808;",
         "(pos 0) items.now }"-"(pos 9223372036854775808) items.now }",
         "(pos 0) items.now }"-"(pos 9223372036854775808) items.now }"], [], [],
        rewrite(not_shown(does_not_apply(t2, [init_pure(acc)])), [])),
    list_rewrite_expect(list_length, 'matches from the base i64::MAX',
        ["acc: i64 = 0;"-"acc: i64 = 9223372036854775807;",
         "(pos 0) items.now }"-"(pos 9223372036854775807) items.now }",
         "(pos 0) items.now }"-"(pos 9223372036854775807) items.now }"], [], [],
        rewrite(matched, [t2(_), t3(_)])),
    list_rewrite_expect(list_length, 'T2 does not apply to a step literal outside i64',
        ["acc += 1"-"acc += 9223372036854775808", "+ℤ pos 1)"-"+ℤ pos 9223372036854775808)"],
        ["+ℤ pos 1)"-"+ℤ pos 9223372036854775808)"], [],
        rewrite(not_shown(does_not_apply(t2, [step_arith_only(loop)])), [])),
    step_rewrite_expect(count_items, 'T1 does not apply to a step literal outside i64',
        ["acc += 1"-"acc += 9223372036854775808", "+ℤ pos 1)"-"+ℤ pos 9223372036854775808)"],
        ["+ℤ pos 1)"-"+ℤ pos 9223372036854775808)"], [],
        rewrite(not_shown(does_not_apply(t1, [step_arith_only(loop)])), [])),
    check('Rattle: rewrite claims nothing for a right-fold mutant it does not match',
        ( list_rewrite(sub_right, ["acc = item - acc"-"acc = acc - item"], [], [], R),
          rewrite_claim(R, C), C \== "rewrite matched under checker rules; not Rattle-proved" )).

% Check 9: rewrite check, slice R1 of docs/proposals/RATTLE_REWRITE_PROOFS.md
% (tests/rattle_check/rewrite_check.pl). T1 turns the loop into a checked
% left fold in Either Panic; T3, under a requires that is the resolved
% prefix-fits definition, turns it into a fold over ℤ; the result must equal
% the ensures. A match is "rewrite matched under checker rules; not
% Rattle-proved": it trusts T1 and T3, which are sampled below. Each side
% condition is read in three values; a missing fact is unknown, a fact and
% its known_false together are a checker error.
rewrite_mutant(CodeEdits, SpecsEdits, Opts, Report) :-
    golden_rt(test_sum, Code0),
    golden_specs(test_sum, Specs0),
    foldl(edit, CodeEdits, Code0, Code),
    foldl(edit, SpecsEdits, Specs0, Specs),
    rewrite_check(Code, Specs, Opts, Report).

rewrite_expect(Label, CodeEdits, SpecsEdits, Opts, Pattern) :-
    check(Label,
        ( rewrite_mutant(CodeEdits, SpecsEdits, Opts, R),
          (   subsumes_term(Pattern, R) -> true
          ;   format('  expected ~q,~n  got ~q~n', [Pattern, R]), fail
          ) )).

test_rewrite_check :-
    check('Rattle: rewrite of test_sum by T1 and T3 matches its ensures',
        ( rewrite_mutant([], [], [], R),
          R = rewrite(matched, [t1(T1), t3(T3)]),
          T1 = in_either_panic(app(app(app(n(foldl), lam(acc, lam(item, checked(add, n(acc), n(item))))), n(seed)), param(items))),
          T3 = app(app(app(n(foldl), lam(acc, lam(item, bin(plus, n(acc), n(item))))), n(seed)), param(items)),
          rewrite_claim(R, Claim),
          Claim == "rewrite matched under checker rules; not Rattle-proved",
          format('  ~s~n', [Claim]) )),
    check('Rattle: rewrite check also matches the golden test_sum files',
        ( read_file_to_string('tests/fixtures/rewrite/test_sum.rt', Rt, [encoding(utf8)]),
          read_file_to_string('tests/fixtures/rewrite/test_sum_specs.antt', Sp, [encoding(utf8)]),
          rewrite_check(Rt, Sp, [], rewrite(matched, _)) )).

% The theorems' statements on sampled inputs: T1's checked fold against the
% code, panics included, and T3's ℤ fold where the requires holds. Two wrong
% theorems show the sampling can fail: T1 folding from the right misses
% MAX with [1, -1] (the code panics at MAX + 1), and T3 used without its
% requires misses MAX with [1].
test_rewrite_theorem_samples :-
    check('Rattle: T1 and T3 agree with the code on sampled inputs',
        ( golden_rt(test_sum, Code),
          golden_specs(test_sum, Specs),
          theorem_samples(Code, Specs, [runs(2000), seed(1)], R),
          (   R = samples(stats(N, H), []), H > 0
          ->  format('  ~d sampled inputs, requires held on ~d~n', [N, H])
          ;   format('  ~q~n', [R]), fail
          ) )),
    check('Rattle: sampling catches T1 folding from the right',
        ( golden_rt(test_sum, Code1),
          golden_specs(test_sum, Specs1),
          theorem_samples(Code1, Specs1, [mutate(t1_right_fold)], R1),
          R1 = samples(_, Ms1),
          memberchk(mismatch(t1, [[1, -1], 9223372036854775807],
                             code(panic(overflow(add)), fold(returned(9223372036854775807)))), Ms1) )),
    check('Rattle: sampling catches T3 used without its requires',
        ( golden_rt(test_sum, Code2),
          golden_specs(test_sum, Specs2),
          theorem_samples(Code2, Specs2, [mutate(t3_ignore_requires)], R2),
          R2 = samples(_, Ms2),
          memberchk(mismatch(t3, [[1], 9223372036854775807],
                             code(panic(overflow(add)), z(9223372036854775808))), Ms2) )).

% Mutants the rewrite check must not pass. The note's four: another
% variable written in the loop (T1 doesn't apply), a requires that checks only
% the final sum (T3 doesn't apply), a fact the extractor misses (unknown), a
% contradictory fact (checker error). Then #4514's mutants and two gaps.
test_rewrite_mutants :-
    rewrite_expect('Rattle: rewrite T1 does not apply when the loop also writes another variable',
        [ "acc += item;"-"let mut count: i64 = 0;\n        count += 1;\n        acc += item;" ], [], [],
        rewrite(not_shown(does_not_apply(t1, [assigns_only(loop, acc), one_statement_step(loop),
                                              step_reads_allowed(loop), step_arith_only(loop)])), [])),
    rewrite_expect('Rattle: rewrite T3 does not apply when the requires checks only the final sum',
        [], ["Fits 64 total × PrefixSumsFit"-"PrefixSumsFit"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t1(_)])),
    rewrite_expect('Rattle: rewrite is unknown when the extractor misses a fact',
        [], [], [drop_facts([no_exit(loop)])],
        rewrite(not_shown(unknown(t1, [no_exit(loop)])), [])),
    rewrite_expect('Rattle: rewrite gives a checker error on a contradictory fact',
        [], [], [extra_facts([known_false(fits_resolved)])],
        checker_error(conflict(fits_resolved))),
    rewrite_expect('Rattle: rewrite T3 does not apply to a body that subtracts',
        ["acc += item"-"acc -= item"], [], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step])), [t1(_)])),
    rewrite_expect('Rattle: rewrite does not match an ensures that drops the seed',
        ["x) seed items.now }"-"x) 0 items.now }"], [], [],
        rewrite(not_shown(no_match(_, _)), [t1(_), t3(_)])),
    rewrite_expect('Rattle: rewrite T3 does not apply when the requires names another seed',
        ["specs.PrefixSumsFit seed"-"specs.PrefixSumsFit 0"], [], [],
        rewrite(not_shown(does_not_apply(t3, [requires_is_fits_fold])), [t1(_)])),
    rewrite_expect('Rattle: rewrite T3 does not apply without a requires',
        ["    requires { specs.PrefixSumsFit seed items.now }\n"-""], [], [],
        rewrite(not_shown(does_not_apply(t3, [requires_is_fits_fold])), [t1(_)])),
    % Three values: without the import, Fits is unresolved (no evidence
    % either way), so T3 is unknown rather than inapplicable.
    rewrite_expect('Rattle: rewrite T3 is unknown when Fits is not imported',
        [], ["from Rattle.core.specs.Numbers.Int use Fits\n"-""], [],
        rewrite(not_shown(unknown(t3, [fits_resolved])), [t1(_)])),
    % A gap, not a bug: no commutation rule in R1, so x +ℤ total is not shown.
    rewrite_expect('Rattle: rewrite reports an ensures with swapped operands as not shown',
        ["λ total x. total +ℤ x"-"λ total x. x +ℤ total"], [], [],
        rewrite(not_shown(no_match(_, _)), [t1(_), t3(_)])),
    % dot's review of 9c3d090: a `let` before the loop can shadow a parameter
    % the contracts name; on ([], 7) this body returns 0, the ensures 7.
    rewrite_expect('Rattle: rewrite T1 does not apply when a let shadows a parameter',
        ["    let mut acc"-"    let seed: i64 = 0;\n    let mut acc"], [], [],
        rewrite(not_shown(does_not_apply(t1, [loop_shape(left_fold)])), [])),
    rewrite_expect('Rattle: rewrite T1 does not apply when the loop variable reuses a parameter name',
        ["for &item in items {\n        acc += item;"-"for &seed in items {\n        acc += seed;"], [], [],
        rewrite(not_shown(does_not_apply(t1, [names_distinct(loop)])), [])),
    % Imports come from the readers' parses, so a commented-out import counts
    % as missing (unknown), and Fits from another module doesn't apply.
    rewrite_expect('Rattle: rewrite is unknown when the foldl ghost import is commented out',
        ["ghost { from std.List use foldl };"-"// ghost { from std.List use foldl };"], [], [],
        rewrite(not_shown(unknown(compare, [foldl_resolved])), [t1(_), t3(_)])),
    rewrite_expect('Rattle: rewrite T3 is unknown when the Fits import is commented out',
        [], ["from Rattle.core.specs.Numbers.Int use Fits"-"-- from Rattle.core.specs.Numbers.Int use Fits"], [],
        rewrite(not_shown(unknown(t3, [fits_resolved])), [t1(_)])),
    rewrite_expect('Rattle: rewrite T3 does not apply when Fits comes from another module',
        [], ["from Rattle.core.specs.Numbers.Int use Fits"-"from Other.Numbers use Fits"], [],
        rewrite(not_shown(does_not_apply(t3, [fits_resolved])), [t1(_)])),
    % dot's review of f7d80bc: +ℤ, ∷, [] and the types are checked against
    % the generated specs' import set and the definition's signature.
    rewrite_expect('Rattle: rewrite T3 is unknown when the ℤ operator import is missing',
        [], ["from RattleIntegers.Integer use ℤ, ◌+ℤ◌\n"-""], [],
        rewrite(not_shown(unknown(t3, [operators_resolved])), [t1(_)])),
    rewrite_expect('Rattle: rewrite T3 does not apply when +ℤ comes from another module',
        [], ["from RattleIntegers.Integer use ℤ, ◌+ℤ◌"-"from Other.Integer use ℤ, ◌+ℤ◌"], [],
        rewrite(not_shown(does_not_apply(t3, [operators_resolved])), [t1(_)])),
    rewrite_expect('Rattle: rewrite T3 does not apply when ∷ comes from another module',
        [], ["from std.List use List, [], ◌∷◌"-"from std.List use List, []\nfrom Other.List use ◌∷◌"], [],
        rewrite(not_shown(does_not_apply(t3, [operators_resolved])), [t1(_)])),
    rewrite_expect('Rattle: rewrite T3 does not apply when the definition has another signature',
        [], ["PrefixSumsFit : ℤ → List ℤ → Type 0"-"PrefixSumsFit : ℤ → ℤ → Type 0"], [],
        rewrite(not_shown(does_not_apply(t3, [def_signature_matches])), [t1(_)])),
    rewrite_expect('Rattle: rewrite T3 is unknown when the definition has no signature',
        [], ["pub PrefixSumsFit : ℤ → List ℤ → Type 0\n"-""], [],
        rewrite(not_shown(unknown(t3, [def_signature_matches])), [t1(_)])),
    check('Rattle: rewrite claims nothing for a mutant it does not match',
        ( rewrite_mutant(["acc += item"-"acc -= item"], [], [], R),
          rewrite_claim(R, C), C \== "rewrite matched under checker rules; not Rattle-proved" )).

%% ============================================================
%% R5: the flip loop of S2.5's mutual pair (is_even/1, is_odd/1)
%% ============================================================

% The file has both functions; is_even's comes first, so a one-place edit of
% a line both share changes is_even's.
flip_rewrite(Fn, CodeEdits, SpecsEdits, Opts, Report) :-
    golden_rt(is_even, Code0), golden_specs(is_even, Specs0),
    foldl(edit, CodeEdits, Code0, Code),
    foldl(edit, SpecsEdits, Specs0, Specs),
    rewrite_check(Code, Specs, [function(Fn)|Opts], Report).

flip_expect(Fn, Label, CodeEdits, SpecsEdits, Opts, Pattern) :-
    format(atom(T), 'Rattle: rewrite ~w (~w/1)', [Label, Fn]),
    check(T,
        ( flip_rewrite(Fn, CodeEdits, SpecsEdits, Opts, R),
          (   subsumes_term(Pattern, R) -> true
          ;   format('  expected ~q,~n  got ~q~n', [Pattern, R]), fail
          ) )).

flip_cases(B, int_cases(n(n), lam(k, app(app(app(n(iterate), n(not)), n(B)), n(k))), n(false))).

test_flip_rewrite_check :-
    forall(member(Fn-B, [is_even-true, is_odd-false]),
        check_fmt('Rattle: rewrite of ~w/1 by T5 and T6 matches its ensures', [Fn],
            ( flip_rewrite(Fn, [], [], [], R),
              flip_cases(B, Want),
              R == rewrite(matched, [t5(Want), t6(Want)]),
              rewrite_claim(R, "rewrite matched under checker rules; not Rattle-proved") ))),
    check('Rattle: the two-function file needs function(Name)',
        ( golden_rt(is_even, Rt), golden_specs(is_even, Sp),
          rewrite_check(Rt, Sp, [], R),
          R == not_in_fragment(functions([is_even, is_odd])) )),
    check('Rattle: function(Name) of a function the file lacks is refused',
        ( golden_rt(is_even, Rt), golden_specs(is_even, Sp),
          rewrite_check(Rt, Sp, [function(is_zero)], R2),
          R2 == not_in_fragment(no_function(is_zero)) )).

test_flip_theorem_samples :-
    forall(member(Fn, [is_even, is_odd]),
        check_fmt('Rattle: T5 and T6 agree with the ~w/1 code and specs on sampled inputs', [Fn],
            ( golden_rt(is_even, Rt), golden_specs(is_even, Sp),
              theorem_samples(Rt, Sp, [function(Fn), runs(2000), seed(1)], R),
              (   R = samples(stats(N, N), [], sampled(range(-9223372036854775808, 999), edges(Es))),
                  N > 2000,
                  % dot's review of 449d76a: the report says what was sampled.
                  subset([-9223372036854775808, -9223372036854775807, -1, 0, 1, 998, 999], Es)
              ->  format('  ~d sampled inputs~n', [N])
              ;   format('  ~q~n', [R]), fail
              ) ))),
    % Past the loop fuel is inconclusive, not a mismatch; a bad range is an
    % error, checked as the search checks it.
    check('Rattle: T5 sampling past the loop fuel (n up to 1001) is inconclusive',
        ( golden_rt(is_even, Rt1), golden_specs(is_even, Sp1),
          theorem_samples(Rt1, Sp1, [function(is_even), i64_range(-9223372036854775808, 1001)], R1),
          R1 == not_in_fragment(loop_out_of_fuel) )),
    % dot's review of 2a9fa0f: a mismatch found on another input still wins
    % over the fuel (here n = 0 under one flip too many).
    check('Rattle: T5 sampling reports a mismatch even when other n run past the fuel',
        ( golden_rt(is_even, Rt3), golden_specs(is_even, Sp3),
          theorem_samples(Rt3, Sp3, [function(is_even), mutate(t5_off_by_one),
                                     i64_range(-9223372036854775808, 1001)], R3),
          R3 = samples(_, Ms3, _), memberchk(mismatch(t5, _, _), Ms3),
          sample_outcome(R3, Code3, _), Code3 == 1 )),
    check('Rattle: T5 sampling refuses a malformed range',
        ( golden_rt(is_even, Rt2), golden_specs(is_even, Sp2),
          catch(( theorem_samples(Rt2, Sp2, [function(is_even), i64_range(5, 1)], _), E = none ),
                error(E0, _), E = E0),
          E == domain_error(i64_range, 5-1) )),
    % Each wrong theorem is caught. Without the negsuc case, a negative n
    % gives the start state, which is is_even's true but is_odd's false, so
    % that mutant shows only on is_even.
    forall(member(Fn-M-K, [is_even-t5_no_sign_split-t5,
                           is_even-t5_off_by_one-t5, is_odd-t5_off_by_one-t5,
                           is_even-t6_other_base-t6, is_odd-t6_other_base-t6]),
        check_fmt('Rattle: sampling catches the wrong theorem ~w on ~w/1', [M, Fn],
            ( golden_rt(is_even, Rt), golden_specs(is_even, Sp),
              theorem_samples(Rt, Sp, [function(Fn), mutate(M)], R),
              R = samples(_, Ms, _),
              memberchk(mismatch(K, _, _), Ms) ))).

test_flip_rewrite_mutants :-
    % The code.
    flip_expect(is_even, 'does not match when is_even starts in the other state',
        ["let mut at_is_even: bool = true;"-"let mut at_is_even: bool = false;"], [], [],
        rewrite(not_shown(no_match(_, _)), [t5(_), t6(_)])),
    flip_expect(is_even, 'T5 does not apply to a loop over 0..=n',
        ["for _ in 1..=n"-"for _ in 0..=n"], [], [],
        rewrite(not_shown(does_not_apply(t5, [flip_range(loop)])), [])),
    flip_expect(is_even, 'T5 does not apply to a loop that binds its index',
        ["for _ in 1..=n"-"for i in 1..=n"], [], [],
        rewrite(not_shown(does_not_apply(t5, [flip_range(loop)])), [])),
    flip_expect(is_even, 'T5 does not apply to a body that sets the state',
        ["at_is_even = !at_is_even;"-"at_is_even = true;"], [], [],
        rewrite(not_shown(does_not_apply(t5, [flip_step(loop)])), [])),
    flip_expect(is_even, 'T5 does not apply without the guard 0 <= n',
        ["0 <= n && at_is_even\n}"-"at_is_even\n}"], [], [],
        rewrite(not_shown(does_not_apply(t5, [result_guard(flip)])), [])),
    flip_expect(is_even, 'T5 does not apply with the guard 1 <= n',
        ["0 <= n && at_is_even\n}"-"1 <= n && at_is_even\n}"], [], [],
        rewrite(not_shown(does_not_apply(t5, [result_guard(flip)])), [])),
    flip_expect(is_even, 'T5 does not apply to a state that is not mut',
        ["let mut at_is_even: bool = true;"-"let at_is_even: bool = true;"], [], [],
        rewrite(not_shown(does_not_apply(t5, [init_bool_literal(state)])), [])),
    flip_expect(is_even, 'T5 does not apply when the state is named like the parameter',
        ["let mut at_is_even: bool = true;\n    for _ in 1..=n {\n        at_is_even = !at_is_even;\n    }\n    0 <= n && at_is_even"-
         "let mut n: bool = true;\n    for _ in 1..=n {\n        n = !n;\n    }\n    0 <= n && n"], [], [],
        rewrite(not_shown(does_not_apply(t5, _)), [])),
    flip_expect(is_even, 'is reported against T1 when the body is not the flip loop',
        ["let mut at_is_even: bool = true;\n    for _ in 1..=n {\n        at_is_even = !at_is_even;\n    }\n    0 <= n && at_is_even"-
         "0 <= n"], [], [],
        rewrite(not_shown(does_not_apply(t1, _)), [])),
    % dot's review of 449d76a: R5 takes exactly one i64 parameter and no
    % requires; the specs need one signature per definition.
    flip_expect(is_even, 'T5 does not apply to a second parameter',
        ["pub fn is_even(n: i64) -> bool"-"pub fn is_even(n: i64, m: i64) -> bool"], [], [],
        rewrite(not_shown(does_not_apply(t5, [flip_signature(fn)])), [])),
    flip_expect(is_even, 'T5 does not apply to a duplicate parameter',
        ["pub fn is_even(n: i64) -> bool"-"pub fn is_even(n: i64, n: i64) -> bool"], [], [],
        rewrite(not_shown(does_not_apply(t5, [flip_signature(fn)|_])), [])),
    flip_expect(is_even, 'T5 does not apply to a function with a requires',
        ["    ensures { result ≡ specs.EvenSpec n }"-"    requires { pos 0 ≤ℤ n }\n    ensures { result ≡ specs.EvenSpec n }"], [], [],
        rewrite(not_shown(does_not_apply(t5, [flip_signature(fn)])), [])),
    flip_expect(is_even, 'T6 does not apply when EvenSpec has two signatures',
        [], ["pub EvenSpec : ℤ → Bool\n"-"pub EvenSpec : ℤ → Bool\npub EvenSpec : ℤ → ℤ\n"], [],
        rewrite(not_shown(does_not_apply(t6, [def_signatures_match])), [t5(_)])),
    flip_expect(is_even, 'T6 does not apply when EvenSpec has the same signature twice',
        [], ["pub EvenSpec : ℤ → Bool\n"-"pub EvenSpec : ℤ → Bool\npub EvenSpec : ℤ → Bool\n"], [],
        rewrite(not_shown(does_not_apply(t6, [def_signatures_match])), [t5(_)])),
    flip_expect(is_even, 'T6 does not apply when EvenNat is defined twice',
        [], ["  EvenNat (suc k) = OddNat k\n"-"  EvenNat (suc k) = OddNat k\n  EvenNat zero = true\n  EvenNat (suc k) = OddNat k\n"], [],
        rewrite(not_shown(does_not_apply(t6, [mutual_pair_def])), [t5(_)])),
    % The specs.
    flip_expect(is_even, 'does not match an ensures that names the other definition',
        ["ensures { result ≡ specs.EvenSpec n }"-"ensures { result ≡ specs.OddSpec n }"], [], [],
        rewrite(not_shown(no_match(_, _)), [t5(_), t6(_)])),
    flip_expect(is_even, 'T6 does not apply when the ensures does not apply a definition to n',
        ["ensures { result ≡ specs.EvenSpec n }"-"ensures { result ≡ true }"], [], [],
        rewrite(not_shown(does_not_apply(t6, [ensures_spec_of_param])), [t5(_)])),
    flip_expect(is_even, 'T6 does not apply when both bases are true',
        [], ["OddNat zero = false"-"OddNat zero = true"], [],
        rewrite(not_shown(does_not_apply(t6, [mutual_pair_def])), [t5(_)])),
    flip_expect(is_even, 'T6 does not apply when EvenNat calls itself',
        [], ["EvenNat (suc k) = OddNat k"-"EvenNat (suc k) = EvenNat k"], [],
        rewrite(not_shown(does_not_apply(t6, [mutual_pair_def])), [t5(_)])),
    flip_expect(is_even, 'T6 does not apply when a binder hides the other definition',
        [], ["EvenNat (suc k) = OddNat k"-"EvenNat (suc OddNat) = OddNat OddNat"], [],
        rewrite(not_shown(does_not_apply(t6, [mutual_pair_def])), [t5(_)])),
    flip_expect(is_even, 'T6 does not apply when a negative n gives true',
        [], ["EvenSpec (negsuc _) = false"-"EvenSpec (negsuc _) = true"], [],
        rewrite(not_shown(does_not_apply(t6, [sign_split_def])), [t5(_)])),
    flip_expect(is_even, 'T6 does not apply when Bool comes from another module',
        [], ["from std.Bool use Bool, false, true"-"from std.Bool use false, true\nfrom Other.Bool use Bool"], [],
        rewrite(not_shown(does_not_apply(t6, [bool_resolved])), [t5(_)])),
    flip_expect(is_even, 'T6 is unknown when the Bool import is missing',
        [], ["from std.Bool use Bool, false, true"-"from std.Bool use false, true"], [],
        rewrite(not_shown(unknown(t6, [bool_resolved])), [t5(_)])),
    flip_expect(is_even, 'T6 does not apply when EvenSpec has another signature',
        [], ["pub EvenSpec : ℤ → Bool"-"pub EvenSpec : ℕ → Bool"], [],
        rewrite(not_shown(does_not_apply(t6, [def_signatures_match])), [t5(_)])),
    flip_expect(is_even, 'T6 is unknown when OddNat has no signature',
        [], ["  pub OddNat : ℕ → Bool\n"-""], [],
        rewrite(not_shown(unknown(t6, [def_signatures_match])), [t5(_)])),
    check('Rattle: specs that name true without importing it are refused',
        ( flip_rewrite(is_even, [], ["from std.Bool use Bool, false, true"-"from std.Bool use Bool, false"], [], R),
          R == not_in_fragment(not_imported(true)) )),
    % The extractor's facts.
    flip_expect(is_even, 'T5 is unknown when the extractor misses a fact',
        [], [], [drop_facts([flip_step(loop)])],
        rewrite(not_shown(unknown(t5, [flip_step(loop)])), [])),
    flip_expect(is_even, 'is a checker error when a fact is stated both ways',
        [], [], [extra_facts([known_false(result_guard(flip))])],
        checker_error(conflict(result_guard(flip)))),
    check('Rattle: rewrite claims nothing for a flip mutant it does not match',
        ( flip_rewrite(is_even, ["for _ in 1..=n"-"for _ in 0..=n"], [], [], R2),
          rewrite_claim(R2, C), C \== "rewrite matched under checker rules; not Rattle-proved" )).

%% ============================================================
%% R3: the two-value loop of S2.4 (Fibonacci, test_fib/2)
%% ============================================================

fib_rewrite(CodeEdits, SpecsEdits, Opts, Report) :-
    golden_rt(test_fib, Code0), golden_specs(test_fib, Specs0),
    foldl(edit, CodeEdits, Code0, Code),
    foldl(edit, SpecsEdits, Specs0, Specs),
    rewrite_check(Code, Specs, Opts, Report).

fib_expect(Label, CodeEdits, SpecsEdits, Opts, Pattern) :-
    format(atom(T), 'Rattle: rewrite ~w (test_fib/2)', [Label]),
    check(T,
        ( fib_rewrite(CodeEdits, SpecsEdits, Opts, R),
          (   subsumes_term(Pattern, R) -> true
          ;   format('  expected ~q,~n  got ~q~n', [Pattern, R]), fail
          ) )).

fib_seq(S0, S1, on_nat(n(n), lam(k, app(app(app(n(linrec), num(S0)), num(S1)), n(k))))).

% An iterative Fibonacci, the Prolog source's values (test_fib/2 itself is
% exponential; UnifyWeaver's tests check this against it on 0..20).
fib_source([N], F) :- N >= 0, fib_iter(N, 0, 1, F).
fib_iter(0, A, _, A) :- !.
fib_iter(K, A, B, F) :- K1 is K - 1, C is A + B, fib_iter(K1, B, C, F).

test_fib_rewrite_check :-
    check('Rattle: rewrite of test_fib/2 by T4 matches its ensures',
        ( fib_rewrite([], [], [], R),
          fib_seq(0, 1, Want),
          R == rewrite(matched, [t4(Want), t4_specs(Want)]),
          rewrite_claim(R, "rewrite matched under checker rules; not Rattle-proved") )),
    fib_expect('matches with the step written curr + prev',
        ["let next: i64 = prev + curr;"-"let next: i64 = curr + prev;"], [], [],
        rewrite(matched, _)),
    fib_expect('matches with the specs step written FibNat k +ℤ FibNat (suc k)',
        [], ["FibNat (suc k) +ℤ FibNat k"-"FibNat k +ℤ FibNat (suc k)"], [],
        rewrite(matched, _)),
    % The search reads (suc zero) and (suc (suc k)), and reuses FibNat's
    % values, so n = 92 is within the contract fuel.
    check('Rattle: the search checks test_fib/2 on every n from 0 to 92',
        ( golden_rt(test_fib, Rt1), golden_specs(test_fib, Sp1),
          forall(between(0, 92, N), classify_input(Rt1, Sp1, fib_source, [N], held(ok))),
          classify_input(Rt1, Sp1, fib_source, [93], refused(panics)),
          classify_input(Rt1, Sp1, fib_source, [-1], refused(stronger)) )),
    check('Rattle: the search finds a wrong base in the specs',
        ( golden_rt(test_fib, Rt2), golden_specs(test_fib, Sp20),
          edit("FibNat (suc zero) = pos 1"-"FibNat (suc zero) = pos 2", Sp20, Sp2),
          classify_input(Rt2, Sp2, fib_source, [1], held(cex(ensures_violated, _))) )),
    % dot's review of a24725f: the reused values belong to one contract's
    % evaluation, so specs with the same name and arguments but another
    % definition, evaluated next, get their own values; and an evaluation
    % that fails leaves nothing behind for the next.
    check('Rattle: reused definition values do not cross from one evaluation to the next',
        ( golden_rt(test_fib, Rt4), golden_specs(test_fib, Sp4),
          edit("FibNat zero = pos 0"-"FibNat zero = pos 5", Sp4, Sp4b),
          classify_input(Rt4, Sp4, fib_source, [10], V4a), V4a == held(ok),
          classify_input(Rt4, Sp4b, fib_source, [10], V4b), V4b = held(cex(ensures_violated, _)),
          classify_input(Rt4, Sp4, fib_source, [10], V4c), V4c == held(ok),
          edit("FibNat zero = pos 0\n"-"", Sp4, Sp4c),
          classify_input(Rt4, Sp4c, fib_source, [10], V4d), V4d == not_in_fragment(no_equation_matches('FibNat')),
          classify_input(Rt4, Sp4, fib_source, [10], V4e), V4e == held(ok) )),
    check('Rattle: a nested zero must be imported',
        ( golden_rt(test_fib, Rt3), golden_specs(test_fib, Sp30),
          edit("from Prim.Native.Nat use suc, zero, ℕ"-"from Prim.Native.Nat use suc, ℕ", Sp30, Sp3),
          classify_input(Rt3, Sp3, fib_source, [1], V),
          V == not_in_fragment(not_imported(zero)) )).

test_fib_theorem_samples :-
    check('Rattle: T4 agrees with the test_fib/2 code and specs on every n from 0 to 92',
        ( golden_rt(test_fib, Rt0), golden_specs(test_fib, Sp0),
          theorem_samples(Rt0, Sp0, [], R0),
          R0 == samples(stats(97, 93), [],
                       checked(every(0, 92), edges([-9223372036854775808, -1, 93, 9223372036854775807]))),
          sample_outcome(R0, 0, [Line]),
          sub_string(Line, _, _, _, "every n the requires allows, 0..92") )),
    forall(member(M-K, [t4_off_by_one-t4, t4_specs_other_base-t4_specs]),
        check_fmt('Rattle: sampling catches the wrong theorem ~w on test_fib/2', [M],
            ( golden_rt(test_fib, Rt), golden_specs(test_fib, Sp),
              theorem_samples(Rt, Sp, [mutate(M)], R),
              R = samples(_, Ms, _),
              memberchk(mismatch(K, _, _), Ms),
              sample_outcome(R, 1, _) ))).

% dot's review of a24725f: T4 for other seeds, the bound at H = 0, and the
% cap on H.
fib_other(CodeEdits, SpecsEdits, R, S) :-
    golden_rt(test_fib, Code0), golden_specs(test_fib, Specs0),
    foldl(edit, CodeEdits, Code0, Code),
    foldl(edit, SpecsEdits, Specs0, Specs),
    rewrite_check(Code, Specs, [], R),
    theorem_samples(Code, Specs, [], S).

test_fib_other_seeds :-
    check('Rattle: T4 matches seeds (2, 3) against specs from (3, 5), checked on every n in 0..10',
        ( fib_other(["let mut prev: i64 = 1;"-"let mut prev: i64 = 2;",
                     "let mut curr: i64 = 0;"-"let mut curr: i64 = 3;",
                     "n ≤ℤ pos 92"-"n ≤ℤ pos 10"],
                    ["FibNat zero = pos 0"-"FibNat zero = pos 3",
                     "FibNat (suc zero) = pos 1"-"FibNat (suc zero) = pos 5"], R1, S1),
          fib_seq(3, 5, W1),
          R1 == rewrite(matched, [t4(W1), t4_specs(W1)]),
          S1 = samples(stats(_, 11), [], checked(every(0, 10), _)),
          sample_outcome(S1, 0, _) )),
    % With H = 0 the loop adds nothing, so P0 + C0 (here 2^63) is not bounded.
    check('Rattle: T4 matches at H = 0 when the first sum, never evaluated, is outside i64',
        ( fib_other(["let mut prev: i64 = 1;"-"let mut prev: i64 = 9223372036854775807;",
                     "let mut curr: i64 = 0;"-"let mut curr: i64 = 1;",
                     "n ≤ℤ pos 92"-"n ≤ℤ pos 0"],
                    ["FibNat zero = pos 0"-"FibNat zero = pos 1",
                     "FibNat (suc zero) = pos 1"-"FibNat (suc zero) = pos 9223372036854775808"], R2, S2),
          fib_seq(1, 9223372036854775808, W2),
          R2 == rewrite(matched, [t4(W2), t4_specs(W2)]),
          S2 = samples(stats(_, 1), [], checked(every(0, 0), _)),
          sample_outcome(S2, 0, _) )),
    check('Rattle: T4 does not apply at H = 1 when the first sum is outside i64',
        ( fib_other(["let mut prev: i64 = 1;"-"let mut prev: i64 = 9223372036854775807;",
                     "let mut curr: i64 = 0;"-"let mut curr: i64 = 1;",
                     "n ≤ℤ pos 92"-"n ≤ℤ pos 1"], [], R3, _),
          R3 == rewrite(not_shown(does_not_apply(t4, [stops_before_next(two_value)])), []) )),
    % Zero seeds never overflow, so only the cap stops a huge H: not shown, at
    % once, with nothing walked or allocated.
    forall(member(H, [1001, 1000000000000, 100000000000000000000]),
        check_fmt('Rattle: T4 is not shown for zero seeds with H = ~w, past the cap', [H],
            ( format(string(Bound), "n ≤ℤ pos ~d", [H]),
              fib_other(["let mut prev: i64 = 1;"-"let mut prev: i64 = 0;",
                         "n ≤ℤ pos 92"-Bound],
                        ["FibNat (suc zero) = pos 1"-"FibNat (suc zero) = pos 0"], R4, S4),
              R4 == rewrite(not_shown(does_not_apply(t4, [bound_within_cap(two_value)])), []),
              S4 == R4,
              sample_outcome(S4, 2, _) ))),
    check('Rattle: T4 matches zero seeds at the cap, H = 1000, checked on every n',
        ( fib_other(["let mut prev: i64 = 1;"-"let mut prev: i64 = 0;",
                     "n ≤ℤ pos 92"-"n ≤ℤ pos 1000"],
                    ["FibNat (suc zero) = pos 1"-"FibNat (suc zero) = pos 0"], R5, S5),
          R5 = rewrite(matched, _),
          S5 = samples(stats(_, 1001), [], checked(every(0, 1000), _)),
          sample_outcome(S5, 0, _) )).

test_fib_rewrite_mutants :-
    % The code.
    fib_expect('does not match when prev starts at 0',
        ["let mut prev: i64 = 1;"-"let mut prev: i64 = 0;"], [], [],
        rewrite(not_shown(no_match(_, _)), [t4(_), t4_specs(_)])),
    % From (1, 1) the loop gives Fib (n + 1), which leaves i64 at n = 92.
    fib_expect('T4 does not apply when curr starts at 1 and n may reach 92',
        ["let mut curr: i64 = 0;"-"let mut curr: i64 = 1;"], [], [],
        rewrite(not_shown(does_not_apply(t4, [stops_before_next(two_value)])), [])),
    fib_expect('does not match when curr starts at 1 and n stays at 90 or less',
        ["let mut curr: i64 = 0;"-"let mut curr: i64 = 1;", "n ≤ℤ pos 92"-"n ≤ℤ pos 90"], [], [],
        rewrite(not_shown(no_match(_, _)), [t4(_), t4_specs(_)])),
    fib_expect('T4 does not apply to a state that is not mut',
        ["let mut prev: i64 = 1;"-"let prev: i64 = 1;"], [], [],
        rewrite(not_shown(does_not_apply(t4, [init_pair(state)])), [])),
    fib_expect('T4 does not apply to a loop over 0..=n',
        ["for _ in 1..=n"-"for _ in 0..=n"], [], [],
        rewrite(not_shown(does_not_apply(t4, [two_value_range(loop)])), [])),
    fib_expect('T4 does not apply to a loop that binds its index',
        ["for _ in 1..=n"-"for i in 1..=n"], [], [],
        rewrite(not_shown(does_not_apply(t4, [two_value_range(loop)])), [])),
    fib_expect('T4 does not apply when the assignments come in the other order',
        ["prev = curr;\n        curr = next;"-"curr = next;\n        prev = curr;"], [], [],
        rewrite(not_shown(does_not_apply(t4, [two_value_step(loop)])), [])),
    fib_expect('T4 does not apply to a step prev + prev',
        ["let next: i64 = prev + curr;"-"let next: i64 = prev + prev;"], [], [],
        rewrite(not_shown(does_not_apply(t4, [two_value_step(loop)])), [])),
    fib_expect('T4 does not apply to a result of prev',
        ["        curr = next;\n    }\n    curr\n"-"        curr = next;\n    }\n    prev\n"], [], [],
        rewrite(not_shown(does_not_apply(t4, [result_curr(two_value)])), [])),
    fib_expect('T4 does not apply when the step\'s let is named like the parameter',
        ["let next: i64 = prev + curr;\n        prev = curr;\n        curr = next;"-
         "let n: i64 = prev + curr;\n        prev = curr;\n        curr = n;"], [], [],
        rewrite(not_shown(does_not_apply(t4, [names_distinct(two_value)])), [])),
    fib_expect('T4 does not apply to a second parameter',
        ["pub fn test_fib(n: i64) -> i64"-"pub fn test_fib(n: i64, m: i64) -> i64"], [], [],
        rewrite(not_shown(does_not_apply(t4, [two_value_signature(fn)])), [])),
    fib_expect('T4 does not apply when the requires lets n reach 93',
        ["n ≤ℤ pos 92"-"n ≤ℤ pos 93"], [], [],
        rewrite(not_shown(does_not_apply(t4, [stops_before_next(two_value)])), [])),
    fib_expect('T4 does not apply without the lower bound',
        ["pos 0 ≤ℤ n × n ≤ℤ pos 92"-"n ≤ℤ pos 92"], [], [],
        rewrite(not_shown(does_not_apply(t4, [requires_bounds(two_value)])), [])),
    fib_expect('T4 does not apply without a requires',
        ["    requires { pos 0 ≤ℤ n × n ≤ℤ pos 92 }\n"-""], [], [],
        rewrite(not_shown(does_not_apply(t4, [requires_bounds(two_value)])), [])),
    fib_expect('is reported against T1 when the body is not the two-value loop',
        ["let mut prev: i64 = 1;\n"-""], [], [],
        rewrite(not_shown(does_not_apply(t1, _)), [])),
    % The specs.
    fib_expect('does not match when FibNat zero is pos 1',
        [], ["FibNat zero = pos 0"-"FibNat zero = pos 1"], [],
        rewrite(not_shown(no_match(_, _)), [t4(_), t4_specs(_)])),
    fib_expect('does not match when FibNat (suc zero) is pos 2',
        [], ["FibNat (suc zero) = pos 1"-"FibNat (suc zero) = pos 2"], [],
        rewrite(not_shown(no_match(_, _)), [t4(_), t4_specs(_)])),
    fib_expect('T4 specs side does not apply to a step that adds FibNat (suc k) twice',
        [], ["FibNat (suc k) +ℤ FibNat k"-"FibNat (suc k) +ℤ FibNat (suc k)"], [],
        rewrite(not_shown(does_not_apply(t4_specs, [recurrence_def])), [t4(_)])),
    fib_expect('T4 specs side does not apply to a fourth equation',
        [], ["FibNat (suc zero) = pos 1\n"-"FibNat (suc zero) = pos 1\nFibNat zero = pos 0\n"], [],
        rewrite(not_shown(does_not_apply(t4_specs, [recurrence_def])), [t4(_)])),
    fib_expect('T4 specs side does not apply when a binder hides pos',
        [], ["FibNat (suc (suc k)) = FibNat (suc k) +ℤ FibNat k"-
             "FibNat (suc (suc pos)) = FibNat (suc pos) +ℤ FibNat pos"], [],
        rewrite(not_shown(does_not_apply(t4_specs, [recurrence_def])), [t4(_)])),
    fib_expect('T4 specs side does not apply when a negative n gives pos 1',
        [], ["FibSpec (negsuc _) = pos 0"-"FibSpec (negsuc _) = pos 1"], [],
        rewrite(not_shown(does_not_apply(t4_specs, [sign_split_def])), [t4(_)])),
    fib_expect('T4 specs side does not apply when the ensures names FibNat',
        ["specs.FibSpec n"-"specs.FibNat n"], [], [],
        rewrite(not_shown(does_not_apply(t4_specs, [sign_split_def|_])), [t4(_)])),
    fib_expect('T4 specs side does not apply when the ensures does not apply a definition to n',
        ["ensures { result ≡ specs.FibSpec n }"-"ensures { result ≡ pos 0 }"], [], [],
        rewrite(not_shown(does_not_apply(t4_specs, [ensures_spec_of_param])), [t4(_)])),
    fib_expect('T4 specs side does not apply when FibSpec has another signature',
        [], ["pub FibSpec : ℤ → ℤ"-"pub FibSpec : ℤ → ℕ"], [],
        rewrite(not_shown(does_not_apply(t4_specs, [def_signatures_match])), [t4(_)])),
    fib_expect('T4 specs side is unknown when FibNat has no signature',
        [], ["pub FibNat : ℕ → ℤ\n"-""], [],
        rewrite(not_shown(unknown(t4_specs, [def_signatures_match])), [t4(_)])),
    fib_expect('T4 specs side is unknown when the +ℤ import is missing',
        [], ["use negsuc, pos, ℤ, ◌+ℤ◌"-"use negsuc, pos, ℤ"], [],
        rewrite(not_shown(unknown(t4_specs, [int_names_resolved])), [t4(_)])),
    fib_expect('T4 specs side does not apply when +ℤ comes from another module',
        [], ["use negsuc, pos, ℤ, ◌+ℤ◌"-"use negsuc, pos, ℤ\nfrom Other.Integer use ◌+ℤ◌"], [],
        rewrite(not_shown(does_not_apply(t4_specs, [int_names_resolved])), [t4(_)])),
    % The extractor's facts.
    fib_expect('T4 is unknown when the extractor misses a fact',
        [], [], [drop_facts([two_value_step(loop)])],
        rewrite(not_shown(unknown(t4, [two_value_step(loop)])), [])),
    fib_expect('is a checker error when a fact is stated both ways',
        [], [], [extra_facts([known_false(result_curr(two_value))])],
        checker_error(conflict(result_curr(two_value)))),
    check('Rattle: rewrite claims nothing for a two-value mutant it does not match',
        ( fib_rewrite(["for _ in 1..=n"-"for _ in 0..=n"], [], [], R2),
          rewrite_claim(R2, C), C \== "rewrite matched under checker rules; not Rattle-proved" )).

%% ============================================================
%% R6: the window loop of G2 (two calls, F1 op F2)
%% ============================================================

% UnifyWeaver's golden files for five predicates: F1 * F2 from 1, 2; Perrin's
% sequence, decrements 2 and 3 from 3, 0, 2; F(N - 2) - F(N - 1) from -3, 5 at
% 1 and 2; F1 - F2 from 0, 1, whose values repeat and so have no upper bound;
% and F(N - 1) + F(N - 1) from 1.
% window_case(Name, L, Bases, winrec's operation and lags, Hi)
window_case(mul_fib,      0, [1, 2],    op(mul, 1, 2), 10).
window_case(perrin,       0, [3, 0, 2], op(add, 2, 3), 155).
window_case(sub_from_one, 1, [-3, 5],   op(sub, 2, 1), 89).
window_case(period_six,   0, [0, 1],    op(sub, 1, 2), none).
window_case(doubling,     0, [1],       op(add, 1, 1), 62).
% dot's review of d58dd4d: with decrements 2 and 4, n = 6 needs only even
% numbers and SWI gives 0, but the loop computes n = 5, which leaves i64, so
% the domain ends at 4; and i64::MIN as a base value, written pos 0 -ℤ pos 2^63.
window_case(skip_odd,     0, [0, 9223372036854775807, 0, 9223372036854775807], op(add, 2, 4), 4).
window_case(min_base,     0, [-9223372036854775808], op(sub, 1, 1), none).

window_rewrite(Name, CodeEdits, SpecsEdits, Opts, Report) :-
    golden_rt(Name, Code0), golden_specs(Name, Specs0),
    foldl(edit, CodeEdits, Code0, Code),
    foldl(edit, SpecsEdits, Specs0, Specs),
    rewrite_check(Code, Specs, Opts, Report).

window_expect(Name, Label, CodeEdits, SpecsEdits, Opts, Pattern) :-
    format(atom(T), 'Rattle: rewrite ~w (~w/2)', [Label, Name]),
    check(T,
        ( window_rewrite(Name, CodeEdits, SpecsEdits, Opts, R),
          (   subsumes_term(Pattern, R) -> true
          ;   format('  expected ~q,~n  got ~q~n', [Pattern, R]), fail
          ) )).

window_t7(Name, Label, CodeEdits, Conds) :-
    window_expect(Name, Label, CodeEdits, [], [], rewrite(not_shown(does_not_apply(t7, Conds)), [])).
window_specs(Name, Label, SpecsEdits, Conds) :-
    window_expect(Name, Label, [], SpecsEdits, [], rewrite(not_shown(does_not_apply(t7_specs, Conds)), [t7(_)])).

test_window_rewrite_check :-
    forall(window_case(Name, L, Bs, op(Op, A, B), _),
        check_fmt('Rattle: rewrite of ~w/2 by T7 matches its ensures', [Name],
            ( window_rewrite(Name, [], [], [], R),
              Want = from_nat(n(n), lam(k, app(winrec(Op, num(A), num(B), num(L), Bs), n(k)))),
              R == rewrite(matched, [t7(Want), t7_specs(Want)]),
              rewrite_claim(R, "rewrite matched under checker rules; not Rattle-proved") ))),
    % The equations below the first index are outside the requires.
    window_expect(sub_from_one, 'matches with another value below the first index',
        [], ["Nat zero = pos 0"-"Nat zero = pos 7"], [], rewrite(matched, _)),
    window_expect(period_six, 'matches with a bound far past the repeat',
        ["pos 0 ≤ℤ n }"-"pos 0 ≤ℤ n × n ≤ℤ pos 100000000000000000000 }"], [], [], rewrite(matched, _)),
    window_expect(mul_fib, 'matches when the bound is the first index, and the loop never runs',
        ["pos 10 }"-"pos 0 }"], [], [], rewrite(matched, _)).

test_window_samples :-
    forall(window_case(Name, L, _, _, Hi),
        check_fmt('Rattle: T7 agrees with the ~w/2 code and specs', [Name],
            ( golden_rt(Name, Rt), golden_specs(Name, Sp),
              theorem_samples(Rt, Sp, [], R),
              (   Hi == none
              ->  R == samples(stats(22, 20), [], sampled(range(0, 19), edges([-9223372036854775808, -1])))
              ;   Held is Hi - L + 1, R = samples(stats(_, Held), [], checked(every(L, Hi), edges(_)))
              ),
              sample_outcome(R, 0, _) ))),
    forall(member(Name-M-K, [mul_fib-t7_off_by_one-t7, period_six-t7_off_by_one-t7,
                             sub_from_one-t7_swapped-t7, period_six-t7_swapped-t7,
                             perrin-t7_specs_other_base-t7_specs, doubling-t7_specs_other_base-t7_specs]),
        check_fmt('Rattle: sampling catches the wrong theorem ~w on ~w/2', [M, Name],
            ( golden_rt(Name, Rt2), golden_specs(Name, Sp2),
              theorem_samples(Rt2, Sp2, [mutate(M)], R2),
              R2 = samples(_, Ms, _), memberchk(mismatch(K, _, _), Ms),
              sample_outcome(R2, 1, _) ))).

% The walk: the bound, the cap, and a value that leaves i64 only past the bound.
test_window_walk :-
    window_t7(mul_fib, 'T7 does not apply when the requires admits one more n', ["pos 10 }"-"pos 11 }"], [values_fit(window)]),
    window_t7(sub_from_one, 'T7 does not apply when the requires admits one more n', ["pos 89 }"-"pos 90 }"], [values_fit(window)]),
    window_t7(skip_odd, 'T7 does not apply at n = 5, nor at 6', ["pos 4 }"-"pos 6 }"], [values_fit(window)]),
    window_t7(perrin, 'T7 does not apply without the upper bound', [" × n ≤ℤ pos 155"-""], [values_fit(window)]),
    window_t7(perrin, 'T7 does not apply with a bound past the cap',
        ["pos 155"-"pos 100000000000000000000"], [values_fit(window)]),
    % A value outside i64 that no admitted n evaluates doesn't count.
    window_expect(doubling, 'matches from 2^62 when the requires admits only the first index',
        ["prev1: i64 = 1;"-"prev1: i64 = 4611686018427387904;", "pos 62 }"-"pos 0 }"],
        ["Nat zero = pos 1"-"Nat zero = pos 4611686018427387904"], [], rewrite(matched, _)),
    window_t7(doubling, 'T7 does not apply from 2^62 when the requires admits the next index',
        ["prev1: i64 = 1;"-"prev1: i64 = 4611686018427387904;", "pos 62 }"-"pos 1 }"], [values_fit(window)]),
    % With no bound the walk stops at the first repeat of the whole window, in
    % order. Signs multiplied two at a time repeat late: s m = s (m - 1) *
    % s (m - 7) after 127 steps, though each value comes again at once.
    check('Rattle: T7 matches a sequence of signs whose window repeats after 127 steps',
        ( window_signs(7, 1, Code2, Specs2),
          rewrite_check(Code2, Specs2, [], R2), R2 = rewrite(matched, _),
          theorem_samples(Code2, Specs2, [], S2),
          S2 = samples(stats(_, H2), [], sampled(range(0, Q2), _)), H2 =:= Q2 + 1, Q2 > 126 )),
    % A loop from 9 is past the pattern size T7 covers, whatever its values.
    check('Rattle: T7 matches a window of 8 values from 0, and does not apply to one of 9',
        ( window_signs(8, 1, Code3, Specs3), rewrite_check(Code3, Specs3, [], rewrite(matched, _)),
          window_signs(9, 1, Code4, Specs4), rewrite_check(Code4, Specs4, [], R4),
          R4 == rewrite(not_shown(does_not_apply(t7, [window_range(loop)])), []) )),
    window_t7(mul_fib, 'T7 does not apply to a loop that starts outside i64',
        ["for _ in 2..=n"-"for _ in 9223372036854775808..=n"], [window_range(loop)]),
    % No window of at most 8 values that takes more than 1000 steps is known, so
    % the cap is checked on the walk itself: s m = s (m - 2) * s (m - 11) repeats
    % after 2047 steps.
    check('Rattle: the walk gives up after 1000 steps',
        ( W11 = seq(0, [-1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], op(mul, 2, 11)),
          rattle_rewrite_check:window_walk(W11, none, past_cap),
          rattle_rewrite_check:window_walk(W11, 1000, to(1000)) )).

% window_signs(+K, +A, -Code, -Specs): s m = s (m - A) * s (m - K), from -1 and
% then ones.
window_signs(K, A, Code, Specs) :-
    K1 is K - 1, K2 is K - 2,
    findall(S, ( between(0, K1, I), J is K - I, sign_at(I, V), format(string(S), "    let mut w~d: i64 = ~d;\n", [J, V]) ), Lets),
    findall(S, ( between(1, K1, I), J is K + 1 - I, J1 is J - 1, format(string(S), "        w~d = w~d;\n", [J, J1]) ), Shifts),
    findall(S, ( between(0, K2, I), sign_at(I, V), format(string(S), "if n == ~d { ~d } else ", [I, V]) ), Ifs),
    maplist(atomics_to_string, [Lets, Shifts, Ifs], [LT, ST, IT]),
    format(string(Code), "pub fn signs(n: i64) -> i64\n    requires { pos 0 ≤ℤ n }\n    ensures { result ≡ specs.SSpec n }\n{\n~s    for _ in ~d..=n {\n        let next: i64 = w~d * w~d;\n~s        w1 = next;\n    }\n    ~s{ w1 }\n}\n",
           [LT, K, A, K, ST, IT]),
    findall(S, ( between(0, K1, I), sucs(I, "zero", P), sign_at(I, V),
                 ( V < 0 -> Z = "pos 0 -ℤ pos 1" ; Z = "pos 1" ), format(string(S), "SNat ~s = ~s\n", [P, Z]) ), Eqs),
    atomics_to_string(Eqs, ET), sucs(K, "k", PK), KA is K - A, sucs(KA, "k", PA),
    format(string(Specs), "from Prim.Native.Nat use suc, zero, ℕ\nfrom RattleIntegers.Integer use negsuc, pos, ℤ, ◌*ℤ◌, ◌-ℤ◌\n\npub SNat : ℕ → ℤ\n~sSNat ~s = SNat ~s *ℤ SNat k\n\npub SSpec : ℤ → ℤ\nSSpec (pos k) = SNat k\nSSpec (negsuc _) = pos 0\n",
           [ET, PK, PA]).

sign_at(0, -1) :- !.
sign_at(_, 1).
sucs(0, B, B) :- !.
sucs(I, B, S) :- I1 is I - 1, sucs(I1, B, S1), format(string(S), "(suc ~s)", [S1]).

test_window_mutants :-
    % The code.
    window_t7(mul_fib, 'T7 does not apply to a state that is not mut',
        ["let mut prev2: i64 = 1;"-"let prev2: i64 = 1;"], [init_literals(window)]),
    window_t7(mul_fib, 'T7 does not apply to a start value outside i64',
        ["let mut prev2: i64 = 1;"-"let mut prev2: i64 = 9223372036854775808;"], [init_literals(window)]),
    window_t7(mul_fib, 'T7 does not apply to a start value that is the parameter',
        ["let mut prev2: i64 = 1;"-"let mut prev2: i64 = n;"], [init_literals(window)]),
    window_t7(mul_fib, 'T7 does not apply to a loop that starts below the window',
        ["for _ in 2..=n"-"for _ in 1..=n"], [window_range(loop)]),
    window_t7(mul_fib, 'T7 does not apply to a loop that starts later than its requires and tail say',
        ["for _ in 2..=n"-"for _ in 3..=n"], [early_results(window), requires_bounds(window)]),
    window_t7(mul_fib, 'T7 does not apply to a loop that binds its index',
        ["for _ in 2..=n"-"for i in 2..=n"], [window_range(loop)]),
    window_t7(perrin, 'T7 does not apply when two shifts come in the other order',
        ["prev3 = prev2;\n        prev2 = prev1;"-"prev2 = prev1;\n        prev3 = prev2;"], [window_step(loop)]),
    window_t7(perrin, 'T7 does not apply when a shift is missing',
        ["        prev3 = prev2;\n"-""], [window_step(loop)]),
    window_t7(mul_fib, 'T7 does not apply to a step with a literal',
        ["prev1 * prev2"-"prev1 * 2"], [window_step(loop)]),
    window_t7(mul_fib, 'T7 does not apply to a step with two operations',
        ["prev1 * prev2"-"prev1 * prev2 + prev1"], [window_step(loop)]),
    window_t7(perrin, 'T7 does not apply when the tail gives another start value',
        ["if n == 1 { 0 }"-"if n == 1 { 1 }"], [early_results(window)]),
    window_t7(perrin, 'T7 does not apply when the tail tests another index',
        ["if n == 1 { 0 }"-"if n == 2 { 0 }"], [early_results(window)]),
    window_t7(perrin, 'T7 does not apply when the tail misses a branch',
        [" else if n == 1 { 0 }"-""], [early_results(window)]),
    window_t7(perrin, 'T7 does not apply when the tail ends with an older value',
        ["else { prev1 }"-"else { prev2 }"], [early_results(window)]),
    window_t7(perrin, 'T7 does not apply when the tail compares with <=',
        ["if n == 0 { 3 }"-"if n <= 0 { 3 }"], [early_results(window)]),
    window_t7(mul_fib, 'T7 does not apply when the step\'s let is named like a state variable',
        ["let next: i64 = prev1 * prev2;"-"let prev1: i64 = prev1 * prev2;", "prev1 = next;"-"prev1 = prev1;"],
        [names_distinct(window)]),
    window_t7(mul_fib, 'T7 does not apply to a second parameter',
        ["pub fn mul_fib(n: i64)"-"pub fn mul_fib(n: i64, m: i64)"], [window_signature(fn)]),
    window_t7(sub_from_one, 'T7 does not apply when the requires starts below the first index',
        ["pos 1 ≤ℤ n"-"pos 0 ≤ℤ n"], [requires_bounds(window)]),
    window_t7(mul_fib, 'T7 does not apply without the lower bound',
        ["pos 0 ≤ℤ n × "-""], [requires_bounds(window)]),
    window_t7(mul_fib, 'T7 does not apply without a requires',
        ["    requires { pos 0 ≤ℤ n × n ≤ℤ pos 10 }\n"-""], [requires_bounds(window)]),
    % Another step or start value is a sound loop with other specs.
    window_expect(sub_from_one, 'does not match with the step\'s operands exchanged',
        ["prev2 - prev1"-"prev1 - prev2"], [], [], rewrite(not_shown(no_match(_, _)), [t7(_), t7_specs(_)])),
    window_expect(mul_fib, 'does not match with + for *',
        ["prev1 * prev2"-"prev1 + prev2"], [], [], rewrite(not_shown(no_match(_, _)), [t7(_), t7_specs(_)])),
    window_expect(perrin, 'does not match with another decrement',
        ["prev2 + prev3"-"prev1 + prev3", "pos 155"-"pos 60"], [], [], rewrite(not_shown(no_match(_, _)), [t7(_), t7_specs(_)])),
    % The specs.
    window_expect(perrin, 'does not match when a base value differs',
        [], ["(suc zero)) = pos 2"-"(suc zero)) = pos 3"], [], rewrite(not_shown(no_match(_, _)), [t7(_), t7_specs(_)])),
    window_expect(sub_from_one, 'does not match when a negative base value loses its sign',
        [], ["pos 0 -ℤ pos 3"-"pos 3"], [], rewrite(not_shown(no_match(_, _)), [t7(_), t7_specs(_)])),
    window_specs(mul_fib, 'T7 specs side does not apply to a missing base equation',
        ["TwoCallMulLag1Lag2At0Lit1Lit2Nat (suc zero) = pos 2\n"-""], [window_recurrence_def]),
    window_specs(mul_fib, 'T7 specs side does not apply to a base equation given twice',
        ["Nat (suc zero) = pos 2\n"-"Nat (suc zero) = pos 2\nTwoCallMulLag1Lag2At0Lit1Lit2Nat (suc zero) = pos 2\n"], [window_recurrence_def]),
    window_specs(sub_from_one, 'T7 specs side does not apply to a step that reads below the first index',
        ["(suc (suc (suc k))) = TwoCallSubLag2Lag1At1Neg3Lit5Nat (suc k)"-
         "(suc (suc (suc k))) = TwoCallSubLag2Lag1At1Neg3Lit5Nat k"], [window_recurrence_def]),
    window_specs(mul_fib, 'T7 specs side does not apply when a binder hides pos',
        ["(suc (suc k)) = TwoCallMulLag1Lag2At0Lit1Lit2Nat (suc k) *ℤ TwoCallMulLag1Lag2At0Lit1Lit2Nat k"-
         "(suc (suc pos)) = TwoCallMulLag1Lag2At0Lit1Lit2Nat (suc pos) *ℤ TwoCallMulLag1Lag2At0Lit1Lit2Nat pos"], [window_recurrence_def]),
    window_specs(mul_fib, 'T7 specs side does not apply when a negative n gives pos 1',
        ["Spec (negsuc _) = pos 0"-"Spec (negsuc _) = pos 1"], [sign_split_def]),
    window_specs(mul_fib, 'T7 specs side does not apply when the Nat definition has another signature',
        ["Nat : ℕ → ℤ"-"Nat : ℤ → ℤ"], [def_signatures_match]),
    window_specs(mul_fib, 'T7 specs side does not apply when *ℤ comes from another module',
        ["ℤ, ◌*ℤ◌"-"ℤ\nfrom Other.Integer use ◌*ℤ◌"], [int_names_resolved]),
    window_expect(mul_fib, 'T7 specs side is unknown when the *ℤ import is missing',
        [], ["ℤ, ◌*ℤ◌"-"ℤ"], [], rewrite(not_shown(unknown(t7_specs, [int_names_resolved])), [t7(_)])),
    check('Rattle: T7 specs side is unknown when a negative base value has no -ℤ import',
        ( window_signs(3, 1, Code, Specs0), edit(", ◌-ℤ◌"-"", Specs0, Specs),
          rewrite_check(Code, Specs0, [], R0), R0 = rewrite(matched, _),
          rewrite_check(Code, Specs, [], R1),
          R1 = rewrite(not_shown(unknown(t7_specs, [int_names_resolved])), [t7(_)]) )),
    window_expect(mul_fib, 'T7 specs side does not apply when the ensures names the Nat definition',
        ["Lit2Spec n"-"Lit2Nat n"], [], [], rewrite(not_shown(does_not_apply(t7_specs, [sign_split_def|_])), [t7(_)])),
    % The extractor's facts.
    window_expect(mul_fib, 'T7 is unknown when the extractor misses a fact',
        [], [], [drop_facts([window_step(loop)])], rewrite(not_shown(unknown(t7, [window_step(loop)])), [])),
    window_expect(mul_fib, 'is a checker error when a fact is stated both ways',
        [], [], [extra_facts([known_false(values_fit(window))])], checker_error(conflict(values_fit(window)))),
    window_expect(mul_fib, 'is a checker error when facts are claimed for a step the code does not have',
        ["prev1 * prev2"-"prev1 * 2"], [],
        [drop_facts([known_false(window_step(loop))]),
         extra_facts([window_step(loop), walk_within_cap(window), values_fit(window)])],
        checker_error(facts_without_shape(t7))).

% The reader's `==` and tail `if`: what it runs, and what it refuses.
if_fn(Body, Text) :- format(string(Text), "pub fn f(n: i64) -> i64\n{\n~s\n}\n", [Body]).
if_run(Body, N, Outcome) :- if_fn(Body, Text), rt_function(Text, Fn), run_function(Fn, [N], [], Outcome).
if_refused(Body, Why) :-
    if_fn(Body, Text), catch(( rt_function(Text, Fn), run_function(Fn, [1], [], _), W = none ), rattle_fragment(W), true),
    ( W = not_in_fragment(Why) -> true ; format('  ~q~n', [W]), fail ).

test_tail_if :-
    check('Rattle: the search runs a tail if, and only the branch taken',
        ( Body = "    if n == 0 { 7 } else if n <= 3 { n * 2 } else { n * 9223372036854775807 }",
          if_run(Body, 0, returned(7)), if_run(Body, 3, returned(6)), if_run(Body, -5, returned(-10)),
          if_run(Body, 4, panic(overflow(mul))) )),
    check('Rattle: a tail if is refused with an i64 condition, two types, no else, a chained ==, or outside the tail',
        ( if_refused("    if n { 1 } else { 2 }", if_condition_type(i64)),
          if_refused("    if n == 0 { 1 } else { n == 1 }", if_branch_types(i64, bool)),
          if_refused("    if n == 0 { n == 1 } else { true }", return_type_mismatch(i64, bool)),
          if_refused("    if n == 0 { 1 }", _),
          if_refused("    if n == 0 == true { 1 } else { 2 }", chained_comparison),
          if_refused("    let x: i64 = if n == 0 { 1 } else { 2 };\n    x", _),
          if_refused("    if n == 0 { let x: i64 = 1; x } else { 2 }", _) )),
    % dot's review of d58dd4d: a branch that isn't taken is checked too (n is 1
    % here, so the first branch never runs).
    check('Rattle: a branch that is not taken is refused for its types, names and literals',
        ( if_refused("    if n == 0 { true + 1 } else { 2 }", non_integer_operands(add)),
          if_refused("    if n == 0 { 3 * (n - false) } else { 2 }", non_integer_operands(sub)),
          if_refused("    if n == 0 { 1 } else if true == false { 3 } else { 2 }", non_integer_operands(eq)),
          if_refused("    if n == 0 { 1 } else if n == 1 && 5 { 3 } else { 2 }", non_bool_operand(and)),
          if_refused("    if n == 0 { 1 } else if !n { 3 } else { 2 }", non_bool_operand(not)),
          if_refused("    if n == 0 { m } else { 2 }", unbound(m)),
          if_refused("    if n == 0 { 9223372036854775808 } else { 2 }", literal_outside_i64(9223372036854775808)),
          if_run("    if n == 0 { 9223372036854775807 + 1 } else { 2 }", 1, returned(2)),
          if_run("    if n == 0 { 9223372036854775807 + 1 } else { 2 }", 0, panic(overflow(add))) )).

%% ============================================================
%% G1: a step with more than one operation
%% ============================================================

% UnifyWeaver's golden files for seven steps: Acc * 10 + H, Acc + H * H,
% Acc * -2 - (H + 1) and Acc + H - (Acc + H) (left folds), and H + 10 * R1,
% H - R1 * R1 and H * H (right).
% g1_step(Name, TL, StepText): the loop theorem and the step in the code.
g1_step(horner,           t1, "acc = acc * 10 + item;").
g1_step(sum_squares,      t1, "acc += item * item;").
g1_step(neg_affine,       t1, "acc = acc * -2 - (item + 1);").
g1_step(cancel_pair,      t1, "acc = acc + item - (acc + item);").
g1_step(poly_right,       t2, "acc = item + 10 * acc;").
g1_step(sub_square_right, t2, "acc = item - acc * acc;").
g1_step(head_square,      t2, "acc = item * item;").

g1_expect(Name, Label, CodeEdits, SpecsEdits, Opts, Pattern) :-
    check_fmt('G1: rewrite ~w (~w)', [Label, Name],
        ( step_golden(Name, Code0, Specs0),
          foldl(edit, CodeEdits, Code0, Code),
          foldl(edit, SpecsEdits, Specs0, Specs),
          rewrite_check(Code, Specs, Opts, R),
          (   subsumes_term(Pattern, R) -> true
          ;   format(user_error, '  ~w ~w: expected ~q,~n  got ~q~n', [Name, Label, Pattern, R]), fail
          ) )).

test_g1_match :-
    forall(g1_step(Name, TL, Step),
        check_fmt('G1: ~w matches by ~w and T3', [Name, TL],
            ( step_golden(Name, Rt, Sp), sub_string(Rt, _, _, _, Step),
              rewrite_check(Rt, Sp, [], rewrite(matched, [S1, t3(_)])), functor(S1, TL, 1) ))),
    % The checked operations keep the code's tree, and -2 becomes pos 0 -ℤ pos 2.
    check('G1: neg_affine T1 and T3 terms',
        ( step_golden(neg_affine, Rt1, Sp1),
          rewrite_check(Rt1, Sp1, [], rewrite(matched, [t1(T1), t3(T3)])),
          T1 = in_either_panic(app(app(app(n(foldl), lam(acc, lam(item, C1))), n(seed)), param(items))),
          C1 == checked(sub, checked(mul, n(acc), num(-2)), checked(add, n(item), num(1))),
          T3 = app(app(app(n(foldl), lam(acc, lam(item, Z3))), n(seed)), param(items)),
          Z3 == bin(minus, bin(times, n(acc), bin(minus, app(n(pos), num(0)), app(n(pos), num(2)))),
                           bin(plus, n(item), app(n(pos), num(1)))) )).

test_g1_samples :-
    forall(g1_step(Name, TL, _),
        (   check_fmt('G1: ~w and T3 agree with the ~w code on sampled inputs', [TL, Name],
                ( step_golden(Name, Rt, Sp), theorem_samples(Rt, Sp, [runs(2000), seed(1)], R),
                  R = samples(stats(_, H), []), H > 0 )),
            check_fmt('G1: sampling catches T3 used without its requires (~w)', [Name],
                ( step_golden(Name, Rt, Sp), theorem_samples(Rt, Sp, [mutate(t3_ignore_requires)], R2),
                  R2 = samples(_, Ms2), memberchk(mismatch(t3, _, code(panic(_), z(_))), Ms2) )),
            (   TL == t1 -> M = t1_right_fold ; M = t2_left_fold ),
            check_fmt('G1: sampling catches the fold walked the other way (~w)', [Name],
                ( step_golden(Name, Rt, Sp), theorem_samples(Rt, Sp, [mutate(M)], R3),
                  R3 = samples(_, Ms3), memberchk(mismatch(TL, _, _), Ms3) ))
        )).

% The rule must bound every operation the step evaluates, in its order, and
% the ensures must have the step's tree.
test_g1_mutants :-
    NoFit = [fits_def_matches_step],
    forall(member(Name-TL-Line, [
                horner-t1-"\n    × Fits 64 (total *ℤ pos 10)",
                sum_squares-t1-"\n    × Fits 64 (x *ℤ x)",
                neg_affine-t1-"\n    × Fits 64 (total *ℤ (pos 0 -ℤ pos 2))",
                neg_affine-t1-"\n    × Fits 64 (x +ℤ pos 1)",
                poly_right-t2-"\n    × Fits 64 (pos 10 *ℤ foldr (λ item total. item +ℤ pos 10 *ℤ total) base rest)"]),
        ( T =.. [TL, _],
          g1_expect(Name, 'T3 does not apply when an intermediate value is not bounded',
              [], [Line-""], [], rewrite(not_shown(does_not_apply(t3, NoFit)), [T])) )),
    g1_expect(horner, 'T3 does not apply when the running value is not bounded',
        [], ["    Fits 64 total\n    × Fits 64 (total *ℤ pos 10)"-"    Fits 64 (total *ℤ pos 10)"], [],
        rewrite(not_shown(does_not_apply(t3, NoFit)), [t1(_)])),
    g1_expect(neg_affine, 'T3 does not apply when the intermediate values are in another order',
        [], ["    × Fits 64 (total *ℤ (pos 0 -ℤ pos 2))\n    × Fits 64 (x +ℤ pos 1)"-
             "    × Fits 64 (x +ℤ pos 1)\n    × Fits 64 (total *ℤ (pos 0 -ℤ pos 2))"], [],
        rewrite(not_shown(does_not_apply(t3, NoFit)), [t1(_)])),
    g1_expect(neg_affine, 'T3 does not apply when an intermediate has the literal without its sign',
        [], ["Fits 64 (total *ℤ (pos 0 -ℤ pos 2))"-"Fits 64 (total *ℤ pos 2)"], [],
        rewrite(not_shown(does_not_apply(t3, NoFit)), [t1(_)])),
    % dot's review of 89e1a29: an operation that occurs twice is bounded twice.
    % The rule with one of the two says the same, but the match is structural.
    g1_expect(cancel_pair, 'T3 does not apply when a repeated intermediate value is listed once',
        [], ["\n    × Fits 64 (total +ℤ x)"-""], [],
        rewrite(not_shown(does_not_apply(t3, NoFit)), [t1(_)])),
    % A right fold runs the whole suffix, even for a step that ignores its value.
    g1_expect(head_square, 'T3 does not apply when the rule skips the values of the rest',
        [], ["RightFitsMulItemItem base rest × Fits 64 (x *ℤ x)"-"Fits 64 (x *ℤ x)"], [],
        rewrite(not_shown(does_not_apply(t3, NoFit)), [t2(_)])),
    % (acc * -2 - item) + 1 is another tree, with other intermediate values.
    g1_expect(neg_affine, 'T3 does not apply when the code groups the step another way',
        ["acc * -2 - (item + 1)"-"acc * -2 - item + 1"], [], [],
        rewrite(not_shown(does_not_apply(t3, NoFit)), [t1(_)])),
    g1_expect(neg_affine, 'does not match an ensures that groups the step another way',
        ["-ℤ (x +ℤ pos 1)"-"-ℤ x +ℤ pos 1"], [], [],
        rewrite(not_shown(no_match(_, _)), [t1(_), t3(_)])),
    g1_expect(sum_squares, 'does not match an ensures that squares the total',
        ["total +ℤ x *ℤ x"-"total +ℤ x *ℤ total"], [], [],
        rewrite(not_shown(no_match(_, _)), [t1(_), t3(_)])),
    % acc += E is acc = acc + (E), and the two spellings are the same step.
    g1_expect(sum_squares, 'matches the step written without the compound assignment',
        ["acc += item * item"-"acc = acc + item * item"], [], [],
        rewrite(matched, [t1(_), t3(_)])),
    g1_expect(horner, 'T3 does not apply to a compound assignment that groups the step another way',
        ["acc = acc * 10 + item"-"acc *= 10 + item"], [], [],
        rewrite(not_shown(does_not_apply(t3, NoFit)), [t1(_)])),
    % A step that reads another parameter: the rule is not given its value.
    g1_expect(horner, 'T3 does not apply to a step that reads the seed',
        ["acc * 10 + item"-"acc * 10 + seed"], [], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step, step_reads_acc_and_item])), [t1(_)])),
    % A step with no operation is not one the rule covers.
    g1_expect(horner, 'T3 does not apply to a step with no operation',
        ["acc * 10 + item"-"item"], [], [],
        rewrite(not_shown(does_not_apply(t3, [fits_def_matches_step, step_reads_acc_and_item])), [t1(_)])),
    % Every foldr in the rule must fold with the step.
    g1_expect(sub_square_right, 'T3 does not apply when one foldr of the rule folds with another step',
        [], ["base rest *ℤ foldr (λ item total. item -ℤ total *ℤ total)"-
             "base rest *ℤ foldr (λ item total. item -ℤ total)"], [],
        rewrite(not_shown(does_not_apply(t3, NoFit)), [t2(_)])),
    g1_expect(poly_right, 'T3 does not apply when a foldr starts from the item',
        [], ["(pos 10 *ℤ foldr (λ item total. item +ℤ pos 10 *ℤ total) base rest)"-
             "(pos 10 *ℤ foldr (λ item total. item +ℤ pos 10 *ℤ total) x rest)"], [],
        rewrite(not_shown(does_not_apply(t3, NoFit)), [t2(_)])),
    RenameItem = "(x ∷ rest) =\n    Fits 64 total\n    × Fits 64 (x *ℤ x)"-
                 "(Fits ∷ rest) =\n    Fits 64 total\n    × Fits 64 (Fits *ℤ Fits)",
    g1_expect(sum_squares, 'a partial rename leaves x unbound in the recursive call',
        [], [RenameItem], [], not_in_fragment(unknown_name(x))),
    g1_expect(sum_squares, 'T3 does not apply when a rule binder is named Fits',
        [], [RenameItem, "total +ℤ x *ℤ x"-"total +ℤ Fits *ℤ Fits"], [],
        rewrite(not_shown(does_not_apply(t3, NoFit)), [t1(_)])),
    % Every operator the step uses must be imported, and -ℤ for a negative
    % literal, even in a step that subtracts nothing.
    g1_expect(horner, 'T3 is unknown when one of the operator imports is missing',
        [], ["◌*ℤ◌, ◌+ℤ◌"-"◌+ℤ◌"], [],
        rewrite(not_shown(unknown(t3, [operators_resolved])), [t1(_)])),
    Neg = ["pos 10"-"(pos 0 -ℤ pos 3)"],
    NegSpecs = ["*ℤ pos 10)"-"*ℤ (pos 0 -ℤ pos 3))", "*ℤ pos 10 "-"*ℤ (pos 0 -ℤ pos 3) "],
    g1_expect(horner, 'T3 is unknown when a negative literal has no -ℤ import',
        ["acc * 10"-"acc * -3"|Neg], NegSpecs, [],
        rewrite(not_shown(unknown(t3, [operators_resolved])), [t1(_)])),
    g1_expect(horner, 'matches a negative literal with the -ℤ import',
        ["acc * 10"-"acc * -3"|Neg], ["◌+ℤ◌"-"◌+ℤ◌, ◌-ℤ◌"|NegSpecs], [],
        rewrite(matched, [t1(_), t3(_)])),
    g1_expect(horner, 'T1 does not apply to a literal outside i64',
        ["acc * 10"-"acc * 9223372036854775808"], [], [],
        rewrite(not_shown(does_not_apply(t1, [step_arith_only(loop)])), [])),
    % dot's review of 89e1a29: rustc refuses a part made of literals only that
    % overflows, so T1 doesn't apply, though the matching rule (which admits
    % only the empty list) and ensures are here.
    g1_expect(horner, 'T1 does not apply to an overflowing part made of literals only',
        ["acc * 10 + item"-"(9223372036854775807 + 1) * 0",
         "λ total x. total *ℤ pos 10 +ℤ x"-"λ _ _. (pos 9223372036854775807 +ℤ pos 1) *ℤ pos 0"],
        ["(x ∷ rest)"-"(_ ∷ rest)", "Fits 64 (total *ℤ pos 10)"-"Fits 64 (pos 9223372036854775807 +ℤ pos 1)",
         "(total *ℤ pos 10 +ℤ x) rest"-"((pos 9223372036854775807 +ℤ pos 1) *ℤ pos 0) rest"], [],
        rewrite(not_shown(does_not_apply(t1, [step_arith_only(loop)])), [])),
    g1_expect(horner, 'matches the same step when the part made of literals fits',
        ["acc * 10 + item"-"(9223372036854775806 + 1) * 0",
         "λ total x. total *ℤ pos 10 +ℤ x"-"λ _ _. (pos 9223372036854775806 +ℤ pos 1) *ℤ pos 0"],
        ["(x ∷ rest)"-"(_ ∷ rest)", "Fits 64 (total *ℤ pos 10)"-"Fits 64 (pos 9223372036854775806 +ℤ pos 1)",
         "(total *ℤ pos 10 +ℤ x) rest"-"((pos 9223372036854775806 +ℤ pos 1) *ℤ pos 0) rest"], [],
        rewrite(matched, [t1(_), t3(_)])).

% `-` and digits is one literal, i64::MIN included; other negations are not read.
test_g1_negative_literals :-
    check('G1: the reader reads a negative literal, and i64::MIN',
        ( step_golden(neg_affine, Rt, _), rt_function(Rt, Fn),
          Fn = fn(_, _, _, _, [_, for(item, items, [assign(acc, set, E)]), _]),
          E == op(sub, op(mul, var(acc), int(-2)), op(add, var(item), int(1))),
          run_function(Fn, [[4], 3], [], returned(-11)),
          edit("acc * -2 - (item + 1)"-"acc - -9223372036854775808", Rt, Rt2),
          rt_function(Rt2, Fn2),
          run_function(Fn2, [[4], -1], [], returned(9223372036854775807)),
          run_function(Fn2, [[4], 0], [], panic(overflow(sub))) )),
    check('G1: `acc -2` is a subtraction',
        ( step_golden(neg_affine, Rt3, _), edit("acc * -2 - (item + 1)"-"acc -2", Rt3, Rt4),
          rt_function(Rt4, fn(_, _, _, _, [_, for(_, _, [assign(acc, set, E4)]), _])),
          E4 == op(sub, var(acc), int(2)) )),
    check('G1: the reader refuses the negation of a name',
        ( step_golden(neg_affine, Rt5, Sp5), edit("acc * -2"-"acc * -item", Rt5, Rt6),
          rewrite_check(Rt6, Sp5, [], not_in_fragment(_)) )).

%% ============================================================
%% plunit
%% ============================================================

:- begin_tests(rewrite_check).

test(test_sum_matches)      :- no_failures(test_rewrite_check).
test(test_sum_samples)      :- no_failures(test_rewrite_theorem_samples).
test(test_sum_mutants)      :- no_failures(test_rewrite_mutants).
test(steps_match)           :- no_failures(test_steps_rewrite_check).
test(steps_samples)         :- no_failures(test_steps_theorem_samples).
test(steps_mutants)         :- no_failures(test_steps_rewrite_mutants).
test(right_folds_match)     :- no_failures(test_list_fold_rewrite_check).
test(right_folds_samples)   :- no_failures(test_list_fold_theorem_samples).
test(right_folds_mutants)   :- no_failures(test_list_fold_rewrite_mutants).
test(g1_match)              :- no_failures(test_g1_match).
test(g1_samples)            :- no_failures(test_g1_samples).
test(g1_mutants)            :- no_failures(test_g1_mutants).
test(g1_negative_literals)  :- no_failures(test_g1_negative_literals).
test(factorial_not_shown)   :- no_failures(test_factorial_rewrite_claims_nothing).
test(flip_match)            :- no_failures(test_flip_rewrite_check).
test(flip_samples)          :- no_failures(test_flip_theorem_samples).
test(flip_mutants)          :- no_failures(test_flip_rewrite_mutants).
test(fib_match)             :- no_failures(test_fib_rewrite_check).
test(fib_samples)           :- no_failures(test_fib_theorem_samples).
test(fib_mutants)           :- no_failures(test_fib_rewrite_mutants).
test(fib_other_seeds)       :- no_failures(test_fib_other_seeds).
test(window_match)          :- no_failures(test_window_rewrite_check).
test(window_samples)        :- no_failures(test_window_samples).
test(window_walk)           :- no_failures(test_window_walk).
test(window_mutants)        :- no_failures(test_window_mutants).
test(tail_if)               :- no_failures(test_tail_if).

% A second signature invalidates the evidence in either order, even when
% identical. The right fold uses the same T3 obligation as the left.
test(duplicate_fold_signature) :-
    golden_rt(sub_right, Rt), golden_specs(sub_right, Sp),
    Sig = "pub RightDifferencesFit : ℤ → List ℤ → Type 0",
    forall(member(Other, [Sig, "RightDifferencesFit : ℤ → Type 0"]),
           ( atomics_to_string([Other, "\n", Sig], Both),
             edit(Sig-Both, Sp, Bad),
             rewrite_check(Rt, Bad, [], R),
             assertion(R = rewrite(not_shown(does_not_apply(t3, [def_signature_matches])), [t2(_)])) )).

wrong_source(_, 42).

test(source_comparison_is_explicit, [nondet]) :-
    golden_rt(test_sum, Rt), golden_specs(test_sum, Sp),
    contract_search(Rt, Sp, [runs(0)], Free),
    assertion(Free = source_skipped(report(stats(40, _, _, _), []))),
    contract_search(Rt, Sp, wrong_source, [runs(0)], Compared),
    assertion(Compared = report(_, [cex(source_mismatch, [[],0], result(0, source(42)))])),
    classify_input(Rt, Sp, wrong_source, [[],0], Verdict),
    assertion(Verdict == held(cex(source_mismatch, result(0, source(42))))).

% MAX runs one iteration. Halving it while shrinking exceeds the loop fuel.
test(shrinking_keeps_witness, [nondet]) :-
    Rt = "pub fn f(n: i64) -> i64 requires { pos 2 ≤ℤ n } ensures { result ≡ pos 1 }
          { for _ in n..=9223372036854775807 { } 0 }",
    contract_search(Rt, "", [runs(0)], R),
    Witness = [cex(ensures_violated,[9223372036854775807],result(0))],
    assertion(R == source_skipped(report(stats(4,1,3,0), Witness))),
    contract_search(Rt, "", wrong_source, [runs(0)], Compared),
    assertion(Compared == report(stats(5,1,4,0), Witness)).

% Concrete sum-of-squares controls independently pin evaluation order and
% the bounded classifier. The native proof lane requires separate square
% and accumulator bounds; the interpreter must not collapse them into a
% final-fit check. These exact i64 points are not guaranteed by random runs.
% This source comparator uses unbounded Prolog integers, NOT run_function.
square_math([Items, Seed], Result) :- foldl(square_math_step, Items, Seed, Result).
square_math_step(Item, Acc, Result) :- Result is Acc + Item * Item.

square_case([], -9223372036854775808, returned(-9223372036854775808), held(ok)).
square_case([0], 9223372036854775807, returned(9223372036854775807), held(ok)).
square_case([2,3], 7, returned(20), held(ok)).
square_case([-3,2,5], -12, returned(26), held(ok)).
square_case([3037000499], 0, returned(9223372030926249001), held(ok)).
square_case([-3037000499], 0, returned(9223372030926249001), held(ok)).
square_case([3037000500], -9223372036854775808, panic(overflow(mul)), refused(panics)).
square_case([-3037000500], -9223372036854775808, panic(overflow(mul)), refused(panics)).
square_case([3037000500], 0, panic(overflow(mul)), refused(panics)).
square_case([-9223372036854775808], 0, panic(overflow(mul)), refused(panics)).
square_case([9223372036854775807], 0, panic(overflow(mul)), refused(panics)).
square_case([1], 9223372036854775807, panic(overflow(add)), refused(panics)).
square_case([0,1,1], 9223372036854775806, panic(overflow(add)), refused(panics)).
square_case([3037000499,1,0], -1, returned(9223372030926249001), held(ok)).
square_case([3037000499], 5928526806, returned(9223372036854775807), held(ok)).
square_case([3037000499], 5928526807, panic(overflow(add)), refused(panics)).
square_case([3037000500], 9223372036854775807, panic(overflow(mul)), refused(panics)).
square_case([1,3037000500], -9223372036854775808, panic(overflow(mul)), refused(panics)).

test(sum_squares_i64_boundaries, [forall(square_case(Items, Seed, Expected, Want)), nondet]) :-
    golden_rt(sum_squares, Rt), golden_specs(sum_squares, Sp),
    rt_function(Rt, Fn),
    run_function(Fn, [Items,Seed], [], Actual),
    assertion(Actual == Expected),
    classify_input(Rt, Sp, square_math, [Items,Seed], Verdict),
    assertion(Verdict == Want).

test(sum_squares_weakened_square, [forall(member(Item, [3037000500,-3037000500])), nondet]) :-
    golden_rt(sum_squares, Rt), golden_specs(sum_squares, Sp0),
    edit("\n    × Fits 64 (x *ℤ x)"-"", Sp0, Sp),
    assertion(Sp \== Sp0),
    Args = [[Item],-9223372036854775808],
    square_math(Args, FitFinal), assertion(FitFinal == 145474192),
    classify_input(Rt, Sp, square_math, Args, V),
    assertion(V == held(cex(panic_under_requires,overflow(mul)))),
    % The unchanged accumulator bound still refuses an overflowing add.
    classify_input(Rt, Sp, square_math, [[1],9223372036854775807], Add),
    assertion(Add == refused(panics)),
    % Nor does dropping the square bound admit an overflowing final sum.
    classify_input(Rt, Sp, square_math, [[Item],0], Final),
    assertion(Final == refused(panics)).

test(sum_squares_weakened_final_accumulator, [nondet]) :-
    golden_rt(sum_squares, Rt), golden_specs(sum_squares, Sp0),
    edit("total [] = Fits 64 total"-"total [] = Fits 65 total", Sp0, Sp),
    assertion(Sp \== Sp0),
    classify_input(Rt, Sp, square_math, [[1],9223372036854775807], V),
    assertion(V == held(cex(panic_under_requires,overflow(add)))),
    % The square bound still excludes the final-fit-but-square-overflow case.
    classify_input(Rt, Sp, square_math, [[3037000500],-9223372036854775808], Square),
    assertion(Square == refused(panics)).

test(sum_squares_stronger_guard, [nondet]) :-
    golden_rt(sum_squares, Rt), golden_specs(sum_squares, Sp0),
    edit("Fits 64 (x *ℤ x)"-"Fits 32 (x *ℤ x)", Sp0, Sp),
    assertion(Sp \== Sp0),
    classify_input(Rt, Sp, square_math, [[46340],0], Fit),
    assertion(Fit == held(ok)),
    classify_input(Rt, Sp, square_math, [[46341],0], Stronger),
    assertion(Stronger == refused(stronger)).

test(sum_squares_extended_specs_unknown) :-
    golden_rt(sum_squares, Rt), golden_specs(sum_squares, Sp0),
    % This is the first extra declaration from the corrected native adapter.
    % It does not belong to the standalone bounded specs fragment. Even a
    % safe concrete input must remain unknown rather than become evidence.
    edit(append_line("abbrev pub op : ℤ → ℤ → ℤ\nop a x = a +ℤ x *ℤ x"), Sp0, Sp),
    classify_input(Rt, Sp, square_math, [[2,3],7], V),
    assertion(V == not_in_fragment(specs_declaration)),
    contract_search(Rt, Sp, [runs(0)], Report),
    assertion(Report == source_skipped(not_in_fragment(specs_declaration))).

% Explicit concrete inputs must belong to the declared Rattle parameter
% domain, even when multiplying by zero would hide an impossible input.
product_math([Items, Seed], Result) :- foldl(product_math_step, Items, Seed, Result).
product_math_step(Item, Acc, Result) :- Result is Acc * Item.

invalid_product_input([[9223372036854775808],0], input_type(items,slice(i64))).
invalid_product_input([[-9223372036854775809],0], input_type(items,slice(i64))).
invalid_product_input([[0,9223372036854775808],1], input_type(items,slice(i64))).
invalid_product_input([[1.0],0], input_type(items,slice(i64))).
invalid_product_input([[true],0], input_type(items,slice(i64))).
invalid_product_input([[[]],0], input_type(items,slice(i64))).
invalid_product_input([[1|tail],0], input_type(items,slice(i64))).
invalid_product_input([1,0], input_type(items,slice(i64))).
invalid_product_input([[1,_],0], input_type(items,slice(i64))).
invalid_product_input([[],9223372036854775808], input_type(seed,i64)).
invalid_product_input([[],-9223372036854775809], input_type(seed,i64)).
invalid_product_input([[0],9223372036854775808], input_type(seed,i64)).
invalid_product_input([[],1.0], input_type(seed,i64)).
invalid_product_input([[],false], input_type(seed,i64)).
invalid_product_input([[],_], input_type(seed,i64)).
invalid_product_input([], input_arity(2,0)).
invalid_product_input([[0]], input_arity(2,1)).
invalid_product_input([[0],0,0], input_arity(2,3)).
invalid_product_input(not_a_list, input_arguments).
invalid_product_input([[0],0|tail], input_arguments).
invalid_product_input(_, input_arguments).

test(product_invalid_inputs, [forall(invalid_product_input(Args,Why)), nondet]) :-
    golden_rt(mul_fold, Rt), golden_specs(mul_fold, Sp),
    Expected = not_in_fragment(Why),
    classify_input(Rt, Sp, product_math, Args, Verdict),
    assertion(Verdict == Expected),
    rt_function(Rt, Fn),
    specs_defs(Sp, Specs),
    % The exported lower-level entry points throw the same fragment refusal;
    % neither unchecked input nor a contract truth value may escape.
    catch((run_function(Fn, Args, [], Out), Run = outcome(Out)),
          rattle_fragment(Run), true),
    assertion(Run == Expected),
    forall(member(Which, [requires, ensures(0)]),
           ( catch((eval_contract(Specs, Fn, Args, Which, H), Eval = holds(H)),
                   rattle_fragment(Eval), true),
             assertion(Eval == Expected) )).

% A malformed caller value is refused even if the body ignores it and
% both contracts are absent, before calling the independent source.
source_called(_, 0) :- nb_setval(product_source_called, true).

test(unused_invalid_input_does_not_run_source,
     [setup(nb_setval(product_source_called,false)),
      cleanup(nb_delete(product_source_called)), nondet]) :-
    Rt = "pub fn f(n: i64) -> i64 { 0 }",
    classify_input(Rt, "", source_called, [9223372036854775808], Verdict),
    assertion(Verdict == not_in_fragment(input_type(n,i64))),
    nb_getval(product_source_called, Before), assertion(Before == false),
    classify_input(Rt, "", source_called, [9223372036854775807], Valid),
    assertion(Valid == held(ok)),
    nb_getval(product_source_called, After), assertion(After == true),
    rt_function(Rt, Fn),
    catch((eval_contract([], Fn, [9223372036854775808], requires, H), Eval = holds(H)),
          rattle_fragment(Eval), true),
    assertion(Eval == not_in_fragment(input_type(n,i64))).

test(product_cyclic_input, [nondet]) :-
    golden_rt(mul_fold, Rt), golden_specs(mul_fold, Sp),
    Items = [0|Items],
    classify_input(Rt, Sp, product_math, [Items,0], Verdict),
    assertion(Verdict == not_in_fragment(input_type(items,slice(i64)))).

% Legal i64 values outside i32 remain legal. Distinguish invalid inputs from
% actual intermediate overflow and the mathematically fitting final product.
product_domain_case([], -9223372036854775808, returned(-9223372036854775808), held(ok)).
product_domain_case([], 9223372036854775807, returned(9223372036854775807), held(ok)).
product_domain_case([-9223372036854775808],0,returned(0),held(ok)).
product_domain_case([9223372036854775807],0,returned(0),held(ok)).
product_domain_case([2147483648],1,returned(2147483648),held(ok)).
product_domain_case([-2147483649],1,returned(-2147483649),held(ok)).
product_domain_case([1],-9223372036854775808,returned(-9223372036854775808),held(ok)).
product_domain_case([-1],-9223372036854775808,panic(overflow(mul)),refused(panics)).
product_domain_case([-1],9223372036854775807,returned(-9223372036854775807),held(ok)).
product_domain_case([2,0],4611686018427387904,panic(overflow(mul)),refused(panics)).
product_domain_case([0,2],4611686018427387904,returned(0),held(ok)).

test(product_valid_inputs, [forall(product_domain_case(Items,Seed,Expected,Want)), nondet]) :-
    golden_rt(mul_fold, Rt), golden_specs(mul_fold, Sp),
    rt_function(Rt, Fn),
    run_function(Fn, [Items,Seed], [], Actual),
    assertion(Actual == Expected),
    classify_input(Rt, Sp, product_math, [Items,Seed], Verdict),
    assertion(Verdict == Want).

test(product_valid_intermediate_overflow_under_weaker_requires, [nondet]) :-
    golden_rt(mul_fold, Rt), golden_specs(mul_fold, Sp0),
    edit("Fits 64 total × PrefixProductsFit"-"PrefixProductsFit", Sp0, Sp),
    Args = [[2,0],4611686018427387904],
    product_math(Args, 0),
    classify_input(Rt, Sp, product_math, Args, Verdict),
    assertion(Verdict == held(cex(panic_under_requires,overflow(mul)))).

test(product_i32_guard_is_not_input_type, [nondet]) :-
    golden_rt(mul_fold, Rt), golden_specs(mul_fold, Sp0),
    edit("total [] = Fits 64 total"-"total [] = Fits 32 total", Sp0, Sp),
    classify_input(Rt, Sp, product_math, [[2147483647],1], Fits),
    classify_input(Rt, Sp, product_math, [[2147483648],1], TooLarge),
    assertion(Fits == held(ok)),
    assertion(TooLarge == refused(stronger)).

test(fits_requires_positive_width) :-
    Rt = "pub fn f(n: i64) -> i64 requires { Fits 0 n } ensures { result ≡ n } { n }",
    classify_input(Rt, "", wrong_source, [0], Verdict),
    assertion(Verdict == not_in_fragment(fits_arguments)).

% No sampled input reaches the body of a fold over []. Both search APIs
% and the single-input classifier must still check the lambda's scope.
test(empty_fold_scope, [forall(member(Body-Why, [
        "a +ℤ missing"-unknown_name(missing),
        "specs.Absent a"-unknown_spec('Absent'),
        "seed.now"-now_of_non_reference(seed),
        "items.now"-now_of_non_reference(items),
        "foldr"-not_imported(foldr)]))]) :-
    golden_rt(test_sum, Rt0), golden_specs(test_sum, Sp),
    edit("specs.PrefixSumsFit seed items.now"-"items.now ≡ []", Rt0, Rt1),
    string_concat("λ a items. ", Body, Lambda),
    edit("λ total x. total +ℤ x"-Lambda, Rt1, Rt),
    contract_search(Rt, Sp, [runs(0)], R1),
    contract_search(Rt, Sp, wrong_source, [runs(0)], R2),
    classify_input(Rt, Sp, wrong_source, [[],0], V),
    assertion(R1 == source_skipped(not_in_fragment(Why))),
    assertion(R2 == not_in_fragment(Why)),
    assertion(V == not_in_fragment(Why)).

test(requires_cannot_read_result) :-
    golden_rt(test_sum, Rt0), golden_specs(test_sum, Sp),
    edit("specs.PrefixSumsFit seed items.now"-"result ≡ seed", Rt0, Rt),
    contract_search(Rt, Sp, [runs(0)], R),
    assertion(R == source_skipped(not_in_fragment(unknown_name(result)))).

test(equation_scope_positive) :-
    golden_rt(test_sum, Rt), golden_specs(test_sum, Sp0),
    edit(append_line("Other foldr = (λ y. foldr) (Later foldr)\nLater x = x"), Sp0, Sp),
    rewrite_check(Rt, Sp, [], R),
    assertion(R = rewrite(matched, _)).

% A foreign +ℤ must not supply a precondition for a witness, even when
% the implementation is wrong under the standard interpretation.
test(foreign_operator_no_witness) :-
    golden_rt(test_sum, Rt0), golden_specs(test_sum, Sp0),
    edit("acc += item"-"acc -= item", Rt0, Rt),
    edit(", ◌+ℤ◌"-"\nfrom Other.Integer use ◌+ℤ◌", Sp0, Sp),
    contract_search(Rt, Sp, [runs(0)], Free),
    contract_search(Rt, Sp, wrong_source, [runs(0)], Compared),
    classify_input(Rt, Sp, wrong_source, [[1],0], V),
    Why = not_in_fragment(not_imported('◌+ℤ◌')),
    assertion(Free == source_skipped(Why)),
    assertion(Compared == Why),
    assertion(V == Why).

test(unused_operator, [forall(member(Expr-Name, [
        "x *ℤ x"-'◌*ℤ◌', "x -ℤ x"-'◌-ℤ◌', "x ≤ℤ x"-'◌≤ℤ◌', "x ≡ x"-'◌≡◌']))]) :-
    golden_rt(test_sum, Rt), golden_specs(test_sum, Sp0),
    string_concat("Other x = ", Expr, Line),
    edit(append_line(Line), Sp0, Sp),
    rewrite_check(Rt, Sp, [], R),
    theorem_samples(Rt, Sp, [runs(0)], T),
    contract_search(Rt, Sp, [runs(0)], S),
    Why = not_in_fragment(not_imported(Name)),
    assertion(R == Why), assertion(T == Why), assertion(S == source_skipped(Why)).

% A well-typed body is a precondition of concrete sampling. Empty loops
% and short-circuiting must not hide source type, scope or mutability errors.
body_source(R, _, R) :- nb_setval(static_body_source_called, true).

bad_body("fn f(n: i64) -> bool { false && 0 }", [0], false, non_bool_operand(and)).
bad_body("fn f(n: i64) -> bool { false && missing }", [0], false, unbound(missing)).
bad_body("fn f(n: i64) -> bool { false && 9223372036854775808 == 0 }", [0], false,
         literal_outside_i64(9223372036854775808)).
bad_body("fn f(n: i64) -> i64 { let b: bool = false && 0; 0 }", [0], 0, non_bool_operand(and)).
bad_body("fn f(n: i64) -> i64 { for _ in 1..=0 { let x: i64 = true; } 0 }", [0], 0, type_error(let(x))).
bad_body("fn f(items: &[i64]) -> i64 { for &x in items { let v: bool = x; } 0 }", [[]], 0, type_error(let(v))).
bad_body("fn f(items: &[i64]) -> i64 { for &x in items.iter().rev() { let y: i64 = nope; } 0 }", [[]], 0, unbound(nope)).
bad_body("fn f(items: &[i64]) -> i64 { for &x in items { x = 1; } 0 }", [[]], 0, assign_to_immutable(x)).
bad_body("fn f(n: i64) -> i64 { for x in 1..=0 { n += x; } 0 }", [0], 0, assign_to_immutable(n)).
bad_body("fn f(n: i64) -> i64 { let mut x: i64 = 0; for _ in 1..=0 { x = false; } x }", [0], 0, type_error(assign(x))).
bad_body("fn f(n: i64) -> i64 { let mut b: bool = false; for _ in 1..=0 { b *= 2; } 0 }", [0], 0, non_integer_operands(mul)).
bad_body("fn f(n: i64) -> i64 { for _ in 1..=0 { for _ in n { } } 0 }", [0], 0, for_over_non_slice(n)).
bad_body("fn f(n: i64) -> i64 { for _ in 1..=0 { for _ in true..=1 { } } 0 }", [0], 0, range_bound_type).
bad_body("fn f(n: i64) -> i64 { for _ in 1..=0 { let n: i64 = 9223372036854775808; } 0 }", [0], 0,
         literal_outside_i64(9223372036854775808)).
bad_body("fn f(n: i64) -> i64 { for _ in 1..=0 { 1 } 0 }", [0], 0, tail_expression_in_loop).
% A loop's local name cannot be used after the loop, even if the outer
% expression would not evaluate it. An inner immutable binding shadows mut.
bad_body("fn f(n: i64) -> bool { for _ in 1..=0 { let b: bool = true; } false && b }", [0], false, unbound(b)).
bad_body("fn f(n: i64) -> i64 { let mut x: i64 = 0; for x in 1..=0 { x = 1; } x }", [0], 0, assign_to_immutable(x)).

test(static_body_refuses_skipped_source_errors,
     [forall(bad_body(Rt,Args,Expected,Why)),
      setup(nb_setval(static_body_source_called,false)),
      cleanup(nb_delete(static_body_source_called)), nondet]) :-
    classify_input(Rt, "", body_source(Expected), Args, Verdict),
    assertion(Verdict == not_in_fragment(Why)),
    nb_getval(static_body_source_called, Called), assertion(Called == false),
    rt_function(Rt, Fn),
    catch((run_function(Fn, Args, [], Out), Run = outcome(Out)), rattle_fragment(Run), true),
    assertion(Run == not_in_fragment(Why)).

% Valid, untaken arithmetic that would overflow is not a static type error.
% Active overflow remains a dynamic counterexample, not a source refusal.
valid_body("fn f(n: i64) -> bool { false && 9223372036854775807 + 1 == 0 }", [0], returned(false)).
valid_body("fn f(n: i64) -> bool { true && 9223372036854775807 + 1 == 0 }", [0], panic(overflow(add))).
valid_body("fn f(n: i64) -> i64 { for _ in 1..=0 { let x: i64 = 9223372036854775807 + 1; } 0 }", [0], returned(0)).
valid_body("fn f(n: i64) -> i64 { for _ in 0..=0 { let x: i64 = 9223372036854775807 + 1; } 0 }", [0], panic(overflow(add))).
valid_body("fn f(items: &[i64]) -> i64 { for &x in items { let v: i64 = 9223372036854775807 + x; } 0 }", [[]], returned(0)).
valid_body("fn f(items: &[i64]) -> i64 { for &x in items { let v: i64 = 9223372036854775807 + x; } 0 }", [[1]], panic(overflow(add))).
valid_body("fn f(items: &[i64]) -> i64 { let mut x: i64 = 0; for &y in items.iter().rev() { x += y; } x }", [[2,3]], returned(5)).
valid_body("fn f(items: &[i64]) -> i64 { let mut x: i64 = 0; for &y in items { let mut x: i64 = y; x += 1; } x }", [[2,3]], returned(0)).
valid_body("fn f(n: i64) -> bool { let mut b: bool = n == 0; for _ in 1..=1 { b = !b; } b }", [0], returned(false)).
valid_body("fn f(n: i64) -> i64 { if n == 0 { 9223372036854775807 + 1 } else { 7 } }", [1], returned(7)).
valid_body("fn f(n: i64) -> i64 { if n == 0 { 9223372036854775807 + 1 } else { 7 } }", [0], panic(overflow(add))).

test(static_body_preserves_valid_execution,
     [forall(valid_body(Rt,Args,Outcome)),
      setup(nb_setval(static_body_source_called,false)),
      cleanup(nb_delete(static_body_source_called)), nondet]) :-
    rt_function(Rt, Fn),
    run_function(Fn, Args, [], Actual), assertion(Actual == Outcome),
    (   Outcome = returned(R)
    ->  Expected = held(ok), Called = true
    ;   Outcome = panic(Why), R = 0,
        Expected = held(cex(panic_under_requires,Why)), Called = false
    ),
    classify_input(Rt, "", body_source(R), Args, Verdict),
    assertion(Verdict == Expected),
    nb_getval(static_body_source_called, DidCall), assertion(DidCall == Called).

:- end_tests(rewrite_check).

%% ============================================================
%% What the command prints and exits with
%% ============================================================

% A sampled mismatch exits 1, overriding the match. Only a deliberately
% wrong theorem gives one, so this is pinned through rewrite_outcome.
:- begin_tests(rewrite_outcome).

test(search_requires_coverage) :-
    forall(member(Report-Want, [source_skipped(report(stats(5,0,5,0), []))-2,
                                source_skipped(not_in_fragment(loop_out_of_fuel))-2,
                                source_skipped(report(stats(5,6,0,0), []))-1,
                                source_skipped(report(stats(5,5,0,0), _))-1,
                                report(stats(5,5,0,0), [])-1]),
           ( search_outcome(Report, Code, _), assertion(Code == Want) )).

test(sampled_mismatch_exits_1) :-
    golden_rt(sub_right, Rt), golden_specs(sub_right, Sp),
    once(theorem_samples(Rt, Sp, [mutate(t2_left_fold)], S)),
    sample_outcome(S, Code, [Line|_]),
    assertion(Code == 1),
    assertion(sub_string(Line, 0, _, _, "sampled mismatch: ")),
    assertion(sub_string(Line, _, _, _, "not a Rattle proof failure")).

test(samples_without_requires_inconclusive) :-
    sample_outcome(samples(stats(10, 0), []), Code, [Line]),
    assertion(Code == 2),
    assertion(sub_string(Line, _, _, _, "could not run")).

test(samples_not_applicable_inconclusive) :-
    sample_outcome(rewrite(not_shown(does_not_apply(t1, [loop_shape(left_fold)])), []), C1, _),
    sample_outcome(not_in_fragment(rt_file), C2, _),
    assertion(C1 == 2), assertion(C2 == 2).

test(checker_error_in_samples_exits_1) :-
    sample_outcome(checker_error(conflict(fits_resolved)), Code, [Line]),
    assertion(Code == 1),
    assertion(sub_string(Line, 0, _, _, "checker error: ")).

test(unexpected_samples_report_exits_1) :-
    sample_outcome(something_else, Code, _),
    assertion(Code == 1).

test(unexpected_rewrite_report_exits_1) :-
    rewrite_outcome(something_else, Code, _),
    assertion(Code == 1).

test(not_checked_antt_inconclusive) :-
    syntax_outcome('f.rt', antt_not_checked(3, 4, imported_syntax), C1, _),
    syntax_outcome('f.antt', not_checked(imported_syntax), C2, _),
    assertion(C1 == 2), assertion(C2 == 2).

test(syntax_refusal_exits_1) :-
    syntax_outcome('f.rt', refused(1, 12), C, _),
    assertion(C == 1).

test(worst_code) :-
    worst_code([0, 2, 0], C1), assertion(C1 == 2),
    worst_code([2, 1, 0], C2), assertion(C2 == 1),
    worst_code([0, 0], C3), assertion(C3 == 0).

test(flip_samples_none_checked_inconclusive) :-
    sample_outcome(samples(stats(4, 0), [], sampled(range(-3, 5), edges([-3, 5]))), Code, [Line]),
    assertion(Code == 2),
    assertion(sub_string(Line, _, _, _, "could not run")).

test(flip_samples_print_range) :-
    sample_outcome(samples(stats(12, 12), [], sampled(range(-3, 5), edges([-3, 0, 5]))), Code, [Line]),
    assertion(Code == 0),
    assertion(sub_string(Line, _, _, _, "n in -3..5 (edges -3, 0, 5)")),
    sample_outcome(samples(stats(12, 12), [mismatch(t5, [1], x)], sampled(range(-3, 5), edges([]))), C2, _),
    assertion(C2 == 1).

% dot's review of a24725f: "checked every n" needs the requires to hold on
% each of them; fewer is inconclusive, and a mismatch still exits 1.
test(two_value_samples_every_n_or_inconclusive) :-
    sample_outcome(samples(stats(7, 5), [], checked(every(0, 4), edges([-1, 5]))), C1, [L1]),
    assertion(C1 == 0),
    assertion(sub_string(L1, _, _, _, "every n the requires allows, 0..4")),
    sample_outcome(samples(stats(7, 4), [], checked(every(0, 4), edges([-1, 5]))), C2, [L2]),
    assertion(C2 == 2),
    assertion(sub_string(L2, _, _, _, "could not check every n")),
    sample_outcome(samples(stats(7, 4), [mismatch(t4, [2], x)], checked(every(0, 4), edges([]))), C3, _),
    assertion(C3 == 1).

test(checker_error_exits_1) :-
    rewrite_outcome(checker_error(conflict(fits_resolved)), C, _),
    assertion(C == 1).

:- end_tests(rewrite_outcome).

% The command itself, run as a separate process from a checkout of this
% repository alone.
:- begin_tests(rewrite_command).

repo_root(Root) :-
    source_file(user:fixture(_, _, _), Here),
    file_directory_name(Here, TestDir),
    file_directory_name(TestDir, Root).

run_command(Root, Args, Code, Out) :-
    atom_concat(Root, '/scripts/rewrite_check.pl', Script),
    process_create(path(swipl), [Script|Args],
                   [stdout(pipe(O)), stderr(null), process(P)]),
    read_string(O, _, Out), close(O),
    process_wait(P, exit(Code)).

run_fixture(Opts, Name, Code, Out) :-
    repo_root(Root),
    fixture(Name, '.rt', Rt), fixture(Name, '_specs.antt', Sp),
    append(Opts, [Rt, Sp], Args),
    run_command(Root, Args, Code, Out).

run_mutant(Mode, Name, Which, Edits, Code, Out) :-
    repo_root(Root), fixture(Name, '.rt', Rt), fixture(Name, '_specs.antt', Sp),
    ( Which == rt -> golden_rt(Name, Original), Args = [Mode,F,Sp]
    ; Which == specs, golden_specs(Name, Original), Args = [Mode,Rt,F] ),
    foldl(edit, Edits, Original, Text),
    setup_call_cleanup(tmp_file_stream(text, F, S),
        ( set_stream(S, encoding(utf8)), write(S, Text), close(S),
          run_command(Root, Args, Code, Out) ),
        delete_file(F)).

test(conflicting_signature_skips_samples) :-
    run_mutant('--samples', test_sum, specs,
        ["→ Type 0"-"→ Type 0\nPrefixSumsFit : ℤ → Type 0"], Code, Out),
    assertion(Code == 2),
    assertion(Out == "not shown: does_not_apply(t3,[def_signature_matches])\nsamples: not run (no match)\n").

% These are legal syntax, but the fragment cannot resolve the declarations.
test(unsupported_specs_declaration,
     [forall(member(Name-Line, [
         test_sum-"unfoldable PrefixSumsFit : ℤ → Type 0",
         test_sum-"unfoldable pub PrefixSumsFit : ℤ → Type 0",
         test_sum-"axiom PrefixSumsFit : ℤ → Type 0",
         test_sum-"abbrev PrefixSumsFit : ℤ → Type 0",
         test_sum-"axiom Fits : ℕ → ℤ → Type 0",
         test_sum-"data Fits : Type 0 where",
         test_fib-"unfoldable Fib : ℤ → Bool"]))]) :-
    run_mutant('--counterexamples', Name, specs, [append_line(Line)], Code, Out),
    assertion(Code == 2),
    assertion(sub_string(Out, 0, _, _, "not in fragment: specs_declaration\n")).

test(plain_signature_conflicts_with_import) :-
    run_mutant('--samples', test_sum, specs,
        [append_line("Fits : ℕ → ℤ → Type 0")], Code, Out),
    assertion(Code == 2),
    assertion(sub_string(Out, 0, _, _, "not in fragment: ambiguous_import('Fits')")).

test(plain_signature) :-
    run_mutant('--samples', test_sum, specs, ["pub PrefixSumsFit :"-"PrefixSumsFit :"], Code, Out),
    assertion(Code == 0),
    assertion(sub_string(Out, 0, _, _, "matched: ")).

% Syntax is accepted in every case. The rewrite reader must check all
% equation bodies, even those that the function never calls.
test(unused_equation_scope, [forall(member(Line-Why, [
        "Other x = seed"-"unknown_name(seed)",
        "Other x = items.now"-"now_of_non_reference(items)",
        "Other x = specs.Absent x"-"unknown_spec('Absent')",
        "Other y y = y"-"duplicate_binder(y)",
        "Other x = (λ y. y) y"-"unknown_name(y)",
        "Other x = x\nNext y = x"-"unknown_name(x)"]))]) :-
    run_mutant('--counterexamples', test_sum, specs, [append_line(Line)], Code, Out),
    assertion(Code == 2),
    string_concat("not in fragment: ", Why, Prefix),
    assertion(sub_string(Out, 0, _, _, Prefix)),
    assertion(\+ sub_string(Out, _, _, _, "matched: ")).

test(inactive_equation_scope) :-
    run_mutant('--counterexamples', test_fib, specs,
        ["FibSpec (negsuc _) = pos 0"-"FibSpec (negsuc _) = k"], Code, Out),
    assertion(Code == 2),
    assertion(sub_string(Out, 0, _, _, "not in fragment: unknown_name(k)")).

test(unqualified_spec_in_requires) :-
    run_mutant('--counterexamples', test_sum, rt,
        ["specs.PrefixSumsFit"-"PrefixSumsFit"], Code, Out),
    assertion(Code == 2),
    assertion(sub_string(Out, _, _, _, "inconclusive: not_in_fragment(unknown_name('PrefixSumsFit'))")).

test(duplicate_parameter_is_not_a_witness) :-
    run_mutant('--counterexamples', test_sum, rt,
        ["seed: i64"-"seed: i64, seed: i64"], Code, Out),
    assertion(Code == 2),
    assertion(sub_string(Out, _, _, _, "inconclusive: not_in_fragment(duplicate_binder(seed))")),
    assertion(\+ sub_string(Out, _, _, _, "counterexample: ")).

test(search_missing_import, [forall(member(Fixture-Which-Edit-Name, [
        test_sum-rt-("ghost { from std.List use foldl };"-"")-"foldl",
        test_sum-specs-(", ◌+ℤ◌"-"")-"'◌+ℤ◌'",
        test_sum-specs-(", ◌∷◌"-"")-"◌∷◌",
        test_sum-specs-(", []"-"")-"'[]'",
        test_sum-specs-("from Rattle.core.specs.Numbers.Int use Fits"-"")-"'Fits'",
        count_items-specs-("ℤ, pos, "- "ℤ, ")-"pos"]))]) :-
    run_mutant('--counterexamples', Fixture, Which, [Edit], Code, Out),
    assertion(Code == 2),
    format(string(Why), "inconclusive: not_in_fragment(not_imported(~s))", [Name]),
    assertion(sub_string(Out, _, _, _, Why)),
    assertion(\+ sub_string(Out, _, _, _, "counterexample: ")).

test(operator_scope, [forall(member(Which-Edit-Reason, [
        specs-append_line("Other x = x *ℤ x")-"not_imported",
        specs-append_line("Other ◌+ℤ◌ x = x +ℤ x")-"specs_equation",
        specs-append_line("Other x = (λ ◌+ℤ◌. x +ℤ x) x")-"specs_equation",
        specs-append_line("◌+ℤ◌ x y = x")-"unsupported_operator",
        specs-append_line("+ℤ x y = x")-"unsupported_operator",
        specs-append_line("from Other use ◌+Q◌")-"unsupported_operator",
        specs-append_line("infixr 80 ◌+ℤ◌")-"specs_declaration",
        rt-("λ total x. total +ℤ x"-"λ ◌+ℤ◌ x. ◌+ℤ◌ +ℤ x")-"antt_term"]))]) :-
    run_mutant('--counterexamples', test_sum, Which, [Edit], Code, Out),
    assertion(Code == 2),
    string_concat("not in fragment: ", Reason, Prefix),
    assertion(sub_string(Out, 0, _, _, Prefix)),
    assertion(sub_string(Out, _, _, _, "counterexamples: not run")).

test(imported_operators) :-
    run_mutant('--counterexamples', test_sum, specs,
        ["◌+ℤ◌"-"◌+ℤ◌, ◌-ℤ◌, ◌*ℤ◌, ◌≤ℤ◌\nfrom std.Path use ◌≡◌",
         append_line("Other x = (x -ℤ x *ℤ x ≤ℤ x) × ((x ∷ []) ≡ (x ∷ []))")], Code, Out),
    assertion(Code == 0),
    assertion(sub_string(Out, 0, _, _, "matched: ")),
    assertion(sub_string(Out, _, _, _, "no counterexample: ")).

test(lambda_binders_need_no_import) :-
    run_mutant('--counterexamples', test_sum, rt,
        ["λ total x. total +ℤ x"-"λ foldr suc. foldr +ℤ suc"], Code, Out),
    assertion(Code == 0),
    assertion(sub_string(Out, _, _, _, "no counterexample: ")).

test(captured_literal_constructor) :-
    run_mutant('--samples', count_items, rt,
        ["λ total _. total"-"λ pos _. pos", "mut acc"-"mut pos",
         "acc +="-"pos +=", "\n    acc\n"-"\n    pos\n"], Code, Out),
    assertion(Code == 2),
    assertion(sub_string(Out, 0, _, _, "not shown: does_not_apply(t3,[step_literals_unshadowed])")).

test(non_arithmetic_step) :-
    run_mutant('--samples', test_sum, rt, ["acc += item"-"acc += true"], Code, Out),
    assertion(Code == 2),
    assertion(sub_string(Out, 0, _, _, "not shown: does_not_apply(t1,[step_arith_only(loop)])")).

test(search_clean) :-
    run_fixture(['--counterexamples'], sub_right, Code, Out),
    assertion(Code == 0),
    assertion(sub_string(Out, _, _, _, "Prolog source comparison skipped")),
    assertion(sub_string(Out, _, _, _, "no counterexample: requires held on ")).

% Both additions overflow at MAX + 1 although their difference would be 0.
test(search_intermediate_overflow) :-
    Line = "\n    × Fits 64 (total +ℤ x)",
    run_mutant('--counterexamples', cancel_pair, specs, [Line-"", Line-""], Code, Out),
    assertion(Code == 1),
    assertion(sub_string(Out, _, _, _, "fits_def_matches_step")),
    assertion(sub_string(Out, _, _, _, "cex(panic_under_requires,[[1],9223372036854775807],overflow(add))")).

test(search_wrong_ensures) :-
    run_mutant('--counterexamples', test_sum, rt, ["total +ℤ x"-"total -ℤ x"], Code, Out),
    assertion(Code == 1),
    assertion(sub_string(Out, _, _, _, "cex(ensures_violated,[[1],0],result(1))")).

test(search_witness_before_fuel_exhaustion) :-
    run_mutant('--counterexamples', period_six, rt,
        ["if n == 0 { 0 }"-"if n == 0 { 1 }"], Code, Out),
    assertion(Code == 1),
    assertion(sub_string(Out, _, _, _, "cex(ensures_violated,[0],result(1))")).

test(search_out_of_fuel) :-
    run_fixture(['--counterexamples'], period_six, Code, Out),
    assertion(Code == 2),
    assertion(sub_string(Out, _, _, _, "inconclusive: not_in_fragment(loop_out_of_fuel)")).

test(search_no_admitted_inputs) :-
    run_mutant('--counterexamples', test_fib, rt,
        ["pos 0 ≤ℤ n × n ≤ℤ pos 92"-"pos 1 ≤ℤ pos 0"], Code, Out),
    assertion(Code == 2),
    assertion(sub_string(Out, _, _, _, "inconclusive: requires held on none of ")),
    assertion(\+ sub_string(Out, _, _, _, "no counterexample: ")).

% The reordered conjunction has the same truth value. A clean search still
% cannot establish T3's structural requirement on operation order.
test(search_cannot_upgrade_reordered_checks) :-
    A = "    × Fits 64 (total *ℤ (pos 0 -ℤ pos 2))", B = "    × Fits 64 (x +ℤ pos 1)",
    atomics_to_string([A, "\n", B], AB), atomics_to_string([B, "\n", A], BA),
    run_mutant('--counterexamples', neg_affine, specs, [AB-BA], Code, Out),
    assertion(Code == 2),
    assertion(sub_string(Out, _, _, _, "fits_def_matches_step")),
    assertion(sub_string(Out, _, _, _, "no counterexample: ")).

test(search_missing_contract) :-
    run_fixture(['--counterexamples'], is_even, Code, Out),
    assertion(Code == 2),
    forall(member(Name, ["is_even", "is_odd"]),
           ( string_concat(Name, ": inconclusive: missing_contract(requires)", Msg),
             assertion(sub_string(Out, _, _, _, Msg)) )).

test(search_malformed_annotation) :-
    run_mutant('--counterexamples', test_sum, specs,
        ["PrefixSumsFit : ℤ"-"PrefixSumsFit ℤ"], Code, Out),
    assertion(Code == 1),
    assertion(sub_string(Out, 0, _, _, "syntax: ")),
    assertion(\+ sub_string(Out, _, _, _, "counterexamples: ")).

test(left_fold_matched) :-
    run_fixture([], test_sum, Code, Out),
    assertion(Code == 0),
    assertion(Out == "matched: rewrite matched under checker rules; not Rattle-proved\n").

test(subtraction_right_fold_matched) :-
    run_fixture([], sub_right, Code, Out),
    assertion(Code == 0),
    assertion(sub_string(Out, 0, _, _, "matched: ")).

test(samples_after_match) :-
    run_fixture(['--samples'], sub_fold, Code, Out),
    assertion(Code == 0),
    assertion(sub_string(Out, _, _, _, "samples: no mismatch on ")).

test(several_operations_matched) :-
    forall(member(Name, [neg_affine, sub_square_right]),
        (   run_fixture(['--samples'], Name, Code, Out),
            assertion(Code == 0),
            assertion(sub_string(Out, 0, _, _, "matched: ")),
            assertion(sub_string(Out, _, _, _, "samples: no mismatch on "))
        )).

test(two_functions_matched) :-
    run_fixture(['--samples'], is_even, Code, Out),
    assertion(Code == 0),
    split_string(Out, "\n", "", Lines),
    assertion(length(Lines, 5)),
    forall(nth1(I, ["is_even: matched: ", "is_even: samples: no mismatch on ",
                    "is_odd: matched: ", "is_odd: samples: no mismatch on "], Start),
           ( nth1(I, Lines, L), assertion(sub_string(L, 0, _, _, Start)) )),
    % The sampled range is printed (dot's review of 449d76a).
    nth1(2, Lines, L2),
    assertion(sub_string(L2, _, _, _, "n in -9223372036854775808..999")).

% The worst result decides the exit: is_odd's loop from 0 is not shown (2)
% while is_even matches (0). (A sampled mismatch, exit 1, comes only from a
% wrong theorem, a test option the command doesn't offer: worst_code/2 is
% pinned below.)
test(two_functions_worst_exit,
     [setup(tmp_file_stream(text, F, S)), cleanup(delete_file(F))]) :-
    golden_rt(is_even, Rt0),
    edit("let mut at_is_even: bool = false;\n    for _ in 1..=n"-
         "let mut at_is_even: bool = false;\n    for _ in 0..=n", Rt0, Rt),
    set_stream(S, encoding(utf8)), write(S, Rt), close(S),
    repo_root(Root), fixture(is_even, '_specs.antt', Sp),
    run_command(Root, [F, Sp], Code, Out),
    assertion(Code == 2),
    split_string(Out, "\n", "", Lines),
    assertion(length(Lines, 3)),
    Lines = [L1, L2|_],
    assertion(sub_string(L1, 0, _, _, "is_even: matched: ")),
    assertion(sub_string(L2, 0, _, _, "is_odd: not shown: ")).

test(two_value_loop_matched) :-
    run_fixture(['--samples'], test_fib, Code, Out),
    assertion(Code == 0),
    split_string(Out, "\n", "", Lines),
    assertion(length(Lines, 3)),
    Lines = [L1, L2|_],
    assertion(sub_string(L1, 0, _, _, "matched: ")),
    assertion(sub_string(L2, 0, _, _, "samples: no mismatch on every n the requires allows, 0..92")).

% The window loop with a bound and without one.
test(window_loop_matched) :-
    forall(member(Name-Want, [sub_from_one-"samples: no mismatch on every n the requires allows, 1..89",
                              period_six-"samples: no mismatch on 22 sampled inputs, n in 0..19"]),
           ( run_fixture(['--samples'], Name, Code, Out),
             assertion(Code == 0),
             split_string(Out, "\n", "", [L1, L2|_]),
             assertion(sub_string(L1, 0, _, _, "matched: ")),
             assertion(sub_string(L2, 0, _, _, Want)) )).

test(unsupported_not_shown) :-
    run_fixture([], factorial, Code, Out),
    assertion(Code == 2),
    assertion(sub_string(Out, 0, _, _, "not shown: ")).

test(outside_fragment) :-
    repo_root(Root),
    atom_concat(Root, '/tests/fixtures/accept/rattle/cat_main.rt', Rt),
    fixture(test_sum, '_specs.antt', Sp),
    run_command(Root, [Rt, Sp], Code, Out),
    assertion(Code == 2),
    assertion(sub_string(Out, 0, _, _, "not in fragment: ")).

test(syntax_refused, [setup(tmp_file_stream(text, F, S)), cleanup(delete_file(F))]) :-
    write(S, "fn f() { a b }\n"), close(S),
    repo_root(Root), fixture(test_sum, '_specs.antt', Sp),
    run_command(Root, [F, Sp], Code, Out),
    assertion(Code == 1),
    assertion(sub_string(Out, 0, _, _, "syntax: ")).

test(usage) :-
    repo_root(Root),
    run_command(Root, [], Code, _),
    assertion(Code == 1).

% Without the lexer the command stops with a setup failure, never with
% "not in fragment".
test(missing_lexer_is_setup_failure,
     [setup(tmp_copy_without_lexer(Tmp)), cleanup(delete_directory_and_contents(Tmp))]) :-
    fixture(test_sum, '.rt', Rt), fixture(test_sum, '_specs.antt', Sp),
    run_command(Tmp, [Rt, Sp], Code, Out),
    assertion(Code == 1),
    assertion(sub_string(Out, 0, _, _, "setup: ")).

% A required module that loads with an error (here a syntax error at its
% end, after which SWI still defines the rest) is a setup failure too, never
% a match.
test(broken_dependency_is_setup_failure,
     [setup(tmp_copy_with_broken_search(Tmp)), cleanup(delete_directory_and_contents(Tmp))]) :-
    fixture(test_sum, '.rt', Rt), fixture(test_sum, '_specs.antt', Sp),
    run_command(Tmp, [Rt, Sp], Code, Out),
    assertion(Code == 1),
    assertion(sub_string(Out, 0, _, _, "setup: ")).

tmp_copy_with_broken_search(Tmp) :-
    tmp_copy(['antt_syntax.pl', 'maraca_syntax.pl', 'contract_search.pl', 'rewrite_check.pl', 'rewrite_outcome.pl'], Tmp),
    atom_concat(Tmp, '/prolog/contract_search.pl', F),
    setup_call_cleanup(open(F, append, S), format(S, "~nbroken( :- .~n", []), close(S)).

tmp_copy_without_lexer(Tmp) :-
    tmp_copy(['maraca_syntax.pl', 'contract_search.pl', 'rewrite_check.pl', 'rewrite_outcome.pl'], Tmp).

tmp_copy(Modules, Tmp) :-
    repo_root(Root),
    tmp_file(rewrite_check_copy, Tmp),
    make_directory(Tmp),
    atom_concat(Tmp, '/scripts', TS), atom_concat(Tmp, '/prolog', TP),
    make_directory(TS), make_directory(TP),
    atom_concat(Root, '/scripts/rewrite_check.pl', S0), atom_concat(TS, '/rewrite_check.pl', S1),
    copy_file(S0, S1),
    forall(member(M, Modules),
           ( atomic_list_concat([Root, '/prolog/', M], F0),
             atomic_list_concat([TP, '/', M], F1),
             copy_file(F0, F1) )).

:- end_tests(rewrite_command).
