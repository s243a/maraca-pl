:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
% Copyright (c) 2025 John William Creighton (@s243a)
%
% rewrite_outcome.pl - what scripts/rewrite_check.pl prints and exits with,
% for each result. Kept apart from the script so that the tests can pin
% every exit code, including a sampled mismatch, which only a deliberately
% wrong theorem (a test option the command doesn't offer) can produce.
%
% Exit codes:
%   0  matched and any requested sampling completed without a mismatch
%   2  inconclusive: not shown, not in the checker's fragment, AnTT text that
%      maraca-pl didn't fully check, or sampling that couldn't run
%   1  a syntax refusal, a checker error, a sampled mismatch or counter-example, a usage error
%      or a setup failure (such as a missing lexer)

:- module(rewrite_outcome, [
    syntax_outcome/4,       % +File, +SyntaxResult, -Code, -Line
    rewrite_outcome/3,      % +RewriteReport, -Code, -Line
    sample_outcome/3,       % +SamplesReport, -Code, -Lines
    search_outcome/3,       % +SourceFreeReport, -Code, -Lines
    worst_code/2            % +Codes, -Code (a file with several functions)
]).

:- use_module(library(apply)).
:- use_module(library(yall)).

%% syntax_outcome(+File, +Result, -Code, -Line)
%  Result is maraca_syntax's or antt_syntax's. Line is "" for ok.
syntax_outcome(_, ok, 0, "") :- !.
syntax_outcome(File, R, 2, Line) :-
    ( R = antt_not_checked(_, _, _) ; R = not_checked(_) ), !,
    format(string(Line), "not checked: ~w: ~q", [File, R]).
syntax_outcome(File, R, 1, Line) :-
    format(string(Line), "syntax: ~w: ~q", [File, R]).

%% rewrite_outcome(+Report, -Code, -Line)
rewrite_outcome(rewrite(matched, _), 0,
                "matched: rewrite matched under checker rules; not Rattle-proved") :- !.
rewrite_outcome(rewrite(not_shown(Why), _), 2, Line) :- !,
    format(string(Line), "not shown: ~q", [Why]).
rewrite_outcome(not_in_fragment(What), 2, Line) :- !,
    format(string(Line), "not in fragment: ~q", [What]).
rewrite_outcome(checker_error(E), 1, Line) :- !,
    format(string(Line), "checker error: ~q", [E]).
rewrite_outcome(Other, 1, Line) :-
    format(string(Line), "checker error: unexpected report ~q", [Other]).

%% sample_outcome(+Report, -Code, -Lines)
%  Report is theorem_samples/4's. A mismatch overrides a match: it is a
%  disagreement between the checker's theorem and the code on that input,
%  not a Rattle proof failure. Sampling that couldn't run (no input met the
%  requires, or the theorems don't apply) is inconclusive, never a pass; a
%  checker error or a report of another shape is an error.
% The flip loop's report also says which n were sampled (R5): its range and
% the edge values sampled before the random ones.
% As for the other report, no input checked is inconclusive, never a pass.
sample_outcome(samples(stats(N, H), [], sampled(range(Lo, Hi), edges(Es))), Code, [Line]) :- !,
    (   H > 0
    ->  Code = 0,
        atomic_list_concat(Es, ', ', EsA),
        format(string(Line), "samples: no mismatch on ~d sampled inputs, n in ~d..~d (edges ~w); sampled inputs only", [N, Lo, Hi, EsA])
    ;   Code = 2,
        format(string(Line), "samples: could not run: none of ~d inputs was checked, n in ~d..~d", [N, Lo, Hi])
    ).
% The two-value loop's report (R3) says which n were checked: every n the
% requires allows, and edge values outside it (where the requires fails, so
% nothing is compared). It passes only when the requires held on every n in
% Lo..Hi, Hi - Lo + 1 of them (dot's review of a24725f); fewer is
% inconclusive. A mismatch still wins (the clause below).
sample_outcome(samples(stats(N, H), [], checked(every(Lo, Hi), edges(Es))), Code, [Line]) :- !,
    (   H =:= Hi - Lo + 1
    ->  Code = 0,
        atomic_list_concat(Es, ', ', EsA),
        format(string(Line), "samples: no mismatch on every n the requires allows, ~d..~d (~d of ~d inputs; edges ~w refused by the requires); checked inputs only", [Lo, Hi, H, N, EsA])
    ;   Code = 2,
        Want is Hi - Lo + 1,
        format(string(Line), "samples: could not check every n: the requires held on ~d of the ~d n in ~d..~d (~d inputs)", [H, Want, Lo, Hi, N])
    ).
sample_outcome(samples(Stats, Ms, checked(_, _)), Code, Lines) :- !,
    sample_outcome(samples(Stats, Ms), Code, Lines).
sample_outcome(samples(Stats, Ms, sampled(_, _)), Code, Lines) :- !,
    sample_outcome(samples(Stats, Ms), Code, Lines).
sample_outcome(samples(stats(N, H), []), Code, [Line]) :- !,
    (   H > 0
    ->  Code = 0,
        format(string(Line), "samples: no mismatch on ~d sampled inputs (requires held on ~d); sampled inputs only", [N, H])
    ;   Code = 2,
        format(string(Line), "samples: could not run: the requires held on none of ~d inputs, so T3 was not sampled", [N])
    ).
sample_outcome(samples(_, Ms), 1, Lines) :- is_list(Ms), Ms \== [], !,
    maplist([M, L]>>format(string(L), "sampled mismatch: ~q (the checker's theorem and the code disagree on this input; not a Rattle proof failure)", [M]),
            Ms, Lines).
sample_outcome(rewrite(not_shown(Why), _), 2, [Line]) :- !,
    format(string(Line), "samples: could not run: not shown ~q", [Why]).
sample_outcome(not_in_fragment(What), 2, [Line]) :- !,
    format(string(Line), "samples: could not run: not in fragment ~q", [What]).
sample_outcome(checker_error(E), 1, [Line]) :- !,
    format(string(Line), "checker error: ~q", [E]).
sample_outcome(Other, 1, [Line]) :-
    format(string(Line), "checker error: unexpected samples report ~q", [Other]).

%% search_outcome(+Report, -Code, -Lines)
%  Only a completed search with at least one admitted input can pass.
search_outcome(Report, 1, ["checker error: incomplete search report"]) :-
    \+ ground(Report), !.
search_outcome(source_skipped(report(stats(N, H, R, S), [])), Code, [Line]) :-
    maplist(integer, [N,H,R,S]), H >= 0, R >= S, S >= 0, N =:= H + R, !,
    (   H > 0
    ->  Code = 0,
        format(string(Line), "no counterexample: requires held on ~d of ~d sampled inputs", [H, N])
    ;   Code = 2,
        format(string(Line), "inconclusive: requires held on none of ~d sampled inputs", [N])
    ).
search_outcome(source_skipped(report(_, Cs)), 1, Lines) :- is_list(Cs), Cs \== [], !,
    maplist([C,L]>>format(string(L), "counterexample: ~q", [C]), Cs, Lines).
search_outcome(source_skipped(Why), 2, [Line]) :-
    ( Why = missing_contract(_) ; Why = not_in_fragment(_) ), !,
    format(string(Line), "inconclusive: ~q", [Why]).
search_outcome(Other, 1, [Line]) :-
    format(string(Line), "checker error: unexpected search report ~q", [Other]).

%% worst_code(+Codes, -Code): the exit code for a file with several
%  functions, the worst of theirs: 1, then 2, then 0.
worst_code(Codes, 1) :- memberchk(1, Codes), !.
worst_code(Codes, 2) :- memberchk(2, Codes), !.
worst_code(_, 0).
