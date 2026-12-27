:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
% Copyright (c) 2025 John William Creighton (@s243a)
%
% Rewrite check for a Rattle function and its specs file:
%     swipl scripts/rewrite_check.pl [--samples|--counterexamples] FILE.rt SPECS.antt
%
% Checks the syntax of both files first (maraca_syntax, antt_syntax), then
% rewrites the function with the checker's theorems and compares the result
% with its `ensures` (prolog/rewrite_check.pl). The strongest result is
%     matched: rewrite matched under checker rules; not Rattle-proved
% A match trusts the theorems; it is not a proof checked by Rattle.
%
% --samples also runs the theorems' own statements on boundary and random
% inputs (theorem_samples/4). That covers those inputs only.
% --counterexamples instead evaluates the written contracts on sampled inputs
% even after "not shown". It skips comparison with the Prolog source.
%
% A file with several functions (S2.5's is_even and is_odd) is checked one
% function at a time, in file order; each line then starts with the
% function's name, and the exit code is the worst of theirs (1, then 2,
% then 0).
%
% Exit codes: 0 matched, 2 inconclusive, 1 refused, error or mismatch; see
% prolog/rewrite_outcome.pl.
:- set_prolog_flag(table_space, 4_000_000_000).   % for very large AnTT texts
:- use_module(library(readutil)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- initialization(main, main).

:- prolog_load_context(directory, D),
   atom_concat(D, '/../prolog', P),
   absolute_file_name(P, Abs),
   assertz(prolog_dir(Abs)).

main :-
    current_prolog_flag(argv, Argv),
    (   args(Argv, Mode, Rt, Specs)
    ->  true
    ;   format(user_error, "usage: swipl scripts/rewrite_check.pl [--samples|--counterexamples] FILE.rt SPECS.antt~n", []),
        halt(1)
    ),
    catch(run(Mode, Rt, Specs, Code), E, crashed(E, Code)),
    halt(Code).

args(['--samples', Rt, Specs], samples, Rt, Specs) :- !.
args(['--counterexamples', Rt, Specs], counterexamples, Rt, Specs) :- !.
args([Rt, Specs], none, Rt, Specs) :-
    \+ (member(A, [Rt, Specs]), memberchk(A, ['--samples', '--counterexamples'])).

run(Mode, RtFile, SpecsFile, Code) :-
    load_checker(Problems),
    (   Problems == []
    ->  read_text(RtFile, Rt), read_text(SpecsFile, Specs),
        syntax(RtFile, Rt, SpecsFile, Specs, SCode),
        (   SCode =:= 0
        ->  function_options(Rt, FnOpts),
            maplist(check_function(Mode, Rt, Specs), FnOpts, Codes),
            worst(Codes, Code)
        ;   Code = SCode
        )
    ;   Problems = [missing(Missing)]
    ->  format("setup: missing ~q (is prolog/ complete?)~n", [Missing]),
        Code = 1
    ;   Problems = [load_errors(Reported)],
        length(Reported, N),
        format("setup: loading prolog/ reported ~d problem(s); the messages are on stderr~n", [N]),
        Code = 1
    ).

% Loads the checker and says what went wrong. A module that can't be found,
% an exception while loading, or an error or warning that loading reports
% (SWI goes on loading after a syntax error or a failed directive, and can
% leave some predicates defined) is a setup failure, never a result.
:- dynamic load_problem/1.
:- multifile user:message_hook/3.
:- dynamic user:message_hook/3.

load_checker(Problems) :-
    retractall(load_problem(_)),
    prolog_dir(Dir),
    setup_call_cleanup(
        asserta((user:message_hook(T, K, _) :- memberchk(K, [error, warning]),
                                               assertz(load_problem(T)), fail), Ref),
        forall(member(M, [antt_syntax, maraca_syntax, contract_search, rewrite_check, rewrite_outcome]),
               ( atomic_list_concat([Dir, '/', M, '.pl'], F),
                 (   exists_file(F)
                 ->  catch(load_files(F, [if(not_loaded)]), E, loader_exception(E))
                 ;   assertz(load_problem(missing_file(M)))
                 ) )),
        erase(Ref)),
    findall(P, ( member(P, [antt_syntax:antt_tokens/3, antt_syntax:antt_check_text/2,
                            maraca_syntax:rt_check_text/2,
                            rattle_contract_search:rt_function/2,
                            rattle_contract_search:rt_functions/2,
                            rattle_contract_search:contract_search/4,
                            rattle_rewrite_check:rewrite_check/4,
                            rattle_rewrite_check:theorem_samples/4,
                            rewrite_outcome:rewrite_outcome/3,
                            rewrite_outcome:search_outcome/3,
                            rewrite_outcome:worst_code/2]),
                 \+ defined(P) ),
            Missing),
    findall(T, load_problem(T), Reported),
    (   Missing == [], Reported == [] -> Problems = []
    ;   Missing == [] -> Problems = [load_errors(Reported)]
    ;   Problems = [missing(Missing)]
    ).

% An exception from load_files/2 is printed here, since the line on stdout
% says the details are on stderr.
loader_exception(E) :-
    assertz(load_problem(E)),
    catch(print_message(error, E), _, format(user_error, "~q~n", [E])).

defined(M:N/A) :- functor(H, N, A), predicate_property(M:H, defined).

read_text(File, Text) :-
    (   exists_file(File)
    ->  read_file_to_string(File, Text, [encoding(utf8)])
    ;   throw(setup(no_such_file(File)))
    ).

% Syntax first: a refusal is 1, text maraca-pl didn't fully check is 2.
syntax(RtFile, Rt, SpecsFile, Specs, Code) :-
    maraca_syntax:rt_check_text(Rt, R1),
    antt_syntax:antt_check_text(Specs, R2),
    rewrite_outcome:syntax_outcome(RtFile, R1, C1, L1),
    rewrite_outcome:syntax_outcome(SpecsFile, R2, C2, L2),
    print_line(L1), print_line(L2),
    (   C1 =:= 0, C2 =:= 0 -> Code = 0
    ;   ( C1 =:= 1 ; C2 =:= 1 ) -> Code = 1
    ;   Code = 2
    ).

% One option list per function: [] for a file with one function (or one
% the reader refuses, which rewrite_check/4 then reports), else
% [function(Name)] for each, in file order.
function_options(Rt, FnOpts) :-
    catch(rattle_contract_search:rt_functions(Rt, Fns), rattle_fragment(_), Fns = []),
    (   Fns = [_, _|_]
    ->  findall([function(N)], member(fn(N, _, _, _, _), Fns), FnOpts)
    ;   FnOpts = [[]]
    ).

check_function(Mode, Rt, Specs, Opts, Code) :-
    ( Opts = [function(N)] -> format(string(Prefix), "~w: ", [N]) ; Prefix = "" ),
    rattle_rewrite_check:rewrite_check(Rt, Specs, Opts, Report),
    report(Prefix, Report, RCode),
    additional_check(Mode, Prefix, Opts, Report, Rt, Specs, RCode, Code).

worst(Codes, Code) :- rewrite_outcome:worst_code(Codes, Code).

report(Prefix, Report, Code) :-
    rewrite_outcome:rewrite_outcome(Report, Code, Line),
    print_line(Prefix, Line).

% --samples runs only after a match: without one the theorems don't apply.
additional_check(none, _, _, _, _, _, Code, Code).
additional_check(samples, Prefix, Opts, rewrite(matched, _), Rt, Specs, 0, Code) :- !,
    rattle_rewrite_check:theorem_samples(Rt, Specs, Opts, S),
    rewrite_outcome:sample_outcome(S, Code, Lines),
    maplist(print_line(Prefix), Lines).
additional_check(samples, Prefix, _, _, _, _, Code, Code) :-
    print_line(Prefix, "samples: not run (no match)").
% A counter-example overrides the rewrite. A clean search cannot upgrade it.
additional_check(counterexamples, Prefix, Opts, rewrite(_, _), Rt, Specs, RCode, Code) :- !,
    print_line(Prefix, "counterexamples: sampled inputs only (Prolog source comparison skipped)"),
    rattle_contract_search:contract_search(Rt, Specs, Opts, Search),
    rewrite_outcome:search_outcome(Search, SCode, Lines),
    maplist(print_line(Prefix), Lines),
    worst([RCode, SCode], Code).
additional_check(counterexamples, Prefix, _, _, _, _, Code, Code) :-
    print_line(Prefix, "counterexamples: not run").

print_line(_, "") :- !.
print_line(Prefix, L) :- format("~s~s~n", [Prefix, L]).

print_line("") :- !.
print_line(L) :- format("~s~n", [L]).

crashed(setup(What), 1) :- !,
    format("setup: ~q~n", [What]).
crashed(error(existence_error(procedure, P), _), 1) :- !,
    format("setup: ~q is not defined (is prolog/ complete?)~n", [P]).
crashed(E, 1) :-
    format("checker error: ~q~n", [E]).
