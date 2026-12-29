:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
:- use_module('../prolog/ground_theorems').
:- initialization(main, main).

main :-
    current_prolog_flag(argv, Args),
    (   Args = [Dir, Id]
    ->  inspect_ground(Dir, Id, Result), report(Result)
    ;   format(user_error, 'usage: swipl scripts/inspect_theorem.pl FINAL_SUITE QUALIFIED_ID~n', []),
        halt(1)
    ).

report(not_shown(Reason)) :-
    format('not shown  ~w~n', [Reason]),
    halt(2).
report(candidate(Map, SH, MH, unresolved(Modules, Needs), not_shown(Reason))) :-
    Map = mapping(v1, Package, Id, Line, Consumer, Signature, Statement),
    format('candidate only  ~w~n', [Id]),
    format('specs/Lib.antt:~d  ~w~nproofs/Lib.antt:~d~n', [Line, Signature, Consumer]),
    format('inputs  ~q~ntyped candidate  ~q~n', [Package, Statement]),
    format('statement SHA-256  ~w~nmapping SHA-256  ~w~n', [SH, MH]),
    format('unresolved imports  ~q~nmissing evidence  ~q~n', [Modules, Needs]),
    format('application  not shown (~w)~n', [Reason]),
    halt(0).
