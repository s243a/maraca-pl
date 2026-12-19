:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
% Checks the syntax of .antt files: swipl scripts/antt_check.pl FILE.antt...
% Prints one line per file and exits 1 if any file is refused.
:- use_module('../prolog/antt_syntax').
:- use_module(library(apply)).
:- initialization(main, main).

main :-
    current_prolog_flag(argv, Files),
    (   Files == []
    ->  format(user_error, "usage: swipl scripts/antt_check.pl FILE.antt...~n", []),
        halt(2)
    ;   foldl(check_one, Files, 0, Bad),
        ( Bad =:= 0 -> halt(0) ; halt(1) )
    ).

check_one(File, B0, B) :-
    catch(antt_check_file(File, R), E, R = crashed(E)),
    (   R == ok -> format("ok      ~w~n", [File]), B = B0
    ;   R = not_checked(Why) -> format("SKIPPED ~w: ~w~n", [File, Why]), B = B0
    ;   format("REFUSED ~w: ~q~n", [File, R]), B is B0 + 1
    ).
