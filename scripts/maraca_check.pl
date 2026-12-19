:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
% Checks the pre-expansion syntax of .rt files, and the AnTT in them: swipl scripts/maraca_check.pl FILE.rt...
% Prints one line per file and exits 1 if any file is refused.
:- use_module('../prolog/maraca_syntax').
:- use_module(library(apply)).
:- initialization(main, main).

main :-
    current_prolog_flag(argv, Files),
    (   Files == []
    ->  format(user_error, "usage: swipl scripts/maraca_check.pl FILE.rt...~n", []),
        halt(2)
    ;   foldl(check_one, Files, 0, Bad),
        ( Bad =:= 0 -> halt(0) ; halt(1) )
    ).

check_one(File, B0, B) :-
    catch(rt_check_file(File, R), E, R = crashed(E)),
    (   R == ok -> format("ok      ~w~n", [File]), B = B0
    ;   format("REFUSED ~w: ~q~n", [File, R]), B is B0 + 1
    ).
