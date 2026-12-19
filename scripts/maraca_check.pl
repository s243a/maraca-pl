:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
% Checks the pre-expansion syntax of .rt files, and the AnTT in them: swipl scripts/maraca_check.pl FILE.rt...
% Prints one line per file: ok, PARTIAL (nothing refused, but some AnTT text
% was not checked) or REFUSED. Exits 1 if any file is refused.
:- set_prolog_flag(table_space, 4_000_000_000).   % for very large AnTT texts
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
    ;   R = antt_not_checked(_, _, _) -> format("PARTIAL ~w: ~q~n", [File, R]), B = B0
    ;   format("REFUSED ~w: ~q~n", [File, R]), B is B0 + 1
    ).
