:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
%
% maraca_syntax.pl - a syntax checker for plain Rattle (.rt) source, in SWI-Prolog.
% It ports Rattle's grammar spec (Copyright 2026 Anthropic PBC, Apache-2.0); see NOTICE.
%
% It checks a file's syntax before macro expansion, as Rattle's parser reads
% it. It needs no Rattle build, so it runs on machines without the RAM that
% Rattle's compiler build takes. It builds no tree and checks nothing past the
% syntax: no AnTT text, no names, no types, no proofs.
%
% It is a port of Rattle's grammar spec, at the commit that grammar_pin/1
% gives. Each rule names the spec file it follows. Paths are relative to
% rattle/compiler/syntax/specs/ in github.com/anthropics/rattle.
%
%   Notation.antt          the combinators: until, list, separator, flag, ...
%   Grammar.antt           file, body, any_operand, all_items, whole_body
%   Grammar/Items.antt     items, attributes, generics, fields, imports
%   Grammar/Types.antt     types, bounds, generic arguments, paths
%   Grammar/Patterns.antt  patterns
%   Grammar/Expressions.antt  expressions, statements, blocks, contract clauses
%   Grammar/Words.antt     names, literals, lifetimes, antt text, access
%   Operators.antt         binary operator precedence
%   Lookahead.antt         the tests (next, second, at_clause, ...)
%   Tokens.antt            how text splits into tokens, trivia, brace matching
%   Input.antt             braced_len, group_len
%   AnttText.antt          where a piece of AnTT text ends
%   ItemText.antt          where an item in a body ends
%   Hints.antt             hints such as #[allow(..)], skipped
%   Characters.antt        characters a file may not hold
%
% How the port works. Rattle's grammar never backtracks: a choice takes its
% first branch whose test holds. So every choice here is an if-then-else whose
% condition is a lookahead test that reads nothing, and a failed branch fails
% the whole parse, as the spec's None does. Tokens are not lexed up front: the
% grammar reads the next token off the remaining text when it needs one, and
% may take one byte of a token, as `>` of `>>` closing two generic lists. So the
% DCG state is the remaining list of character codes, always past white space
% and comments.
%
% Like Rattle's parser, a function's body is first skipped to its matching
% brace (braced_len) and then parsed on its own (body); an item inside a body
% is skipped (item_len) and parsed on its own too. AnTT text, as in
% `requires { .. }`, `ensures { .. }` and `ghost { .. };`, is only measured
% (antt_len): what is inside it is AnTT's grammar, not Rattle's, and is not
% checked here. A macro call's group is skipped, as Rattle skips it before
% expansion.
%
% Not ported: the branches for tokens that only a macro expansion writes
% (OpenPath, OpenType, OpenExpression, OpenPattern, OpenBlock, OpenBlockLike,
% CloseFragment). Source text never holds them, so in a .rt file those
% branches can never be taken. The fuel and depth limits (MAX_FILE_BYTES,
% Grammar.within) are not modelled either. Positions are code points, where
% the spec counts UTF-8 bytes; the two agree on every test the grammar makes.
%
% After the parse, the AnTT text in the file (contract clauses, ghost types and
% values, prove! and `ghost { .. };` imports) is checked by antt_syntax.pl,
% unless the option antt(false) is given.
%
% Usage:
%   rt_check_file(+File, -Result)    Result = ok ; refused(Line, Col)
%   rt_check_text(+Text, -Result)    ; forbidden_character(Line, Col)
%   rt_check_file(+File, -Result, +Options)     ; antt_refused(Line, Col)
%   rt_check_text(+Text, -Result, +Options)     ; antt_lex_error(Line, Col, What)
%                                               ; antt_layout_error(Line, Col, What)
%                                               ; antt_not_checked(Line, Col, Why)
%   antt_not_checked: nothing was refused, but the AnTT text that starts at
%   Line:Col was not checked (it brings imported syntax), so the file is not
%   fully checked.
%   rt_check_body(+Text, -Result)    a body such as "{ a + b }", Rattle syntax only
%   swipl scripts/maraca_check.pl FILE...   (prints, exits 1 on any refusal)

:- module(maraca_syntax, [
    rt_check_file/2,
    rt_check_file/3,
    rt_check_text/2,
    rt_check_text/3,
    rt_check_body/2,
    grammar_pin/1
]).

:- use_module(library(lists)).
:- use_module(library(readutil)).
:- use_module(library(apply)).
:- use_module(library(yall)).
:- use_module(antt_syntax).

%% grammar_pin(-Commit): the Rattle commit whose grammar spec this follows.
grammar_pin('3237c1496bb7566637d2bacf51c67d8c984d4e56').

%% ============================================================
%% Entry points
%% ============================================================

rt_check_file(File, Result) :- rt_check_file(File, Result, []).
rt_check_file(File, Result, Options) :-
    read_file_to_codes(File, Codes, [encoding(utf8)]),
    check_codes(file, Codes, Result, Options).

rt_check_text(Text, Result) :- rt_check_text(Text, Result, []).
rt_check_text(Text, Result, Options) :-
    text_to_codes(Text, Codes),
    check_codes(file, Codes, Result, Options).

rt_check_body(Text, Result) :-
    text_to_codes(Text, Codes),
    check_codes(body, Codes, Result, [antt(false)]).

text_to_codes(Text, Codes) :-
    (   is_list(Text) -> Codes = Text ; string_codes(Text, Codes) ).

% Grammar.file: refused if the text has a forbidden character, else all_items.
% Then, unless the option antt(false) is given, the AnTT text in the file.
check_codes(What, Codes, Result, Options) :-
    (   forbidden_at(Codes, 0, Off)
    ->  offset_line_col(Codes, Off, L, C),
        Result = forbidden_character(L, C)
    ;   length(Codes, Len),
        nb_setval(maraca_failure, none),
        nb_setval(maraca_slice, slice(0, Len)),
        nb_setval(maraca_antt, []),
        skip_trivia(Codes, S0),
        (   What == file -> Goal = all_items ; Goal = whole_body ),
        (   phrase(Goal, S0, _)
        ->  (   memberchk(antt(false), Options)
            ->  Result = ok
            ;   nb_getval(maraca_antt, Pieces0), reverse(Pieces0, Pieces),
                check_pieces(Pieces, Codes, Result)
            )
        ;   nb_getval(maraca_failure, F),
            (   F = at(Off) -> true ; Off = 0 ),
            offset_line_col(Codes, Off, L, C),
            Result = refused(L, C)
        )
    ).

% The first piece of AnTT text that AnTT would refuse, at its place in the file;
% else the first piece that could not be checked; else ok.
check_pieces(Pieces, Codes, Result) :- check_pieces(Pieces, Codes, none, Result).

check_pieces([], Codes, Unchecked, Result) :-
    (   Unchecked = unchecked(Off, Why)
    ->  offset_line_col(Codes, Off, L, C), Result = antt_not_checked(L, C, Why)
    ;   Result = ok
    ).
check_pieces([piece(Role, Off, Inner)|Ps], Codes, U0, Result) :-
    (   Role == header -> antt_check_text(Inner, R) ; antt_check_term(Inner, R) ),
    (   R == ok
    ->  check_pieces(Ps, Codes, U0, Result)
    ;   R = not_checked(Why)
    ->  ( U0 == none -> U = unchecked(Off, Why) ; U = U0 ),
        check_pieces(Ps, Codes, U, Result)
    ;   R =.. [Kind, PL, PC|What],
        piece_offset(Inner, PL, PC, D), Abs is Off + D,
        offset_line_col(Codes, Abs, L, C),
        atom_concat(antt_, Kind, Kind1),
        Result =.. [Kind1, L, C|What]
    ).

% The offset in a piece of the character at line PL, column PC (both from 1).
piece_offset(Inner, PL, PC, D) :-
    (   PL =:= 1 -> D is PC - 1
    ;   nth_line_start(Inner, PL, 1, 0, Start), D is Start + PC - 1
    ).
nth_line_start(_, PL, PL, I, I) :- !.
nth_line_start([C|Cs], PL, L, I, Start) :-
    I1 is I + 1,
    (   C =:= 0'\n -> L1 is L + 1, nth_line_start(Cs, PL, L1, I1, Start)
    ;   nth_line_start(Cs, PL, L, I1, Start)
    ).
nth_line_start([], _, _, I, I).

offset_line_col(Codes, Off, Line, Col) :-
    length(Before, Off),
    (   append(Before, _, Codes) -> true ; Before = Codes ),
    foldl([C, l(L0, C0), l(L1, C1)]>>( C =:= 0'\n -> L1 is L0+1, C1 = 1 ; L1 = L0, C1 is C0+1 ),
          Before, l(1, 1), l(Line, Col)).

% The first failure is the one that ends the parse, since nothing backtracks.
note_failure(S) :-
    (   nb_getval(maraca_failure, none)
    ->  nb_getval(maraca_slice, slice(Base, Len)),
        length(S, N),
        Off is Base + Len - N,
        nb_setval(maraca_failure, at(Off))
    ;   true
    ).

fail_here(S, _) :- note_failure(S), fail.

%% ============================================================
%% Characters.antt: characters a file may not hold
%% ============================================================

forbidden_at([C|Rest], I, Off) :-
    (   forbidden(C, Rest) -> Off = I
    ;   I1 is I+1, forbidden_at(Rest, I1, Off)
    ).

forbidden(C, Rest) :-
    (   C < 32 ; C =:= 127 ),
    \+ ( C =:= 0'\t ; C =:= 0'\n ; C =:= 0'\r, Rest = [0'\n|_] ),
    !.
forbidden(C, _) :- between(0x80, 0x9f, C), !.
forbidden(0x61c, _) :- !.
forbidden(C, _) :- between(0x200b, 0x200f, C), !.
forbidden(C, _) :- between(0x2028, 0x202e, C), !.
forbidden(C, _) :- between(0x2066, 0x2069, C), !.

%% ============================================================
%% Tokens.antt: tokens, trivia, brace matching
%% ============================================================

code_at(I, L, C) :- ( nth0(I, L, C0) -> C = C0 ; C = 0 ).

word_byte(C) :-
    (   C >= 0'a, C =< 0'z -> true
    ;   C >= 0'A, C =< 0'Z -> true
    ;   C >= 0'0, C =< 0'9 -> true
    ;   C =:= 0'_
    ).
digit(C) :- C >= 0'0, C =< 0'9.
decimal(C) :- ( digit(C) -> true ; C =:= 0'_ ).
ascii_ws(C) :- memberchk(C, [0' , 0'\t, 0'\n, 0'\r, 0'\f]).
quote(C) :- ( C =:= 0'" -> true ; C =:= 0'' ).

prefix_length(P, L, N) :- prefix_length_(L, P, 0, N).
prefix_length_([], _, N, N).
prefix_length_([C|T], P, N0, N) :-
    (   call(P, C) -> N1 is N0+1, prefix_length_(T, P, N1, N) ; N = N0 ).

drop(0, L, L) :- !.
drop(_, [], []) :- !.
drop(N, [_|T], R) :- N1 is N-1, drop(N1, T, R).

take(N, L, P) :- length(P, N), append(P, _, L), !.
take(_, L, L).

word_end(Text, Start, End) :-
    drop(Start, Text, T), prefix_length(word_byte, T, N), End is Start + N.
decimal_end(Text, Start, End) :-
    drop(Start, Text, T), prefix_length(decimal, T, N), End is Start + N.

keyword('_'). keyword('Self'). keyword(as). keyword(async). keyword(await).
keyword(break). keyword(const). keyword(continue). keyword(crate). keyword(do).
keyword(dyn). keyword(else). keyword(ensures). keyword(enum). keyword(extern).
keyword(false). keyword(final). keyword(fn). keyword(for). keyword(ghost).
keyword(if). keyword(impl). keyword(in). keyword(let). keyword(loop).
keyword(match). keyword(mod). keyword(move). keyword(mut). keyword(pub).
keyword(ref). keyword(requires). keyword(return). keyword(self). keyword(static).
keyword(struct). keyword(super). keyword(trait). keyword(true). keyword(type).
keyword(unsafe). keyword(use). keyword(where). keyword(while).

reserved_word(abstract). reserved_word(become). reserved_word(box).
reserved_word(gen). reserved_word(macro). reserved_word(override).
reserved_word(priv). reserved_word(try). reserved_word(typeof).
reserved_word(unsized). reserved_word(virtual). reserved_word(yield).

% Token kinds: k(Spelling) for keywords and punctuation; id, num, quoted,
% lifetime, reserved, unknown, slash_star (an unclosed /*) and end.
word_kind(Codes, K) :-
    atom_codes(A, Codes),
    (   keyword(A) -> K = k(A)
    ;   reserved_word(A) -> K = reserved
    ;   K = id
    ).

% The longest come first, and the first that fits is taken.
punctuation(['<<=', '>>=', '..=', '<<', '>>', '<=', '>=', '==', '!=', '&&', '||',
             '::', '->', '=>', '..', '+=', '-=', '*=', '/=', '%=', '&=', '|=', '^=',
             '+', '-', '*', '/', '%', '&', '|', '^', '<', '>', '=', '!', '(', ')',
             '[', ']', '{', '}', ',', ':', ';', '.', '?', '#', '@']).

:- dynamic punct_codes/2.
init_punct :-
    retractall(punct_codes(_, _)),
    punctuation(Ps),
    forall(member(P, Ps), ( atom_codes(P, Cs), assertz(punct_codes(Cs, P)) )).
:- initialization(init_punct, now).

punct_token(Text, K, L) :-
    (   punct_codes(Cs, P), append(Cs, _, Text)
    ->  K = k(P), length(Cs, L)
    ;   K = unknown, L = 1
    ).

% Numbers
starts_signed_exponent(Text, I) :-
    code_at(I, Text, E), ( E =:= 0'e ; E =:= 0'E ), !,
    I1 is I+1, code_at(I1, Text, S), ( S =:= 0'+ ; S =:= 0'- ), !.

is_last_point(Text, I) :-
    code_at(I, Text, 0'.),
    I1 is I+1, code_at(I1, Text, Later),
    Later =\= 0'., \+ word_byte(Later).

number_len(Text, Len) :-
    decimal_end(Text, 0, Whole),
    W1 is Whole + 1,
    (   code_at(Whole, Text, 0'.), code_at(W1, Text, D), digit(D)
    ->  decimal_end(Text, W1, End)
    ;   End = Whole
    ),
    (   is_last_point(Text, Whole) -> Len is Whole + 1
    ;   starts_signed_exponent(Text, End) -> E2 is End+2, word_end(Text, E2, Len)
    ;   word_end(Text, End, Len)
    ).

% Strings, characters and lifetimes. A character is one code here, so the
% spec's `1 + char_len first` is index 2.
closing_quote(Quote, Esc, I, [C|Rest], Close) :-
    (   Esc == false, C =:= Quote -> Close = I
    ;   ( Esc == false, C =:= 0'\\ -> Esc1 = true ; Esc1 = false ),
        I1 is I+1,
        closing_quote(Quote, Esc1, I1, Rest, Close)
    ).

quoted(Text, K, L) :-
    Text = [Quote|T1],
    code_at(0, T1, First),
    code_at(2, Text, Third),
    (   ( Quote =:= 0'" ; First =:= 0'\\ ; Third =:= Quote )
    ->  (   closing_quote(Quote, false, 1, T1, I) -> K = quoted, L is I+1 ; K = unknown, L = 1 )
    ;   word_byte(First) -> K = lifetime, word_end(Text, 1, L)
    ;   K = unknown, L = 1
    ), !.

lifetime_is_second(Text) :-
    code_at(1, Text, 0''), code_at(2, Text, C2), word_byte(C2),
    code_at(3, Text, C3), C3 =\= 0''.

starts_prefixed(Text) :-
    (   Text = [0'b, Q|_], quote(Q), \+ lifetime_is_second(Text) -> true
    ;   Text = [0'c, 0'"|_]
    ).

% Raw strings, such as r"\" and br#"""#
after_letters([C|_], N) :- ( ( C =:= 0'b ; C =:= 0'c ) -> N = 2 ; N = 1 ).
after_letters([], 1).
hash_count(Text, N) :- after_letters(Text, A), drop(A, Text, T), prefix_length(=(0'#), T, N).

starts_raw(Text) :-
    after_letters(Text, A), A1 is A-1, code_at(A1, Text, 0'r),
    hash_count(Text, H), I is A+H, code_at(I, Text, 0'").

closing_raw(Hashes, Seen, I, [C|Rest], Close) :-
    (   C =:= 0'" -> Now = 1
    ;   C =:= 0'#, Seen > 0 -> Now is Seen+1
    ;   Now = 0
    ),
    (   Hashes < Now -> Close = I
    ;   I1 is I+1, closing_raw(Hashes, Now, I1, Rest, Close)
    ).

raw_string(Text, K, L) :-
    after_letters(Text, A), hash_count(Text, H),
    Start is A + H + 1,
    drop(Start, Text, T),
    (   closing_raw(H, 0, Start, T, I) -> K = quoted, L is I+1
    ;   K = unknown, length(Text, L)
    ).

% Raw names, such as r#type
may_be_raw(K) :- \+ memberchk(K, [id, k('_'), k(crate), k('Self'), k(self), k(super),
                                 k(ensures), k(ghost), k(requires)]).

starts_raw_name(Text) :-
    Text = [0'r, 0'#, C|_], word_byte(C),
    word_end(Text, 2, E), N is E-2, drop(2, Text, T), take(N, T, W),
    word_kind(W, K), may_be_raw(K).

% Block comments
starts_block([0'/, 0'*|_]).

closing_slash(Prev, Depth, I, [C|Rest], Close) :-
    (   Prev =:= 0'/, C =:= 0'* -> Opens = true ; Opens = false ),
    (   Prev =:= 0'*, C =:= 0'/ -> Closes = true ; Closes = false ),
    (   Closes == true, Depth =:= 1 -> Close = I
    ;   (   Opens == true -> D1 is Depth+1 ; Closes == true -> D1 is Depth-1 ; D1 = Depth ),
        (   ( Opens == true ; Closes == true ) -> P1 = 0 ; P1 = C ),
        I1 is I+1,
        closing_slash(P1, D1, I1, Rest, Close)
    ).

block_len(Text, Len) :- drop(2, Text, T), closing_slash(0, 1, 2, T, I), Len is I+1.

wide(C) :- C >= 0x80.

%% first_token(+Text, -Kind, -Len): the first token, and its length.
first_token([], end, 0) :- !.
first_token(Text, K, L) :-
    Text = [C|_],
    (   \+ word_byte(C)
    ->  (   quote(C) -> quoted(Text, K, L)
        ;   starts_block(Text) -> K = slash_star, length(Text, L)
        ;   C < 0x80 -> punct_token(Text, K, L)
        ;   K = unknown, prefix_length(wide, Text, L)
        )
    ;   digit(C) -> K = num, number_len(Text, L)
    ;   starts_raw(Text) -> raw_string(Text, K, L)
    ;   starts_prefixed(Text) -> Text = [_|T1], quoted(T1, K, L1), L is L1+1
    ;   starts_raw_name(Text) -> K = id, word_end(Text, 2, L)
    ;   word_end(Text, 0, L), take(L, Text, W), word_kind(W, K)
    ), !.

% What lies between tokens. A line comment's line break goes with it.
skip_trivia([], []).
skip_trivia([C|Rest], R) :-
    (   ascii_ws(C) -> skip_trivia(Rest, R)
    ;   C =:= 0'/, Rest = [0'/|_] -> skip_line(Rest, R1), skip_trivia(R1, R)
    ;   starts_block([C|Rest]), block_len([C|Rest], Len) -> drop(Len, [C|Rest], R1), skip_trivia(R1, R)
    ;   R = [C|Rest]
    ).

skip_line([], []).
skip_line([C|Rest], R) :- ( C =:= 0'\n -> R = Rest ; skip_line(Rest, R) ).

% The length of the comment or the quoted token that a text starts with, or 1.
unit_len([C|Rest], N) :-
    (   C =:= 0'/
    ->  (   Rest = [0'/|_] -> line_len([C|Rest], N)
        ;   starts_block([C|Rest]) -> ( block_len([C|Rest], N0) -> N = N0 ; length([C|Rest], N) )
        ;   N = 1
        )
    ;   quote(C) -> quoted([C|Rest], _, N)
    ;   C =:= 0'r -> ( starts_raw([C|Rest]) -> raw_string([C|Rest], _, N) ; N = 1 )
    ;   N = 1
    ).

line_len(Text, N) :- prefix_length(\=(0'\n), Text, N).

% Index past the bracket that closes `Depth` open ones. Only braces count for
% close_braces; ( [ { count for close_brackets.
close_brackets(_, _, _, [], _, _) :- !, fail.
close_brackets(Mode, Ignored, Depth, I, [C|Rest], End) :-
    I1 is I+1,
    (   Ignored > 0 -> Ig1 is Ignored-1, close_brackets(Mode, Ig1, Depth, I1, Rest, End)
    ;   opener(Mode, C) -> D1 is Depth+1, close_brackets(Mode, 0, D1, I1, Rest, End)
    ;   closer(Mode, C) -> ( Depth =:= 1 -> End = I1 ; D1 is Depth-1, close_brackets(Mode, 0, D1, I1, Rest, End) )
    ;   unit_len([C|Rest], U), U1 is U-1, close_brackets(Mode, U1, Depth, I1, Rest, End)
    ).
close_brackets(Mode, Ig, D, I, T, E, _) :- close_brackets(Mode, Ig, D, I, T, E).

opener(braces, 0'{).
opener(any, C) :- memberchk(C, `([{`).
closer(braces, 0'}).
closer(any, C) :- memberchk(C, `)]}`).

% Input.antt: braced_len, the length of the { .. } that an input starts with;
% group_len, the same for ( .. ), [ .. ] or { .. }.
braced_len([_|T], N) :- close_brackets(braces, 0, 1, 1, T, N).
group_len([C|T], N) :- memberchk(C, `([{`), close_brackets(any, 0, 1, 1, T, N).

%% ============================================================
%% AnttText.antt: where a piece of antt text ends
%% ============================================================

% Modes: gap, word, bc(Depth), lc, str, esc. The spec's extra byte counts for
% the two-byte « » and three-byte ⦃ ⦄ are 0 here, as each is one code.
is_code(gap). is_code(word).

delimiter(C) :- memberchk(C, ` \n(){}.;,@`).

step_in_word(F, S, T, Mode, Extra) :-
    (   F =:= 0'{, S =:= 0'- -> Mode = bc(0), Extra = 1
    ;   F =:= 0'" -> Mode = str, Extra = 0
    ;   F =:= 0xab -> Mode = esc, Extra = 0                     % «
    ;   ( F =:= 0x2983 ; F =:= 0x2984 ) -> Mode = gap, Extra = 0 % ⦃ ⦄
    ;   F =:= 0'., S =:= 0'b, T =:= 0'' -> Mode = word, Extra = 0
    ;   delimiter(F) -> Mode = gap, Extra = 0
    ;   Mode = word, Extra = 0
    ).

plain_byte(C) :- C >= 0' , C =< 0'~, C =\= 0'', C =\= 0'\\.
is_escape(F, S) :- F =:= 0'\\, memberchk(S, `\\"'nrt0`).
ends_word(F) :- ( memberchk(F, ` \n(){}.;,@"`) ; memberchk(F, [0xab, 0xbb, 0x2983, 0x2984]) ), !.

closes_literal(Text, At) :-
    code_at(At, Text, 0''), A1 is At+1, code_at(A1, Text, F), ends_word(F).

literal_len(Text, N) :-
    (   Text = [0'b, 0''|_]
    ->  code_at(2, Text, Third), code_at(3, Text, Fourth),
        (   plain_byte(Third), closes_literal(Text, 3) -> N = 2
        ;   is_escape(Third, Fourth), closes_literal(Text, 4) -> N = 3
        ;   N = 0
        )
    ;   N = 0
    ).

antt_step(gap, F, S, T, Lit, Mode, Extra) :-
    (   F =:= 0'-, S =:= 0'- -> Mode = lc, Extra = 0
    ;   Lit =\= 0 -> Mode = word, Extra = Lit
    ;   step_in_word(F, S, T, Mode, Extra)
    ).
antt_step(word, F, S, T, _, Mode, Extra) :- step_in_word(F, S, T, Mode, Extra).
antt_step(bc(Outer), F, S, _, _, Mode, Extra) :-
    (   F =:= 0'{, S =:= 0'- -> O1 is Outer+1, Mode = bc(O1), Extra = 1
    ;   F =:= 0'-, S =:= 0'} -> ( Outer =:= 0 -> Mode = gap ; O1 is Outer-1, Mode = bc(O1) ), Extra = 1
    ;   Mode = bc(Outer), Extra = 0
    ).
antt_step(lc, F, _, _, _, Mode, 0) :- ( F =:= 0'\n -> Mode = gap ; Mode = lc ).
antt_step(str, F, S, _, _, Mode, Extra) :-
    (   ( F =:= 0'\n ; F =:= 0'" ) -> Mode = gap, Extra = 0
    ;   Mode = str, ( F =:= 0'\\, S =\= 0'\n -> Extra = 1 ; Extra = 0 )
    ).
antt_step(esc, F, _, _, _, Mode, 0) :-
    (   F =:= 0'\n -> Mode = gap ; F =:= 0xbb -> Mode = gap ; Mode = esc ).

close_antt(Mode, Ignored, Depth, I, [C|Rest], End) :-
    I1 is I+1,
    (   Ignored > 0
    ->  Ig1 is Ignored-1, close_antt(Mode, Ig1, Depth, I1, Rest, End)
    ;   code_at(0, Rest, S), code_at(1, Rest, T),
        (   is_code(Mode), C =:= 0'{, S =\= 0'- -> Opens = true ; Opens = false ),
        (   is_code(Mode), C =:= 0'} -> Closes = true ; Closes = false ),
        (   Closes == true, Depth =:= 1
        ->  End = I1
        ;   literal_len([C|Rest], Lit),
            antt_step(Mode, C, S, T, Lit, Mode1, Extra),
            (   Opens == true -> D1 is Depth+1 ; Closes == true -> D1 is Depth-1 ; D1 = Depth ),
            close_antt(Mode1, Extra, D1, I1, Rest, End)
        )
    ).

% Text of several lines must start on the line after its brace.
antt_len(Text, Len) :-
    Text = [_|T],
    close_antt(gap, 0, 1, 1, T, Len),
    code_at(1, Text, C1),
    (   ( C1 =:= 0'\n ; C1 =:= 0'\r ) -> true
    ;   line_len(Text, LL), Len =< LL
    ), !.

%% ============================================================
%% Lookahead.antt: tests, which read nothing
%% ============================================================

tok(S, K) :- first_token(S, K, _).

after_token(S, R) :- first_token(S, _, L), past(L, S, R).
past(N, S, R) :- drop(N, S, S1), skip_trivia(S1, R).

after_optional(K, S, R) :- ( tok(S, K) -> after_token(S, R) ; R = S ).

at_word_(W, S) :- first_token(S, _, L), take(L, S, P), string_codes(W, P).

precedence(k(Op), P) :- op_level(Op, P), !.
precedence(_, 0).

% Operators.antt, from the loosest (1) to the tightest (12).
op_level(Op, 1) :- memberchk(Op, ['=', '+=', '-=', '*=', '/=', '%=', '&=', '|=', '^=', '<<=', '>>=']).
op_level(Op, 2) :- memberchk(Op, ['..', '..=']).
op_level('||', 3).
op_level('&&', 4).
op_level(Op, 5) :- memberchk(Op, ['==', '!=', '<', '<=', '>', '>=']).
op_level('|', 6).
op_level('^', 7).
op_level('&', 8).
op_level(Op, 9) :- memberchk(Op, ['<<', '>>']).
op_level(Op, 10) :- memberchk(Op, ['+', '-']).
op_level(Op, 11) :- memberchk(Op, ['*', '/', '%']).
op_level(as, 12).

% t(+Test, +Input)
t(next(Sp), S) :- !, tok(S, k(Sp)).
t(at(K), S) :- !, tok(S, K0), K0 == K.
t(second(Sp), S) :- !, after_token(S, S1), tok(S1, k(Sp)).
t(second_is(K), S) :- !, after_token(S, S1), tok(S1, K0), K0 == K.
t(third_is(K), S) :- !, after_token(S, S1), after_token(S1, S2), tok(S2, K0), K0 == K.
t(at_word(W), S) :- !, at_word_(W, S).
t(at_byte(B), S) :- !, S = [B|_].
t(holds(V), _) :- !, V == true.
t(non(T), S) :- !, \+ t(T, S).
t(any(Ts), S) :- !, member(T, Ts), t(T, S), !.
t(all(Ts), S) :- !, forall(member(T, Ts), t(T, S)).
t(at_list_end(K), S) :- !, ( t(at(K), S) -> true ; t(at(end), S) ).
t(at_last_byte, S) :- !, S = [_].
t(at_operator(Lowest), S) :- !, tok(S, K), precedence(K, P), Lowest =< P.
t(at_second_comparison(Tight), S) :- !, Tight =:= 5, tok(S, K), precedence(K, 5).
t(at_block, S) :- !, t(next('{'), S).
t(at_clause, S) :- !, t(any([next(requires), next(ensures), next(ghost),
        all([next(for), second_is(quoted)]),
        all([any([at_word("always"), at_word("canceled"), at_word("panics_only_if"),
                  at_word("spec"), at_word("total_if")]),
             any([second('{'), second_is(id)])])]), S).
t(closure_is_second, S) :- !,
    after_token(S, S1), after_optional(k(move), S1, S2),
    ( tok(S2, k('|')) -> true ; tok(S2, k('||')) ).
t(starts_braced_call, S) :- !,
    after_optional(k('::'), S, S1), after_token(S1, S2), continues_braced_call(S2).
% Words.antt
t(at_name, S) :- !, t(any([at(id), next(self), next('Self'), next(crate), next(super)]), S).
t(at_plain_path, S) :- !, t(any([at_name, next('::')]), S).
t(at_path, S) :- !, t(any([at_plain_path, at_byte(0'<)]), S).
t(at_literal, S) :- !, t(any([at(num), at(quoted), next(true), next(false)]), S).
t(at_pin, S) :- !, t(all([at_word("pin"), any([second(mut), second(const), second_is(id), second(self)])]), S).
% Items.antt
t(at_level, S) :- !, t(all([at_word("level"), second_is(id)]), S).
t(at_where_end, S) :- !, t(any([at_list_end(k('{')), next(';'), next('='), at_clause]), S).
t(at_restriction, S) :- !, t(all([next('('), any([second(in),
        all([any([second(crate), second(self), second(super)]), third_is(k(')'))])])]), S).
t(at_modifier_word, S) :- !, t(any([all([at_word("safe"), any([second(fn), second(static)])]), at_asm]), S).
% Types.antt
t(at_angle_end, S) :- !, t(any([at_byte(0'>), at(end)]), S).
t(at_logic, S) :- !, t(all([at_word("logic"), second_is(id)]), S).
t(at_bound, S) :- !, t(any([at(lifetime), next('('), next('?'), next(for),
        all([next(use), second('<')]),
        all([at_plain_path, non(at_clause), non(at_logic)])]), S).
% Patterns.antt
t(at_range, S) :- !, t(any([next('..'), next('..=')]), S).
t(at_fields_end, S) :- !, t(any([at_list_end(k('}')), next('..')]), S).
t(at_constant, S) :- !, t(any([at_path, at_literal, next('-')]), S).
t(at_rest, S) :- !, t(all([next('..'), any([second(','), second(')'), second(']'), second_is(end)])]), S).
% Expressions.antt
t(at_const_block, S) :- !, t(all([next(const), second('{')]), S).
t(at_block_like, S) :- !, t(any([at_block, next(if), next(match), next(while), next(loop),
        next(for), next(unsafe), next(do), at_const_block, at(lifetime)]), S).
t(at_suffix, S) :- !, t(any([next('('), next('['), next('?'), next('.')]), S).
t(at_macro_rules, S) :- !, t(all([at_word("macro_rules"), second('!')]), S).
t(at_prove, S) :- !, t(all([at_word("prove"), second('!')]), S).
t(at_asm, S) :- !, t(all([at_word("asm"), second(fn)]), S).
t(at_item, S) :- !, t(any([next('#'), next(pub),
        all([next(async), any([second(fn), second(unsafe)])]),
        all([next(const), non(at_const_block)]),
        next(final),
        all([next(unsafe), non(second('{'))]),
        next(fn), next(struct), next(enum), next(trait), next(impl), next(type),
        next(static), next(mod), next(ghost), next(use), next(extern),
        at_macro_rules, at_asm]), S).
% Hints.antt
t(at_tool, S) :- !, t(all([any([at_word("clippy"), at_word("diagnostic"), at_word("rattlefmt")]),
        second('::')]), S).
t(at_lint, S) :- !, t(any([at_word("allow"), at_word("deny"), at_word("expect"),
        at_word("forbid"), at_word("warn")]), S).
t(at_hint_name(IC), S) :- !, t(any([at_tool, all([non(second('::')),
        any([at_lint, at_word("doc"), all([holds(IC), any([at_word("cold"), at_word("inline")])])])])]), S).
t(at_prefix, S) :- !, t(all([second_is(quoted), non(any([next('='), next('('), next(',')]))]), S).
t(at_real_name, S) :- !, t(any([at_word("derive"), at_word("global_allocator"), at_word("test")]), S).
t(at_mark, S) :- !, t(any([at_word("never_panics"), at_word("partial"), at_word("total"),
        at_word("unconfined")]), S).
t(at_delimiter, S) :- !, t(any([at(end), at(unknown), at(slash_star), next('['), next('{'),
        next('}'), next('#')]), S).
t(at_stray, S) :- !, t(any([at_delimiter, at_prefix, at_real_name, at_mark]), S).
t(at_call, S) :- !, t(all([at(id), any([second('!'), second('::')]), non(at_word("macro_rules"))]), S).
t(at_hinted_call, S) :- !, after_hints(false, S, S1), t(at_call, S1).
% ItemText.antt
t(ends_in_semicolon, S) :- !, t(any([next(use), next(type), next(static),
        all([next(const), any([second_is(id), second('_')])])]), S).
t(at_function, S) :- !, t(all([next(fn), second_is(id)]), S).
t(precedes_type, S) :- !, t(any([next('->'), next('::'), next('&'), next('&&'), next(mut), next(const)]), S).

% After the first name of `a::b! {`.
continues_braced_call(S) :-
    (   t(next('::'), S)
    ->  after_token(S, S1), after_token(S1, S2), continues_braced_call(S2)
    ;   t(next('!'), S), after_token(S, S1), t(next('{'), S1)
    ).

%% ============================================================
%% Hints.antt: hints such as #[allow(unused)] are skipped
%% ============================================================

after_bracket(S, R) :-
    (   t(at_stray, S) -> fail
    ;   t(next(']'), S) -> after_token(S, R)
    ;   after_token(S, S1), after_bracket(S1, R)
    ).

after_hint(IC, S, Rest) :-
    t(next('#'), S),
    after_token(S, B0), after_optional(k('!'), B0, B),
    t(next('['), B),
    after_token(B, Name),
    t(at_hint_name(IC), Name),
    after_bracket(Name, Rest).

after_hints(IC, S, R) :- ( after_hint(IC, S, S1) -> after_hints(IC, S1, R) ; R = S ).

%% ============================================================
%% ItemText.antt: where an item in a body ends
%% ============================================================

after_tree(S, R) :- ( group_len(S, N) -> true ; first_token(S, _, N) ), past(N, S, R).

next_part(modifiers, S, P) :-
    (   t(ends_in_semicolon, S) -> P = to_semicolon
    ;   t(at_function, S) -> P = signature
    ;   t(any([at(id), next(impl), next(extern)]), S) -> P = header
    ;   P = modifiers
    ).
next_part(header, S, P) :- ( t(at_function, S) -> P = signature ; P = header ).
next_part(signature, S, P) :-
    (   t(at_clause, S) -> P = clause
    ;   t(precedes_type, S) -> P = before_type
    ;   P = signature
    ).
next_part(before_type, S, P) :-
    ( t(any([precedes_type, at(lifetime)]), S) -> P = before_type ; P = signature ).
next_part(clause, S, P) :- ( t(next('{'), S) -> P = signature ; P = clause ).
next_part(to_semicolon, _, to_semicolon).

at_header_end(S) :-
    (   t(next(';'), S) -> true
    ;   t(at_block, S), after_tree(S, S1), \+ t(any([at_byte(0'>), next(',')]), S1)
    ).

at_last_tree(P, S) :-
    (   ( P == header ; P == signature ) -> at_header_end(S) ; t(next(';'), S) ).

after_item(Part, S, R) :-
    (   t(at_list_end(k('}')), S) -> fail
    ;   at_last_tree(Part, S) -> after_tree(S, R)
    ;   next_part(Part, S, P1), after_tree(S, S1), after_item(P1, S1, R)
    ).

item_len(S, N) :- after_item(modifiers, S, R), length(S, A), length(R, B), N is A - B.

%% ============================================================
%% Notation.antt: the combinators
%% ============================================================

test(T, S, S) :- t(T, S).

any_token(S0, S) :- first_token(S0, _, L), past(L, S0, S).
byte1(S0, S) :- past(1, S0, S).

token(T, S0, S) :- ( t(T, S0) -> any_token(S0, S) ; note_failure(S0), fail ).
expect(Sp, S0, S) :- token(next(Sp), S0, S).
only_if(T, S0, S0) :- ( t(T, S0) -> true ; note_failure(S0), fail ).

opt_flag(Sp, S0, S) :- ( t(next(Sp), S0) -> any_token(S0, S) ; S = S0 ).
maybe_token(T, S0, S) :- ( t(T, S0) -> any_token(S0, S) ; S = S0 ).
optional(Sp, R, S0, S) :- ( t(next(Sp), S0) -> any_token(S0, S1), phrase(R, S1, S) ; S = S0 ).

until(Stop, R, S0, S) :- ( t(Stop, S0) -> S = S0 ; phrase(R, S0, S1), until(Stop, R, S1, S) ).
while(T, R, S0, S) :- until(non(T), R, S0, S).
chain(T, Step, S0, S) :- while(T, Step, S0, S).

separator(Sp, Stop, S0, S) :-
    (   t(next(Sp), S0) -> any_token(S0, S)
    ;   t(Stop, S0) -> S = S0
    ;   note_failure(S0), fail
    ).

% `a, b)` or `a, b,)`
list(R, Closer, S0, S) :-
    until(at_list_end(k(Closer)), (R, separator(',', next(Closer))), S0, S1),
    expect(Closer, S1, S).

each_after(Sp, R, S0, S) :- while(next(Sp), (any_token, R), S0, S).

% A part whose length is given by a function, which may fail.
measured(LenGoal, Part, S0, S) :-
    (   call(LenGoal, S0, N)
    ->  length(Part, N), append(Part, Rest, S0), skip_trivia(Rest, S)
    ;   note_failure(S0), fail
    ).

group(S0, S) :- measured(group_len, _, S0, S).

% Parse a slice of the input on its own, as Rattle parses a body or an item
% in a body after skipping it. Failures inside are reported at file offsets.
parse_slice(Goal, Part, S0) :-
    nb_getval(maraca_slice, slice(Base, Len)),
    length(S0, N0),
    Start is Base + Len - N0,
    length(Part, PLen),
    nb_setval(maraca_slice, slice(Start, PLen)),
    skip_trivia(Part, P1),
    (   phrase(Goal, P1, _)
    ->  nb_setval(maraca_slice, slice(Base, Len))
    ;   nb_setval(maraca_slice, slice(Base, Len)), fail
    ).

%% ============================================================
%% Grammar.antt and Grammar/Words.antt
%% ============================================================

all_items --> until(at_list_end(end), item).

% The `}` must be the last byte, so that it is the one at which braced_len stopped.
whole_body --> statements, only_if(at_last_byte), expect('}').

% A function's body: skipped to its brace, then parsed apart.
fn_body(S0, S) :-
    (   t(at_block, S0), braced_len(S0, N)
    ->  length(Part, N), append(Part, Rest, S0), skip_trivia(Rest, S),
        parse_slice(whole_body, Part, S0)
    ;   note_failure(S0), fail
    ).

% AnTT text: Rattle only measures it. Its inside, between the braces, is kept
% with its offset in the file, for the AnTT check after the parse. Role is
% term, for a clause, a ghost field's or item's type and value and prove!, or
% header, for the lines of a `ghost { .. };` import.
antt(Role, S0, S) :-
    (   t(at_block, S0), antt_len(S0, N)
    ->  N1 is N - 2, S0 = [_|In], length(Inner, N1), append(Inner, _, In),
        current_offset(S0, Off0), Off is Off0 + 1,
        nb_getval(maraca_antt, Pieces), nb_setval(maraca_antt, [piece(Role, Off, Inner)|Pieces]),
        drop(N, S0, R), skip_trivia(R, S)
    ;   note_failure(S0), fail
    ).

current_offset(S, Off) :-
    nb_getval(maraca_slice, slice(Base, Len)), length(S, N), Off is Base + Len - N.

identifier --> token(at(id)).
value_name --> ( test(next('_')) -> any_token ; identifier ).
a_name --> token(at_name).
lifetime --> maybe_token(at(lifetime)).
abi --> token(at(quoted)).

hints(IC, S0, S) :- after_hints(IC, S0, S).
hinted(R) --> ( test(next('#')) -> hints(false), R ; R ).

const_or_mut --> ( test(next(const)) -> any_token ; expect(mut) ).

access -->
    (   test(at_pin) -> any_token, ( test(next(const)) -> any_token ; opt_flag(mut) )
    ;   opt_flag(mut)
    ).

% After a `&`, `pin` needs `const` or `mut`.
borrow_access -->
    (   test(all([at_pin, non(any([second(const), second(mut)]))])) -> fail_here
    ;   access
    ).

%% ============================================================
%% Grammar/Items.antt
%% ============================================================

attribute -->
    expect('#'), opt_flag('!'), expect('['),
    (   test(next(unsafe)) -> any_token
    ;   test(at_tool) -> identifier, any_token, identifier
    ;   identifier
    ),
    optional('=', expr),
    ( test(next('(')) -> any_token, list(expr, ')') ; [] ),
    expect(']').

attributes --> while(next('#'), attribute).

maybe_bounds --> ( test(next(':')) -> any_token, bounds ; [] ).

generic -->
    attributes,
    (   test(at(lifetime)) -> any_token, maybe_bounds
    ;   test(next(const)) -> any_token, identifier, expect(':'), type, optional('=', argument)
    ;   test(at_level) -> any_token, identifier
    ;   identifier, maybe_bounds, optional('=', type)
    ).

generics -->
    (   test(next('<')) -> any_token, until(at_angle_end, (generic, angle_comma)), closing_angle
    ;   []
    ).

predicate -->
    (   test(at_logic) -> any_token, identifier
    ;   test(all([at(id), second('>=')])) -> any_token, any_token, condition
    ;   binder, ( test(at(lifetime)) -> any_token ; type ), expect(':'), bounds
    ).

where_comma --> ( test(any([at_where_end, at_logic])) -> [] ; token(next(',')) ).

predicates -->
    (   test(next(where)) -> any_token, until(at_where_end, (predicate, where_comma))
    ;   test(at_logic) -> until(at_where_end, (predicate, where_comma))
    ;   []
    ).

parameter -->
    (   test(next('&'))
    ->  any_token,
        (   test(any([at(lifetime), at_pin, next(self), all([next(mut), second(self)])]))
        ->  lifetime, borrow_access, token(next(self))
        ;   opt_flag(mut), alternative, optional(':', type)
        )
    ;   pattern_parameter
    ).

visibility -->
    (   test(next(pub))
    ->  any_token,
        ( test(at_restriction) -> expect('('), opt_flag(in), path(false), expect(')') ; [] )
    ;   []
    ).

pin --> ( test(at_pin) -> any_token ; [] ).

named_field -->
    attributes, visibility,
    (   test(next(ghost)) -> any_token, identifier, expect(':'), antt(term)
    ;   pin, identifier, expect(':'), type
    ).

tuple_field --> attributes, visibility, pin, type.

fields -->
    (   test(next('{')) -> any_token, list(named_field, '}')
    ;   test(next('(')) -> any_token, list(tuple_field, ')')
    ;   []
    ).

variant --> attributes, identifier, fields, optional('=', expr).

import -->
    (   test(next('*')) -> any_token
    ;   test(next('{')) -> any_token, list(import, '}')
    ;   test(next('::')) -> any_token, import
    ;   a_name,
        (   test(next('::')) -> any_token, import
        ;   test(next(as)) -> any_token, token(any([next('_'), at(id)]))
        ;   []
        )
    ).

members --> expect('{'), until(at_list_end(k('}')), item), expect('}').

impl -->
    expect(impl), generics,
    ( test(any([next('!'), next('?')])) -> any_token ; [] ),
    (   test(at_plain_path)
    ->  trait,
        (   test(next('!')) -> any_token, group
        ;   test(next(for)) -> any_token, type
        ;   []
        )
    ;   type
    ),
    ( test(next(as)) -> any_token, token(at(id)) ; [] ),
    predicates,
    members.

% A tuple struct's predicates follow its fields.
struct -->
    identifier, generics,
    (   test(next('(')) -> fields, predicates, expect(';')
    ;   predicates, ( test(next('{')) -> fields ; fields, expect(';') )
    ).

maybe_antt(Sp) --> ( test(next(Sp)) -> any_token, antt(term) ; [] ).

item_group --> ( test(next('{')) -> group ; group, expect(';') ).

function -->
    identifier, generics, expect('('), list(hinted(parameter), ')'),
    optional('->', type), predicates, clauses,
    ( test(next(';')) -> any_token ; fn_body ).

ghost_use --> expect(ghost), antt(header), expect(';').

declaration -->
    (   test(next(fn)) -> any_token, function
    ;   test(next(struct)) -> any_token, struct
    ;   test(next(enum)) -> any_token, identifier, generics, predicates, expect('{'), list(variant, '}')
    ;   test(next(trait)) -> any_token, identifier, generics, maybe_bounds, predicates, members
    ;   test(next(impl)) -> impl
    ;   test(next(type))
    ->  any_token, identifier, generics, maybe_bounds, predicates, optional('=', type), predicates,
        expect(';')
    ;   test(next(const)) -> any_token, value_name, expect(':'), type, optional('=', expr), expect(';')
    ;   test(next(static))
    ->  any_token, opt_flag(mut), value_name, expect(':'), type, optional('=', expr), expect(';')
    ;   test(next(mod)) -> any_token, identifier, ( test(next(';')) -> any_token ; members )
    ;   test(all([next(ghost), second('{')])) -> ghost_use
    ;   test(next(ghost)) -> any_token, identifier, maybe_antt(':'), maybe_antt('='), expect(';')
    ;   test(next(use)) -> any_token, import, expect(';')
    ;   test(all([next(extern), second(crate)]))
    ->  any_token, any_token, a_name, ( test(next(as)) -> any_token, value_name ; [] ), expect(';')
    ;   test(next(extern)) -> any_token, abi, ( test(next(fn)) -> any_token, function ; members )
    ;   token(at_macro_rules), any_token, identifier, item_group
    ).

modifiers -->
    opt_flag(final),
    (   test(all([next(const), any([second(async), second(unsafe), second(extern), second(fn)])]))
    ->  opt_flag(const)
    ;   []
    ),
    opt_flag(async), opt_flag(unsafe),
    ( test(at_modifier_word) -> identifier ; [] ).

% Later passes check which items, modifiers and attributes may stand where.
item -->
    (   test(all([next('#'), second('!')])) -> attribute
    ;   test(any([all([at_plain_path, non(at_modifier_word), non(at_macro_rules)]),
                  all([next('#'), at_hinted_call])]))
    ->  hinted(path(false)), expect('!'), item_group
    ;   attributes, visibility, modifiers, declaration
    ).

%% ============================================================
%% Grammar/Types.antt
%% ============================================================

type --> any_type.
trait --> ( test(at_plain_path) -> path(true) ; fail_here ).

closing_angle --> ( test(at_byte(0'>)) -> byte1 ; fail_here ).
angle_comma --> separator(',', at_byte(0'>)).

expr --> operand(1, true).

binder -->
    (   test(next(for))
    ->  any_token, expect('<'), until(at_angle_end, (token(at(lifetime)), angle_comma)), closing_angle
    ;   []
    ).

captures --> expect('<'), until(at_angle_end, (token(any([at(lifetime), at_name])), angle_comma)), closing_angle.

trait_bound --> opt_flag('?'), binder, trait.

bound -->
    (   test(at(lifetime)) -> any_token
    ;   test(next(use)) -> any_token, captures
    ;   test(next('(')) -> any_token, trait_bound, expect(')')
    ;   trait_bound
    ).

bounds --> while(at_bound, (bound, separator('+', non(at_bound)))).

argument -->
    (   test(at(lifetime)) -> any_token
    ;   test(at_literal) -> any_token
    ;   test(next('-')) -> any_token, token(at(num))
    ;   test(all([at(id), second('=')])) -> any_token, any_token, type
    ;   test(at_block) -> block_like
    ;   type,
        (   test(next('=')) -> any_token, type
        ;   test(next(':')) -> any_token, bounds
        ;   []
        )
    ).

angle_arguments --> byte1, until(at_angle_end, (argument, angle_comma)), closing_angle.

fn_signature --> expect('('), list(type, ')'), optional('->', type).

% Outside a type, arguments follow a `::`.
segment(InType) -->
    a_name,
    (   test(all([holds(InType), next('(')])) -> fn_signature
    ;   test(all([next('::'), any([second('<'), second('<<')])])) -> expect('::'), angle_arguments
    ;   test(all([holds(InType), any([next('<'), next('<<')])]))
    ->  angle_arguments, ( test(next('(')) -> fn_signature ; [] )
    ;   []
    ).

segments(InType) --> segment(InType), each_after('::', segment(InType)).

% A leading `::` is a segment of its own.
path(InType) -->
    (   test(at_byte(0'<))
    ->  byte1, type, optional(as, trait), closing_angle, expect('::'), segments(InType)
    ;   test(next('::')) -> any_token, segments(InType)
    ;   segments(InType)
    ).

array_length --> expr.

% Its name means nothing.
fn_input -->
    (   test(all([any([at(id), next('_')]), second(':')])) -> any_token, any_token, type
    ;   type
    ).

any_type -->
    (   test(at_path) -> path(true), ( test(next('!')) -> any_token, group ; [] )
    ;   test(at_byte(0'&)) -> byte1, lifetime, borrow_access, type
    ;   test(next('*')) -> any_token, const_or_mut, type
    ;   test(next('('))
    ->  any_token,
        (   test(next(')')) -> any_token
        ;   type, ( test(next(')')) -> any_token ; expect(','), list(type, ')') )
        )
    ;   test(next('['))
    ->  any_token, type, ( test(next(';')) -> any_token, array_length ; [] ), expect(']')
    ;   test(next(dyn)) -> any_token, bounds
    ;   test(any([next(fn), next(for), next(unsafe), next(extern)]))
    ->  binder, opt_flag(unsafe), ( test(next(extern)) -> any_token, abi ; [] ),
        expect(fn), ( test(next('<')) -> angle_arguments ; [] ),
        expect('('), list(fn_input, ')'), optional('->', type)
    ;   test(next('!')) -> any_token
    ;   test(next('_')) -> any_token
    ;   expect(impl), bounds
    ).

%% ============================================================
%% Grammar/Patterns.antt
%% ============================================================

alternative --> any_alternative.

pat --> opt_flag('|'), alternative, ( test(next('|')) -> each_after('|', alternative) ; [] ).

field_pat -->
    (   test(second(':')) -> ( test(at(num)) -> any_token ; identifier ), any_token, pat
    ;   opt_flag(ref), access, a_name
    ).

literal_pat --> opt_flag('-'), token(at_literal).

constant_pat --> ( test(at_path) -> path(false) ; literal_pat ).

maybe_at --> ( test(next('@')) -> any_token, alternative ; [] ).

range_pat --> any_token, ( test(at_constant) -> constant_pat ; [] ).

maybe_range --> ( test(at_range) -> range_pat ; [] ).

path_pat -->
    (   test(all([at(id), second('@')])) -> any_token, maybe_at
    ;   path(false),
        (   test(next('(')) -> any_token, list(pat, ')')
        ;   test(next('{'))
        ->  any_token,
            until(at_fields_end, (hinted(field_pat), separator(',', next('}')))),
            opt_flag('..'), expect('}')
        ;   test(next('!')) -> any_token, group
        ;   maybe_range
        )
    ).

any_alternative -->
    (   test(any([next(ref), next(mut), at_pin])) -> opt_flag(ref), access, a_name, maybe_at
    ;   test(at_path) -> path_pat
    ;   test(next('_')) -> any_token
    ;   test(at_rest) -> any_token
    ;   test(at_range) -> range_pat
    ;   test(next('('))
    ->  any_token,
        (   test(any([next(')'), at_rest])) -> list(pat, ')')
        ;   pat, ( test(next(')')) -> any_token ; expect(','), list(pat, ')') )
        )
    ;   test(next('[')) -> any_token, list(pat, ']')
    ;   test(at_byte(0'&)) -> byte1, only_if(non(at_pin)), opt_flag(mut), alternative
    ;   literal_pat, maybe_range
    ).

%% ============================================================
%% Grammar/Expressions.antt
%% ============================================================

condition --> operand(1, false).

block_like --> any_block_like.

suffix -->
    (   test(next('.'))
    ->  any_token,
        (   test(next(await)) -> any_token
        ;   test(at(num)) -> tuple_index
        ;   test(any([second('('), second('::')])) -> segment(false), expect('('), list(expr, ')')
        ;   identifier
        )
    ;   test(next('?')) -> any_token
    ;   test(next('[')) -> any_token, expr, expect(']')
    ;   any_token, list(expr, ')')
    ).

% The `0` of `t.0.1`: only the word, not the whole number token.
tuple_index(S0, S) :- word_end(S0, 0, N), past(N, S0, S).

maybe_operand(L, St) -->
    (   test(any([next(';'), next(','), next(')'), next(']'), next('}'), next('=>'), at(end),
                  all([non(holds(St)), next('{')])]))
    ->  []
    ;   operand(L, St)
    ).

range(St) --> any_token, maybe_operand(3, St), only_if(non(at_operator(1))).

% Only assignments group to the right.
operator(St, S0, S) :-
    tok(S0, K), precedence(K, Tight),
    (   Tight >= 12
    ->  phrase((any_token, type, only_if(non(at_suffix))), S0, S)
    ;   Tight =:= 2
    ->  range(St, S0, S)
    ;   ( Tight =:= 1 -> L = 1 ; L is Tight + 1 ),
        phrase((any_token, operand(L, St), only_if(non(at_second_comparison(Tight)))), S0, S)
    ).

at_end(E) --> only_if(any([next(E), at_list_end(k('}'))])).

% A statement or an arm ends at a block's `}`, unless a `.` or a `?` follows.
after_block(E) -->
    (   test(any([next('.'), next('?')]))
    ->  chain(at_suffix, suffix), chain(at_operator(1), operator(true)), at_end(E)
    ;   []
    ).

ended_by(E) --> ( test(at_block_like) -> block_like, after_block(E) ; expr, at_end(E) ).

macro_call --> path(false), expect('!'), group.

prove --> any_token, any_token, antt(term).

statement -->
    (   test(next(let))
    ->  any_token, pat, optional(':', type), optional('=', expr), optional(else, block), expect(';')
    ;   test(next(';')) -> any_token
    ;   test(at_item) -> item_in_body
    ;   (   test(at_block_like) -> ended_by(';')
        ;   test(at_prove) -> prove
        ;   test(all([at_plain_path, starts_braced_call])) -> macro_call, after_block(';')
        ;   ended_by(';')
        ),
        opt_flag(';')
    ).

% An item in a body is skipped, then parsed apart.
item_in_body(S0, S) :-
    measured(item_len, Part, S0, S),
    parse_slice(all_items, Part, S0).

statements --> token(at_block), until(at_list_end(k('}')), hinted(statement)).

block --> statements, expect('}').

arm --> pat, optional(if, expr), expect('=>'), ended_by(',').

labeled -->
    ( test(at(lifetime)) -> any_token, expect(':') ; [] ),
    (   test(next(loop)) -> any_token, block
    ;   test(next(while)) -> any_token, condition, block
    ;   test(next(for)) -> any_token, pat, expect(in), condition, block
    ;   block
    ).

any_block_like -->
    (   test(at_block) -> block
    ;   test(next(if))
    ->  any_token, condition, block,
        (   test(next(else))
        ->  any_token, ( test(any([next(if), at_block])) -> block_like ; fail_here )
        ;   []
        )
    ;   test(next(match))
    ->  any_token, condition, expect('{'),
        until(at_list_end(k('}')), (hinted(arm), opt_flag(','))), expect('}')
    ;   test(next(unsafe)) -> any_token, block
    ;   test(next(do)) -> any_token, block, token(at_word("finally")), block
    ;   test(next(const)) -> any_token, block
    ;   labeled
    ).

field_value -->
    (   test(at(num)) -> any_token, expect(':'), expr
    ;   identifier, ( test(next(':')) -> any_token, expr ; [] )
    ).

% The `..` of `S { a, .. } = s` is read as a range, like that of `(a, ..) = t`.
struct_base --> ( test(all([next('..'), second('}')])) -> expr ; optional('..', expr) ).

path_expr(St) -->
    path(false),
    (   test(next('!')) -> any_token, group
    ;   test(all([holds(St), next('{')]))
    ->  expect('{'),
        until(at_fields_end, (hinted(field_value), separator(',', next('}')))),
        struct_base, expect('}')
    ;   []
    ).

contract_clause -->
    (   test(next(ghost)) -> any_token, identifier, expect(':'), antt(term)
    ;   test(next(for)) -> any_token, token(at(quoted)), antt(term)
    ;   any_token, opt_flag('*'), maybe_token(at(id)), antt(term)
    ).

clauses --> while(at_clause, contract_clause).

pattern_parameter --> alternative, optional(':', type).

closure(St) -->
    opt_flag(move),
    ( test(next('||')) -> any_token ; expect('|'), list(hinted(pattern_parameter), '|') ),
    (   test(any([next('->'), at_clause])) -> optional('->', type), clauses, block
    ;   operand(1, St)
    ).

keyword_expr(St) -->
    (   test(next(return)) -> any_token, maybe_operand(1, true)
    ;   test(next(break))
    ->  any_token, lifetime,
        ( test(all([non(holds(St)), next('{')])) -> [] ; maybe_operand(1, true) )
    ;   test(next(continue)) -> any_token, lifetime
    ;   test(next(let)) -> any_token, pat, expect('='), operand(5, St)
    ;   test(all([next(async), closure_is_second])) -> any_token, closure(St)
    ;   test(next(async)) -> any_token, opt_flag(move), clauses, block
    ;   test(next('#'))
    ->  hints(true), ( test(any([next('|'), next('||'), next(move)])) -> closure(St) ; fail_here )
    ;   fail_here
    ).

primary(St) -->
    (   test(at_prove) -> prove
    ;   test(at_path) -> path_expr(St)
    ;   test(at_literal) -> any_token
    ;   test(next('_')) -> any_token
    ;   test(next('('))
    ->  any_token,
        (   test(next(')')) -> any_token
        ;   expr, ( test(next(')')) -> any_token ; expect(','), list(expr, ')') )
        )
    ;   test(next('['))
    ->  any_token,
        (   test(next(']')) -> any_token
        ;   expr,
            (   test(next(';')) -> any_token, expr, expect(']')
            ;   separator(',', next(']')), list(expr, ']')
            )
        )
    ;   test(at_block_like) -> block_like
    ;   test(any([next('|'), next('||'), next(move)])) -> closure(St)
    ;   keyword_expr(St)
    ).

borrow(St) -->
    byte1,
    (   test(all([at_word("raw"), any([second(const), second(mut)])])) -> any_token, const_or_mut
    ;   borrow_access
    ),
    operand(13, St).

unary(St) -->
    (   test(any([next('-'), next('!'), next('*')])) -> any_token, operand(13, St)
    ;   test(any([next('&'), next('&&')])) -> borrow(St)
    ;   test(at_range) -> range(St)
    ;   primary(St), chain(at_suffix, suffix)
    ).

% An expression whose operators have at least this precedence (Grammar.any_operand).
operand(Lowest, St) --> unary(St), chain(at_operator(Lowest), operator(St)).
