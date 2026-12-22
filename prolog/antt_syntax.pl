:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
%
% antt_syntax.pl - a syntax checker for AnTT surface text, in SWI-Prolog.
% It ports AnTT's lexical rules, layout rule and concrete grammar (Copyright
% 2026 Anthropic PBC, Apache-2.0); see NOTICE.
%
% AnTT is the proof language that Rattle's contracts are written in: the text
% of `requires { .. }`, `ensures { .. }` and `ghost { .. };` in a .rt file, and
% the .antt files beside it. This module checks that such text is well formed
% as AnTT reads it, before scope checking: it does not resolve names, so it
% does not resolve operators either (AnTT's mixfix step, s2 §2.4, needs the
% fixities of the names in scope), and it checks no types or proofs.
%
% It follows these parts of AnTT's elaborator specification, in
% antt/docs/elaborator/ at the commit that maraca_syntax:grammar_pin/1 names:
%
%   s2-lexing-layout-mixfix.md §2.1   tokens, comments, escaped names, numerals
%   s2-lexing-layout-mixfix.md §2.2   the layout rule, as a token-stream transformer
%   appendix-grammar-and-names.md A   the concrete grammar, after layout
%
% The grammar of Appendix A is context-free, and AnTT holds its parser to it
% with an Earley recognizer. So here it is written almost rule for rule as a
% tabled DCG over token positions, which accepts what the grammar derives,
% left recursion included. The conditions that the appendix lists as "what
% the rules cannot say" are not checked, nor is imported syntax (`syntax ⟦◌⟧`
% on a `from` line, whose bodies a plug-in reads): a file that brings such
% syntax is reported as not checked.
%
% Usage:
%   antt_check_file(+File, -Result)    a .antt file
%   antt_check_text(+Text, -Result)    the text of a file, or of a `ghost { .. }` import
%   antt_check_term(+Text, -Result)    a term, as in a contract clause
% Result = ok ; refused(Line, Col) ; lex_error(Line, Col, What) ; layout_error(Line, Col, What)
%        ; not_checked(imported_syntax)
% Line and Col count from 1, Col in characters.
%
% The parse is tabled. Only this module's tables are cleared, before and after
% each check, and the library sets no flags. A very large file (megabytes) may
% need more than SWI-Prolog's default table_space; the scripts raise it, and a
% host can do the same with set_prolog_flag(table_space, Bytes).

:- module(antt_syntax, [
    antt_check_file/2,
    antt_check_text/2,
    antt_check_term/2,
    antt_tokens/3
]).

:- use_module(library(lists)).
:- use_module(library(readutil)).
:- use_module(library(apply)).
:- use_module(library(yall)).

%% ============================================================
%% Entry points
%% ============================================================

antt_check_file(File, Result) :-
    read_file_to_codes(File, Codes, [encoding(utf8)]),
    check(file, Codes, Result).

antt_check_text(Text, Result) :-
    to_codes(Text, Codes), check(file, Codes, Result).

antt_check_term(Text, Result) :-
    to_codes(Text, Codes), check(term, Codes, Result).

to_codes(Text, Codes) :- ( is_list(Text) -> Codes = Text ; string_codes(Text, Codes) ).

%% antt_tokens(+Mode, +Text, -Tokens): the laid-out tokens, for debugging.
antt_tokens(Mode, Text, Toks) :-
    to_codes(Text, Codes),
    catch(( lex(Codes, Raw), mark_from(Raw, Raw1), layout(Mode, Raw1, Toks) ), E, Toks = E).

check(Mode, Codes, Result) :-
    catch(check_(Mode, Codes, Result), antt_error(R), Result = R).

check_(Mode, Codes, Result) :-
    lex(Codes, Raw0),
    (   imports_syntax(Raw0)
    ->  Result = not_checked(imported_syntax)
    ;   mark_from(Raw0, Raw),
        layout(Mode, Raw, Toks),
        parse(Mode, Toks, Result)
    ).

imports_syntax(Toks) :-
    append(_, [tok(name(syntax), _, _), tok(name(N), _, _)|_], Toks),
    sub_atom(N, _, _, _, '◌'), !.

%% ============================================================
%% §2.1 Tokens
%% ============================================================

% A token is tok(Kind, Line, Col), Line from 1 and Col from 0. Kinds:
%   name(A) qname(A) num(Value, Plain) bignum text hole levelblank
%   holeopen holeclose proj rw(Word) p(Punct)
% and, after layout, vopen, vsep and vclose.

err(Kind, L, C, What) :- C1 is C+1, E =.. [Kind, L, C1, What], throw(antt_error(E)).

% Characters that end a name, beside white space.
delim(C) :- memberchk(C, `(){}⦃⦄.;,@"«»`).

ws(0' ). ws(0'\n).

% Tabs, controls other than the newline, and characters that draw nothing.
forbidden(C) :- C < 0x80, !, C =\= 0'\n, ( C < 32 ; C =:= 127 ).
forbidden(C) :- C =< 0x9f, !.
forbidden(C) :- memberchk(C, [0xa0, 0xad, 0x61c, 0x1680, 0x180e, 0x2028, 0x2029, 0x202f,
                             0x205f, 0x3000, 0xfeff]), !.
forbidden(C) :- between(0x2000, 0x200f, C), !.
forbidden(C) :- between(0x202a, 0x202e, C), !.
forbidden(C) :- between(0x2060, 0x206f, C), !.
forbidden(C) :- between(0xfe00, 0xfe0f, C), !.
forbidden(C) :- between(0xfff0, 0xfff8, C), !.
forbidden(C) :- between(0xe0000, 0xe0fff, C), !.

reserved(W) :- memberchk(W, [data, record, where, deriving, module, mutual, use, mod, pub,
    package, unfoldable, abbrev, axiom, unfold, open, unfolding, ruleset, let, in, do, elim,
    as, infix, infixl, infixr, 'Type', '𝕀', '𝔽', coe, fcoe, tcoe, hcom, com, 'λ', '→', '×',
    ':', '=', '↦', '|', '[', ']', '_']).

lex(Codes, Toks) :- lex(Codes, 1, 0, Toks).

lex([], _, _, []) :- !.
lex([C|Cs], L, Col, Toks) :-
    (   C =:= 0'\n -> L1 is L+1, lex(Cs, L1, 0, Toks)
    ;   C =:= 0'  -> Col1 is Col+1, lex(Cs, L, Col1, Toks)
    ;   forbidden(C) -> format(atom(W), 'character U+~16r cannot stand in AnTT text', [C]), err(lex_error, L, Col, W)
    ;   C =:= 0'-, Cs = [0'-|_] -> skip_line(Cs, R), L1 is L+1, lex(R, L1, 0, Toks)
    ;   C =:= 0'{, Cs = [0'-|R0] -> block_comment(R0, 1, L, Col+2, R, L1, Col1, L, Col), lex(R, L1, Col1, Toks)
    ;   C =:= 0'{, Cs = [0'!|R] -> Toks = [tok(holeopen, L, Col)|T], Col1 is Col+2, lex(R, L, Col1, T)
    ;   memberchk(C, `(){}⦃⦄;,`) -> atom_codes(P, [C]), Toks = [tok(p(P), L, Col)|T], Col1 is Col+1, lex(Cs, L, Col1, T)
    ;   C =:= 0'" -> text(Cs, L, Col, N, R), Toks = [tok(text, L, Col)|T], Col1 is Col+N+1, lex(R, L, Col1, T)
    ;   C =:= 0'@ -> err(lex_error, L, Col, '@ is not used in AnTT text')
    ;   C =:= 0'. -> dot([C|Cs], L, Col, Toks)
    ;   C =:= 0'» -> err(lex_error, L, Col, '» with no « before it')
    ;   C =:= 0'b, Cs = [0''|_], byte_word([C|Cs], V, N, R) -> Toks = [tok(num(V, false), L, Col)|T], Col1 is Col+N, lex(R, L, Col1, T)
    ;   word([C|Cs], L, Col, Toks)
    ).

skip_line([], []).
skip_line([C|Cs], R) :- ( C =:= 0'\n -> R = Cs ; skip_line(Cs, R) ).

% Nested {- -}: only {- and -} count inside.
block_comment([], _, _, _, _, _, _, L0, C0) :- !, err(lex_error, L0, C0, 'this comment is never closed').
block_comment([C|Cs], D, L, Col0, R, L1, Col1, L0, C00) :-
    Col is Col0,
    (   C =:= 0'-, Cs = [0'}|R2]
    ->  ( D =:= 1 -> R = R2, L1 = L, Col1 is Col+2
        ; D1 is D-1, block_comment(R2, D1, L, Col+2, R, L1, Col1, L0, C00) )
    ;   C =:= 0'{, Cs = [0'-|R2] -> D1 is D+1, block_comment(R2, D1, L, Col+2, R, L1, Col1, L0, C00)
    ;   C =:= 0'\n -> L2 is L+1, block_comment(Cs, D, L2, 0, R, L1, Col1, L0, C00)
    ;   forbidden(C) -> format(atom(W), 'character U+~16r cannot stand in AnTT text', [C]), err(lex_error, L, Col, W)
    ;   block_comment(Cs, D, L, Col+1, R, L1, Col1, L0, C00)
    ).

% A quoted text ends on its line. N counts the characters after the opening quote.
text(Cs, L, Col, N, R) :- text_(Cs, 0, N, R, L, Col).
text_([], _, _, _, L, Col) :- err(lex_error, L, Col, 'this text is never closed').
text_([C|Cs], N0, N, R, L, Col) :-
    (   C =:= 0'" -> N is N0+1, R = Cs
    ;   C =:= 0'\n -> err(lex_error, L, Col, 'a text ends on its line')
    ;   C =:= 0'\\, Cs = [_|Cs1] -> N1 is N0+2, text_(Cs1, N1, N, R, L, Col)
    ;   N1 is N0+1, text_(Cs, N1, N, R, L, Col)
    ).

% A dot where a token starts: `..`, the dot before a group, a binder's dot, or a projection.
dot([_|Cs], L, Col, Toks) :-
    (   Cs = [0'., C3|_], C3 =\= 0'. -> Toks = [tok(rw('..'), L, Col)|T], drop2(Cs, R), Col1 is Col+2, lex(R, L, Col1, T)
    ;   Cs = [0'.] -> Toks = [tok(rw('..'), L, Col)|T], Col1 is Col+2, lex([], L, Col1, T)
    ;   ( Cs = [] ; Cs = [C|_], ( ws(C) ; C =:= 0'{ ) )
    ->  Toks = [tok(p('.'), L, Col)|T], Col1 is Col+1, lex(Cs, L, Col1, T)
    ;   Cs = [C|_], \+ delim(C), \+ ws(C)
    ->  run(Cs, Run, R), length(Run, N),
        Toks = [tok(proj, L, Col)|T], Col1 is Col+1+N, lex(R, L, Col1, T)
    ;   err(lex_error, L, Col, 'a dot is a qualified name\'s, a projection\'s or a binder\'s')
    ).
drop2([_|R], R).

% A run of name characters; «…» is an escaped atom inside it.
run([], [], []).
run([C|Cs], Run, R) :-
    (   C =:= 0'«
    ->  esc(Cs, E, R1), append([C|E], Rest, Run), run(R1, Rest, R)
    ;   ( ws(C) ; delim(C) ; forbidden(C) ) -> Run = [], R = [C|Cs]
    ;   Run = [C|Rest], run(Cs, Rest, R)
    ).

esc([], _, _) :- throw(antt_error(lex_error(0, 0, 'an escaped name is never closed'))).
esc([C|Cs], E, R) :-
    (   C =:= 0'» -> E = [C], R = Cs
    ;   ( ws(C) ; C =:= 0'« ) -> throw(antt_error(lex_error(0, 0, 'an escaped name holds no space')))
    ;   E = [C|E1], esc(Cs, E1, R)
    ).

% A word: a run, perhaps joined by dots to more runs into a qualified name.
word(Cs, L, Col, Toks) :-
    run(Cs, Run, R0),
    (   Run == []
    ->  err(lex_error, L, Col, 'no token starts with this character')
    ;   qualified(R0, Segs, R),
        length(Run, N0), foldl([S, A0, A]>>(length(S, K), A is A0+K+1), Segs, N0, N),
        (   Segs == []
        ->  classify(Run, L, Col, R, Kind, R1, Extra)
        ;   atomic_list_concat_codes([Run|Segs], Q), Kind = qname(Q), R1 = R, Extra = 0
        ),
        Toks = [tok(Kind, L, Col)|T],
        Col1 is Col + N + Extra,
        lex(R1, L, Col1, T)
    ).

qualified([0'., C|Cs], [Seg|Segs], R) :-
    \+ ws(C), \+ delim(C), C =\= 0'., !,
    run([C|Cs], Seg, R0), qualified(R0, Segs, R).
qualified([0'., 0'«|Cs], [Seg|Segs], R) :- !,
    run([0'«|Cs], Seg, R0), qualified(R0, Segs, R).
qualified(R, [], R).

atomic_list_concat_codes(Runs, A) :-
    maplist([Cs, X]>>atom_codes(X, Cs), Runs, As), atomic_list_concat(As, '.', A).

% classify(+Run, +L, +Col, +Rest, -Kind, -Rest1, -ExtraColumns)
classify(Run, L, Col, R, Kind, R1, Extra) :-
    atom_codes(W, Run),
    (   W == '!', R = [0'}|R2] -> Kind = holeclose, R1 = R2, Extra = 1
    ;   Run = [0'?|Q] -> R1 = R, Extra = 0, ( level_blank(Q) -> Kind = levelblank ; Kind = hole )
    ;   reserved(W) -> Kind = rw(W), R1 = R, Extra = 0
    ;   numeral(Run, L, Col, Kind) -> R1 = R, Extra = 0
    ;   Kind = name(W), R1 = R, Extra = 0
    ).

level_blank(Q) :- atom_codes('ℓ', [E]), Q = [E, D|Ds], maplist([C]>>digit(C), [D|Ds]).

digit(C) :- C >= 0'0, C =< 0'9.
alnum_(C) :- ( digit(C) ; C >= 0'a, C =< 0'z ; C >= 0'A, C =< 0'Z ; C =:= 0'_ ), !.

% Numerals, Rust's five ways. A malformed one is an error.
numeral(Run, L, Col, Kind) :-
    Run = [D|_], digit(D), !,
    (   Run = [0'0, X|Ds], memberchk(X, `xobXOB`)
    ->  (   maplist(alnum_, Ds) -> true ; fail ),
        (   memberchk(X, `xob`), radix(X, Radix), good_underscores(Ds), Ds \== [],
            maplist(radix_digit(Radix), Ds)
        ->  digits_value(Ds, Radix, V), num_kind(V, false, Kind)
        ;   err(lex_error, L, Col, 'this numeral is not well formed')
        )
    ;   maplist([C]>>(digit(C) ; C =:= 0'_), Run)
    ->  (   good_underscores(Run) -> digits_value(Run, 10, V), num_kind(V, true, Kind)
        ;   err(lex_error, L, Col, 'this numeral is not well formed')
        )
    ).
numeral(Run, _, _, num(V, false)) :-
    Run = [0'b, 0''|Rest], byte_literal(Rest, V).

% A byte literal as a word of its own: b'x', b'\n', b'\x41', with a delimiter or a space after it.
byte_word([0'b, 0''|Rest], V, N, R) :-
    (   Rest = [C, 0''|R], C >= 0' , C =< 0'~, C =\= 0'', C =\= 0'\\ -> V = C, N = 4
    ;   Rest = [0'\\, 0'x, H1, H2, 0''|R], radix_digit(16, H1), radix_digit(16, H2), H1 =\= 0'_, H2 =\= 0'_
    ->  digits_value([H1, H2], 16, V), V =< 255, N = 7
    ;   Rest = [0'\\, E, 0''|R], esc_byte(E, V) -> N = 5
    ),
    ( R = [] -> true ; R = [D|_], ( ws(D) ; delim(D) ) ).

byte_literal([C, 0''], C) :- C >= 0'!, C =< 0'~, C =\= 0'', C =\= 0'\\.
byte_literal([0'\\, E, 0''], V) :- esc_byte(E, V).
byte_literal([0'\\, 0'x, H1, H2, 0''], V) :- radix_digit(16, H1), radix_digit(16, H2), digits_value([H1, H2], 16, V), V =< 255.
esc_byte(0'\\, 92). esc_byte(0'", 34). esc_byte(0'', 39). esc_byte(0'n, 10).
esc_byte(0'r, 13). esc_byte(0't, 9). esc_byte(0'0, 0).

radix(0'x, 16). radix(0'o, 8). radix(0'b, 2).
radix_digit(_, 0'_) :- !.
radix_digit(R, C) :- digit_val(C, V), V < R.
digit_val(C, V) :- ( digit(C) -> V is C - 0'0 ; C >= 0'a, C =< 0'f -> V is C - 0'a + 10 ; C >= 0'A, C =< 0'F -> V is C - 0'A + 10 ).
good_underscores(Ds) :-
    Ds = [F|_], F =\= 0'_, last(Ds, La), La =\= 0'_,
    \+ append(_, [0'_, 0'_|_], Ds).
digits_value(Ds, R, V) :-
    foldl({R}/[C, A0, A]>>( C =:= 0'_ -> A = A0 ; digit_val(C, D), A is A0*R + D ), Ds, 0, V).
num_kind(V, Plain, Kind) :- ( V < 4294967296 -> Kind = num(V, Plain) ; Kind = bignum ).

% `from` is a word only at the head of its line, behind marks, with a `use`
% after it on the line outside brackets; elsewhere it is a name.
mark_from(Toks, Out) :- mark_from(Toks, none, Out).
mark_from([], _, []).
mark_from([T|Ts], Prev, [T1|Out]) :-
    T = tok(K, L, _),
    (   K == name(from), heads_line(Prev, L), arg(3, T, FC), use_follows(Ts, L, FC, 0)
    ->  T1 = tok(rw(from), L, _), arg(3, T, C), arg(3, T1, C)
    ;   T1 = T
    ),
    ( marks_only(K) -> Prev1 = mark(L, Prev) ; Prev1 = tok(L) ),
    mark_from(Ts, Prev1, Out).

marks_only(rw(pub)). marks_only(rw(unfoldable)).
heads_line(none, _).
heads_line(tok(L0), L) :- L0 < L.
heads_line(mark(L0, P), L) :- ( L0 < L -> true ; heads_line(P, L) ).

% The `use` may stand on a further line of the `from` line, one right of its column.
use_follows([tok(K, L1, C1)|Ts], L, FC, D) :-
    ( L1 =:= L -> true ; C1 > FC ),
    (   K == rw(use), D =:= 0 -> true
    ;   memberchk(K, [rw(':'), rw('='), p(';'), rw(where), rw(mutual), rw(open), rw(let), rw(in), rw(do)]), D =:= 0 -> fail
    ;   opener(K) -> D1 is D+1, use_follows(Ts, L, FC, D1)
    ;   closer(K) -> D1 is D-1, use_follows(Ts, L, FC, D1)
    ;   use_follows(Ts, L, FC, D)
    ).

opener(p('(')). opener(p('{')). opener(p('⦃')). opener(rw('[')). opener(holeopen).
closer(p(')')). closer(p('}')). closer(p('⦄')). closer(rw(']')). closer(holeclose).

closes(p('('), p(')')). closes(p('{'), p('}')). closes(p('⦃'), p('⦄')).
closes(rw('['), rw(']')). closes(holeopen, holeclose).

%% ============================================================
%% §2.2 Layout
%% ============================================================

% The stack holds blocks, block(Col, decl | do), and brackets, brk(Opener, IsRecordBrace, Line, Col),
% innermost first. layout(+Mode, +Tokens, -Kinds) gives the kinds, the virtual ones included,
% each as k(Kind, Line, Col).

layout(term, Toks, Out) :- !, lay(Toks, term, [], none, 0, Out, []).
layout(file, [], [k(vopen, 1, 0), k(vclose, 1, 0)]) :- !.
layout(file, Toks, [k(vopen, L, C)|Out]) :-
    Toks = [tok(_, L, C)|_],
    lay(Toks, file, [block(C, decl)], first, 0, Out, []).

% lay(+Toks, +Mode, +Stack, +Pending, +PrevLine, -Out, +Recent)
%   Pending: none, first (the file's first token), or open(Kind, Line) after a layout keyword.
%   Recent: the last few kinds, newest first, to tell a record's brace.
lay([], _, Stack, Pending, L, Out, _) :-
    (   Pending = open(_, _) -> Out = [k(vopen, L, 0), k(vclose, L, 0)|Out1] ; Out = Out1 ),
    close_all(Stack, L, Out1).
lay([tok(K, L, C)|Ts], Mode, Stack0, Pending, PrevL, Out, Recent) :-
    (   Pending = open(BK, KL)
    ->  innermost_block_col(Stack0, N),
        (   ( L =:= KL ; C > N )
        ->  Stack1 = [block(C, BK)|Stack0], Out = [k(vopen, L, C)|Out1], NewLine = false
        ;   Out = [k(vopen, L, C), k(vclose, L, C)|Out1], Stack1 = Stack0, newline(L, PrevL, NewLine)
        )
    ;   Pending == first -> Stack1 = Stack0, Out = Out1, NewLine = false
    ;   Stack1 = Stack0, Out = Out1, newline(L, PrevL, NewLine)
    ),
    (   NewLine == true -> line_start(Stack1, K, L, C, Stack2, Out1, Out2) ; Stack2 = Stack1, Out2 = Out1 ),
    token(K, L, C, Mode, Stack2, Stack3, Out2, Out3, Recent, Pending1),
    lay(Ts, Mode, Stack3, Pending1, L, Out3, [K|Recent]).

newline(L, PrevL, NL) :- ( L > PrevL -> NL = true ; NL = false ).

innermost_block_col([], -1).
innermost_block_col([block(N, _)|_], N) :- !.
innermost_block_col([_|S], N) :- innermost_block_col(S, N).

% Rule (2), and (4) and (5c) at a line's first token.
line_start([], _, _, _, [], O, O).
line_start([brk(B, R, BL, BC)|S], K, L, C, [brk(B, R, BL, BC)|S], O, O) :-
    innermost_block_col(S, N),
    (   C > N -> true
    ;   closer(K), closes(B, K), C =:= N -> true
    ;   err(layout_error, L, C, 'this line is at or left of its block while a bracket is open')
    ).
line_start([block(N, Kind)|S], K, L, C, Stack, O0, O) :-
    (   C > N -> Stack = [block(N, Kind)|S], O0 = O
    ;   C =:= N, Kind == do, memberchk(K, [rw(where), rw(in), rw('='), rw(use)])
    ->  O0 = [k(vclose, L, C)|O1], line_start_after_do(S, K, L, C, Stack, O1, O)
    ;   C =:= N -> Stack = [block(N, Kind)|S], O0 = [k(vsep, L, C)|O]
    ;   O0 = [k(vclose, L, C)|O1],
        (   Kind == decl, S = [block(M, _)|_], C > M
        ->  err(layout_error, L, C, 'this line starts inside the block it follows but left of its items')
        ;   S == [], C > 0, Kind == decl
        ->  err(layout_error, L, C, 'this line starts left of the block')
        ;   line_start_after(S, Kind, K, L, C, Stack, O1, O)
        )
    ).

line_start_after(S, do, K, L, C, Stack, O1, O) :- !, line_start_after_do(S, K, L, C, Stack, O1, O).
line_start_after(S, _, K, L, C, Stack, O1, O) :- line_start(S, K, L, C, Stack, O1, O).

% (5d) after a do block, the line may go on with the item around it.
line_start_after_do([], _, _, _, [], O, O).
line_start_after_do([brk(B, R, BL, BC)|S], _, _, _, [brk(B, R, BL, BC)|S], O, O).
line_start_after_do([block(N, Kind)|S], K, L, C, Stack, O0, O) :-
    (   C > N -> Stack = [block(N, Kind)|S], O0 = O
    ;   line_start([block(N, Kind)|S], K, L, C, Stack, O0, O)
    ).

token(K, L, C, Mode, S0, S, O0, O, Recent, Pending) :-
    (   opener(K)
    ->  O0 = [k(K, L, C)|O], ( K == p('{'), record_brace(Recent) -> R = true ; R = false ),
        S = [brk(K, R, L, C)|S0], Pending = none
    ;   closer(K)
    ->  pop_dos(S0, L, C, S1, O0, O1),
        (   S1 = [brk(B, _, _, _)|S2], closes(B, K) -> S = S2, O1 = [k(K, L, C)|O], Pending = none
        ;   err(layout_error, L, C, 'this closes no bracket that is open')
        )
    ;   ( K == p(',') ; K == rw('|') )
    ->  ( has_brk(S0) -> pop_dos(S0, L, C, S, O0, O1) ; S = S0, O1 = O0 ),
        O1 = [k(K, L, C)|O], Pending = none
    ;   K == p(';')
    ->  (   S0 = [_|_], innermost_brk(S0, brk(_, true)) -> pop_dos(S0, L, C, S, O0, O1) ; S = S0, O1 = O0 ),
        O1 = [k(K, L, C)|O], Pending = none
    ;   K == rw(do)
    ->  S = S0, O0 = [k(K, L, C)|O], Pending = open(do, L)
    ;   ( K == rw(where) ; K == rw(mutual) ), Mode == file
    ->  S = S0, O0 = [k(K, L, C)|O], Pending = open(decl, L)
    ;   S = S0, O0 = [k(K, L, C)|O], Pending = none
    ).

has_brk(S) :- memberchk(brk(_, _, _, _), S).
innermost_brk([brk(B, R, _, _)|_], brk(B, R)) :- !.
innermost_brk([_|S], X) :- innermost_brk(S, X).

% (5b) end the do blocks opened since the innermost bracket.
pop_dos([block(_, do)|S], L, C, S1, [k(vclose, L, C)|O0], O) :- !, pop_dos(S, L, C, S1, O0, O).
pop_dos(S, _, _, S, O, O).

% (6a) A record's brace: `record {`, or `record x {` with one token or group between,
% but not the head of a record declaration.
record_brace([rw(record)|_]) :- !.
record_brace([K, rw(record)|Before]) :- atomish(K), \+ decl_head(Before), !.
record_brace([p(')')|Rest]) :- skip_group(Rest, 1, [rw(record)|Before]), \+ decl_head(Before).
atomish(name(_)). atomish(qname(_)). atomish(hole). atomish(rw('_')).
decl_head([]).
decl_head([K|_]) :- memberchk(K, [vsep, vopen, rw(pub)]).
skip_group([K|R], D, Out) :-
    (   closer(K) -> D1 is D+1, skip_group(R, D1, Out)
    ;   opener(K) -> D1 is D-1, ( D1 =:= 0 -> Out = R ; skip_group(R, D1, Out) )
    ;   skip_group(R, D, Out)
    ).

close_all([], _, []).
close_all([block(_, _)|S], L, [k(vclose, L, 0)|O]) :- close_all(S, L, O).
close_all([brk(_, _, BL, BC)|_], _, _) :- err(layout_error, BL, BC, 'this bracket is never closed').

%% ============================================================
%% The grammar of Appendix A, over token positions
%% ============================================================

:- dynamic t/4.            % t(Position, Kind, Line, Col)

parse(Mode, Toks, Result) :-
    retractall(t(_, _, _, _)),
    abolish_module_tables(antt_syntax),
    foldl([k(K, L, C), I0, I]>>(assertz(t(I0, K, L, C)), I is I0+1), Toks, 0, End),
    nb_setval(antt_far, 0),
    ( Mode == file -> Goal = file ; Goal = expr ),
    (   call(Goal, 0, End)
    ->  Result = ok
    ;   furthest(End, Pos), where(Pos, End, L, C), C1 is C+1, Result = refused(L, C1)
    ),
    abolish_module_tables(antt_syntax),
    retractall(t(_, _, _, _)).

% The furthest position that a terminal reached: an estimate of where reading stopped.
note(S) :- nb_getval(antt_far, F), ( S > F -> nb_setval(antt_far, S) ; true ).
furthest(_, Pos) :- nb_getval(antt_far, Pos).
where(Pos, End, L, C) :-
    (   Pos < End, t(Pos, K, L0, C0), \+ virtual(K) -> L = L0, C = C0
    ;   between(1, Pos, D), P is Pos - D, t(P, K, L0, C0), \+ virtual(K) -> L = L0, C = C0
    ;   L = 1, C = 0
    ).
virtual(vopen). virtual(vsep). virtual(vclose).

% Terminals.
tk(K, S0, S) :- t(S0, K, _, _), S is S0+1, note(S).
kw(W, S0, S) :- t(S0, K, _, _), ( K == rw(W) -> true ; K == p(W) -> true ; by_position(W), K == name(W) ), S is S0+1, note(S).
not_kw(W, S0, S0) :- \+ kw(W, S0, _).
by_position(W) :- memberchk(W, [pattern, instance, instances, syntax, '←', '*', '+', '⊔', '≥']).

vo --> tk(vopen).
vs --> tk(vsep).
vc --> tk(vclose).
name_(S0, S) :- t(S0, name(_), _, _), S is S0+1, note(S).
qname(S0, S) :- t(S0, qname(_), _, _), S is S0+1, note(S).
numeral(S0, S) :- t(S0, num(_, _), _, _), S is S0+1, note(S).
digits(S0, S) :- t(S0, num(_, true), _, _), S is S0+1.
num01(S0, S) :- t(S0, num(V, _), _, _), ( V =:= 0 ; V =:= 1 ), S is S0+1.
path --> qname.
path --> name_.

% The combinators take a DCG body; a variable body would go through phrase/3,
% which wants lists, so dcg_call/3 runs it over positions.
dcg_call((A, B), S0, S) :- !, dcg_call(A, S0, S1), dcg_call(B, S1, S).
dcg_call((A ; B), S0, S) :- !, ( dcg_call(A, S0, S) ; dcg_call(B, S0, S) ).
dcg_call([], S, S) :- !.
dcg_call(G, S0, S) :- call(G, S0, S).

opt(_, S, S).
opt(G, S0, S) :- dcg_call(G, S0, S).
star(_, S, S).
star(G, S0, S) :- dcg_call(G, S0, S1), S1 > S0, star(G, S1, S).
plus(G, S0, S) :- dcg_call(G, S0, S1), star(G, S1, S).
% A list with separators and an optional one after the last: G (Sep G)* Sep?
seplist(G, Sep, S0, S) :- dcg_call(G, S0, S1), star((Sep, G), S1, S2), opt(Sep, S2, S).

:- table file//0, file_items//0, decls//0, header//0, use//0, decl//0, local//0, sig//0,
         def//0, body//0, expr//0, expr_end//0, arrow_dom//0, begun//0, tail//0, items//0,
         closed//0, atom//0, paren//0, cof//0, level//0, latom//0, binder//0, coerce//0,
         let//0, do//0, stmt//0, lbind//0, bind//0, tuple//0, values//0, list//0, sys//0,
         cases//0, case//0, face//0, tubes//0, tube//0, head//0, cap//0, hole//0, line//0,
         tree//0, branch//0, listed//0, leaf//0, applied//0, passed//0, field//0, fields//0,
         data//0, record//0, fld//0, mutual//0, modanon//0, modnamed//0, open//0, lvls//0.

file --> vo, vc.
file --> vo, file_items, vc.
file_items --> header.
file_items --> header, vs, file_items.
file_items --> decls.
decls --> decl.
decls --> decl, vs, decls.

header --> use.
header --> opt(kw(pub)), kw(mod), name_.
header --> kw(module), ( lvls, star(binder) ; plus(binder) ).
header --> kw(mod), name_, opt(lvls), star(binder), kw(where), vo, vc.

use --> opt(kw(unfoldable)), opt(kw(pub)), use_body.
use_body --> kw(use), tree.
use_body --> kw(from), path, kw(use), ( kw('*'), opt((kw(as), name_)) ; listed ).
use_body --> applied.
applied --> kw(use), kw('('), passed, kw(')'), ( opt((kw(as), name_)) ; kw('.'), kw('{'), opt(seplist(branch, kw(','))), kw('}') ).
applied --> kw(use), passed, opt((kw(as), name_)).
applied --> kw(from), passed, kw(use), listed.
passed --> path, ( items ; kw('..') ).
listed --> [].
listed --> seplist(leaf, kw(',')).
leaf --> not_kw('*'), path, opt((kw(as), name_)).
leaf --> kw(syntax), name_, opt((kw(as), name_)).
tree --> path, opt((kw(as), name_)).
tree --> path, kw('.'), kw('{'), opt(seplist(branch, kw(','))), kw('}').
branch --> tree.
branch --> kw(syntax), name_, opt((kw(as), name_)).

marks --> opt(kw(unfoldable)), opt(kw(abbrev)), opt(kw(pub)).
marks --> kw(axiom), opt(kw(pub)).
pattern --> kw(pattern), opt(kw(unfoldable)), kw(abbrev).

decl --> local.
decl --> kw(instance), marks, sig.
decl --> ( marks ; pattern, opt(kw(pub)) ), ( sig ; name_, opt(items), body ).
decl --> opt(kw(pub)), ( data ; record ; ruleset ; bundle ).
decl --> ( opt(kw(unfoldable)), opt(kw(abbrev)) ; pattern ), mutual.
decl --> modanon.
decl --> opt(kw(pub)), modnamed.
decl --> kw(unfolding), plus(path).
decl --> use.

local --> fixity.
local --> opt(kw(instance)), sig.
local --> def.
local --> open.

fixity --> ( kw(infix) ; kw(infixl) ; kw(infixr) ), numeral, plus(name_).
sig --> name_, opt(lvls), kw(':'), expr.
lvls --> kw('{'), ( plus(( not_kw('≥'), name_ ; kw('('), least, kw(')') )) ; not_kw('≥'), least ), kw('}').
least --> name_, kw('≥'), level.
def --> ( not_kw(record), items ; values, opt(items) ), body.
body --> kw('='), expr, opt((kw(where), vo, local, star((vs, local)), vc)).
data --> kw(data), name_, opt(lvls), star(binder), kw(':'), expr, kw(where), vo, opt((con, star((vs, con)))), vc.
con --> plus(name_), kw(':'), expr.
con --> fixity.
record --> kw(record), name_, opt(lvls), star(binder), kw(':'), expr, kw(where), vo, opt((fld, star((vs, fld)))), vc.
fld --> opt(kw(pub)), ( typed ; kw(open), label, kw(use), ( kw('*') ; fields ; unbraced ) ).
fld --> fixity.
typed --> label, opt((kw(as), name_)), kw(':'), expr.
label --> name_.
label --> digits.
mutual --> kw(mutual), vo, decl, star((vs, decl)), vc.
modanon --> ( kw(module) ; kw(mod) ), kw('_'), opt(lvls), star(binder), kw(where), vo, opt(decls), vc.
modnamed --> kw(mod), name_, opt(lvls), ( star(binder) ; plus(( name_ ; kw('{'), not_kw('≥'), name_, kw('}') ; kw('⦃'), name_, kw('⦄') )) ),
    kw(where), vo, decls, vc.
open --> kw(open), expr, kw(use), ( fields ; unbraced ).
bundle --> kw(unfolding), name_, kw('='), ( path ; kw('('), seplist(path, kw(',')), kw(')') ).
ruleset --> ( kw(ruleset) ; kw(instances) ), name_, kw('='), atom.
fields --> kw('{'), seplist(field, kw(',')), kw('}').
field --> opened.
field --> label, kw('.'), ( field ; fields ).
unbraced --> not_kw('*'), field, star((kw(','), not_kw('*'), field)), opt(kw(',')).
opened --> label, opt((kw(as), name_)).

binder --> kw('('), plus(var), kw(':'), expr, kw(')').
binder --> kw('{'), plus(var), kw(':'), expr, kw('}').
binder --> kw('⦃'), plus(name_), kw(':'), expr, kw('⦄').
binder --> kw('['), cof, kw(']').
var --> name_.
var --> kw('_').

expr --> star(arrow_dom), expr_end.
arrow_dom --> ( plus(binder) ; plus(closed) ; begun ), kw('→').
expr_end --> tail.
expr_end --> items.
expr_end --> plus(closed), tail.
expr_end --> begun, opt(( tail ; coerce )).
begun --> plus(closed), plus((do, name_, star(closed))).

tail --> kw('λ'), plus(lbind), kw('.'), expr.
tail --> let, kw(in), expr.
tail --> kw(unfold), plus(path), kw(in), expr.
tail --> do.
let --> kw(let), ( opt(kw(instance)), name_ ; tuple ; values ), opt((kw(':'), expr)), kw('='), expr.
do --> kw(do), vo, star((stmt, ( vs ; kw(';') ))), expr, vc.
stmt --> bind, kw('←'), expr.
stmt --> let.
stmt --> expr.
lbind --> bind.
lbind --> kw('('), var, plus(var), kw(':'), expr, kw(')').
bind --> var.
bind --> kw('{'), name_, opt((kw('='), name_)), kw('}').
bind --> kw('⦃'), name_, opt((kw('='), name_)), kw('⦄').
bind --> kw('('), ( var ; tuple ; values ), kw(':'), expr, kw(')').
bind --> tuple.
bind --> values.

items --> plus(closed).
items --> star(closed), coerce.
coerce --> coe, ( tail ; coerce ).
coe --> ( kw(coe) ; kw(fcoe) ; kw(tcoe) ), atom, atom, line.

closed --> atom.
closed --> kw('{'), name_, kw('='), expr, kw('}').
closed --> kw('⦃'), name_, opt((kw('='), expr)), kw('⦄').
closed --> kw('{'), seplist(level, kw(',')), kw('}').
closed --> kw('×').
closed --> kw('('), plus(var), kw(':'), expr, kw(')'), kw('×').

atom --> path.
atom --> numeral.
atom --> tk(bignum).
atom --> tk(text).
atom --> kw('_').
atom --> hole.
atom --> paren.
atom --> kw('['), cof, kw(']').
atom --> list.
atom --> sys.
atom --> values.
atom --> kw(record), kw('{'), typed, star((kw(';'), typed)), opt(kw(';')), kw('}').
atom --> kw(record), ( path ; hole ; kw('_') ; paren ), anew.
atom --> kw('Type'), latom.
atom --> kw('𝕀').
atom --> kw('𝔽').
atom --> coe, atom.
atom --> kw(hcom), atom, atom, cap, tubes.
atom --> kw(com), atom, atom, line, cap, tubes.
atom --> kw(elim), opt(( ( head ; list ), opt((kw(as), plus(head))) )), cases.

head --> not_kw('['), atom.
cap --> head.
cap --> kw('['), cof, kw(']').
cap --> list.
hole --> tk(hole).
hole --> tk(holeopen), opt(expr), tk(holeclose).
paren --> ( kw('('), opt(kw('←')), expr, kw(')') ; tuple ), star(tk(proj)).
paren --> kw('('), cof, kw(')').
tuple --> kw('('), expr, plus((kw(','), expr)), opt(kw(',')), kw(')').
values --> kw(record), ( given ; rest ).
rest --> kw('{'), star((label, kw('='), expr, kw(';'))), kw('..'), opt(kw(';')), kw('}').
given --> kw('{'), opt((label, kw('='), expr, star((kw(';'), label, kw('='), expr)), opt(kw(';')))), kw('}').
anew --> kw('{'), opt((anew_label, kw('='), expr, star((kw(';'), anew_label, kw('='), expr)), opt(kw(';')))), kw('}').
anew_label --> label.
anew_label --> qname.
list --> kw('['), seplist(expr, kw(',')), kw(']').
line --> kw('('), var, kw('.'), expr, kw(')').
sys --> kw('['), opt((opt(kw('|')), face, star((kw('|'), face)))), kw(']').
face --> cof, kw('↦'), expr.
tubes --> kw('['), opt((opt(kw('|')), tube, star((kw('|'), tube)))), kw(']').
tube --> cof, kw('↦'), var, kw('.'), expr.
cases --> kw('['), opt((opt(kw('|')), case, star((kw('|'), case)))), kw(']').
case --> items, kw('↦'), expr.

cof --> cof, sign, cof.
cof --> sign, name_, kw('.'), cof.
cof --> dim, kw('='), dim.
cof --> kw('('), cof, kw(')').
cof --> name_.
dim --> num01.
dim --> name_.
sign --> name_.
sign --> qname.

level --> latom.
level --> level, kw('+'), numeral.
level --> level, kw('⊔'), level.
latom --> numeral.
latom --> not_kw('+'), not_kw('⊔'), name_.
latom --> kw('_').
latom --> tk(levelblank).
latom --> kw('('), level, kw(')').
