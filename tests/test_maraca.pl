:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
%
% Tests for maraca_syntax. Run from the repository root:
%   swipl -g run_tests -t halt tests/test_maraca.pl
%
% The cases in rattle_body/1, rattle_file/1 and their refused twins are taken
% from the tests of Rattle's own parser, at the pinned commit, in
% rattle/compiler/syntax/tests/src/{expressions,errors,items}.rt
% (Copyright 2026 Anthropic PBC, Apache-2.0). A case there that checks a tree
% is used here only for whether it parses.

:- use_module('../prolog/maraca_syntax').
:- use_module(library(plunit)).
:- use_module(library(filesex)).

fixture_dir(Sub, Dir) :-
    source_file(fixture_dir(_, _), Here),
    file_directory_name(Here, TestDir),
    atomic_list_concat([TestDir, '/fixtures/', Sub], Dir).

fixtures(Sub, Files) :-
    fixture_dir(Sub, Dir),
    findall(F, directory_member(Dir, F, [extensions([rt]), recursive(true)]), Files0),
    msort(Files0, Files).

%% ------------------------------------------------------------
%% What UnifyWeaver's Rattle target emits
%% ------------------------------------------------------------

:- begin_tests(unifyweaver_output).

test(accepted, [forall((fixtures('accept/unifyweaver', Fs), member(F, Fs)))]) :-
    rt_check_file(F, R),
    assertion(R == ok).

test(refused, [forall((fixtures('reject/unifyweaver', Fs), member(F, Fs)))]) :-
    rt_check_file(F, R),
    assertion(R \== ok).

% Where each broken copy of test_sum.rt is refused. Line 1 is the note on
% what was broken, so the generated file's lines are one lower here.
where('missing_semicolon.rt', refused(14, 5)).
where('contract_word_name.rt', refused(9, 8)).
where('ghost_use_no_semicolon.rt', refused(8, 1)).
where('unclosed_contract.rt', refused(11, 13)).
where('contract_two_lines.rt', refused(11, 13)).
where('unicode_in_code.rt', refused(15, 13)).
where('chained_comparison.rt', refused(15, 26)).
where('missing_in.rt', refused(14, 15)).
where('direction_override.rt', forbidden_character(3, 26)).

test(positions, [forall(where(Name, Expected))]) :-
    fixture_dir('reject/unifyweaver', Dir),
    atomic_list_concat([Dir, '/', Name], F),
    rt_check_file(F, R),
    assertion(R == Expected).

:- end_tests(unifyweaver_output).

%% ------------------------------------------------------------
%% Rattle's own files
%% ------------------------------------------------------------

:- begin_tests(rattle_files).

test(accepted, [forall((fixtures('accept/rattle', Fs), member(F, Fs)))]) :-
    rt_check_file(F, R),
    assertion(R == ok).

% Rattle reports its first error at the same place.
rattle_error('syntax.rt', refused(6, 18)).
rattle_error('contract_words.rt', refused(9, 9)).
rattle_error('unread_text.rt', refused(7, 37)).
rattle_error('erased_control.rt', forbidden_character(4, 30)).
% Rattle reports this one at 8:1, where it sees that the body ended early.
rattle_error('swallowed.rt', refused(6, 35)).

test(refused, [forall(rattle_error(Name, Expected))]) :-
    fixture_dir('reject/rattle', Dir),
    atomic_list_concat([Dir, '/', Name], F),
    rt_check_file(F, R),
    assertion(R == Expected).

:- end_tests(rattle_files).

%% ------------------------------------------------------------
%% Cases from the tests of Rattle's parser
%% ------------------------------------------------------------

% Expressions that parse, each as the body "{ E }" (expressions.rt).
rattle_expr("a = b += c..d").
rattle_expr("a..=b || c").
rattle_expr("..a").
rattle_expr("a || b && c").
rattle_expr("a && b == c").
rattle_expr("a < b | c").
rattle_expr("a | b ^ c").
rattle_expr("a ^ b & c").
rattle_expr("a & b >> c").
rattle_expr("a << b - c").
rattle_expr("a + b % c").
rattle_expr("a - b - c").
rattle_expr("a * b as u8").
rattle_expr("-a as *const Vec<Vec<u8>>").
rattle_expr("!a.b?").
rattle_expr("(a + b) * c").
rattle_expr("(let A(a) = b == c && d)").
rattle_expr("&&a").
rattle_expr("a.0.1").
rattle_expr("1..2").
rattle_expr("1.5e-3-1").
rattle_expr("1usize-1").
rattle_expr("0x1e-1").
rattle_expr("|| a || b").
rattle_expr("&raw const a").
rattle_expr("&raw").
rattle_expr("&pin mut a").
rattle_expr("*pin.a").
rattle_expr("<A as B<C>>::f::<u8>(a, b,)").
rattle_expr("a.b.f::<u8>()").
rattle_expr("a[b..]").
rattle_expr("a.await?").
rattle_expr("S { a, b: 1, ..c }").
rattle_expr("(a,)").
rattle_expr("[a; 2]").
rattle_expr("move |a: u8, &b| -> u8 ensures { x } { a }").
rattle_expr("prove! { x' ≡ b'}' } *a = 1").
rattle_expr("prove! { b'\\\"' ≡ b'{' } *a = 1").
rattle_expr("prove! {b'} *a = 1").
rattle_expr("prove! {\n b' -- }\n } *a = 1").
rattle_expr("prove! {\n b'\\ -- }\n } *a = 1").
rattle_expr("prove! {\n (b')-- }\n } *a = 1").
rattle_expr("prove! {\n b'\"'x {- \" -- -} }\n } *a = 1").
rattle_expr("prove! {\n x.b'\"' {- \" -- -} }\n } *a = 1").
rattle_expr("prove! {\n ..-- }\n } *a = 1").
rattle_expr("if a == b { c } else if d {} - 1").
rattle_expr("unsafe { a }.f()").
rattle_expr("match a { A => {} (b, c) if d => e }").
rattle_expr("'a: while f(S {}) {}").
rattle_expr("for a in b.. {}").
rattle_expr("async move { a }").
rattle_expr("async move |a| b").
rattle_expr("async || { a }").
rattle_expr("do { a } finally { b }").
rattle_expr("break 'a b").

% Whole bodies that parse (errors.rt, items.rt).
rattle_body("{ a /*b // */ + /*/ /**/ */ c }").
rattle_body("{ #[allow(a)] #[clippy::b] let x = S { #[warn(c)] y: #[inline] |#[deny(d)] z| z }; }").
rattle_body(Body) :- rattle_body_item(Item), format(string(Body), "{ ~w{} }", [Item]).

% Items in a body, which end where they would in a file (items.rt).
rattle_body_item("use a::{b, c};").
rattle_body_item("const A: S = if b { S { c } } else { d };").
rattle_body_item("#[derive(Clone)] pub(crate) struct S([u8; 2]);").
rattle_body_item("struct spec {}").
rattle_body_item("const fn f<const N: usize>() -> A<{ N }, { 1 }> where T: B, {}").
rattle_body_item("unsafe fn f() requires { a } total_if { b } ensures c { d } {}").
rattle_body_item("impl<const N: usize> A for *const B {}").
rattle_body_item("macro_rules! spec {}").
rattle_body_item("impl<T> always {}").
rattle_body_item("impl A<fn()> for canceled {}").
rattle_body_item("fn f() -> &'a mut a::spec {}").
rattle_body_item("fn f() -> &'a spec {}").
rattle_body_item("fn f() -> spec spec { a } {}").
rattle_body_item("extern \"C\" fn f() -> ! where T: 'a spec { a } {}").

% Bodies that Rattle refuses, with where (errors.rt, items.rt). Where the
% test names no place, the place is left unbound.
rattle_bad_body("{ a b }", refused(1, 5)).
rattle_bad_body("{ f(a b) }", refused(1, 7)).
rattle_bad_body("{} // }", _).
rattle_bad_body("{ let S { a @ 1 } }", refused(1, 13)).
rattle_bad_body("{ a..b..c }", refused(1, 7)).
rattle_bad_body("{ m! a }", refused(1, 6)).
rattle_bad_body("{ &pin a }", refused(1, 4)).
rattle_bad_body("{ const A: u8 = 1 }", refused(1, 3)).
rattle_bad_body("{ a + }", refused(1, 7)).
rattle_bad_body("{ let + }", refused(1, 7)).
rattle_bad_body("{ a as 1 }", refused(1, 8)).
rattle_bad_body("{ a < b == c }", refused(1, 9)).
rattle_bad_body("{ a ≤ b }", refused(1, 5)).
rattle_bad_body("{ a ≤é b }", refused(1, 5)).
rattle_bad_body("{ a /* /* */ }", refused(1, 5)).
rattle_bad_body("{ yield }", refused(1, 3)).
rattle_bad_body("{ match x { #[cfg(a)] _ => {} } }", _).
rattle_bad_body("{ S { #[inline] y } }", _).
rattle_bad_body("{ f(# |x| x) }", _).
rattle_bad_body("{ S { #[clippy::a(kr\"a\")] y } }", _).
rattle_bad_body("{ S { #[clippy::a(r#r\"a\")] y } }", _).
rattle_bad_body("{ S { #[allow::a] y } }", _).
rattle_bad_body("{ S { #[allow(a), total] y } }", _).
rattle_bad_body("{ S { #[clippy::prelude::v1::test] y } }", _).

% Files that parse (items.rt).
rattle_file("#![a] use b::{c as _, d::*};").
rattle_file("pub(crate) const unsafe fn f(&'a mut self) { b'}' }").
rattle_file("fn f<#[a] T: ?B>() where T: C, spec { // };").
rattle_file("struct A(pub (u8, u8)); struct B { pin a: A, ghost b: { x } } struct C<T>(T) where T: D;").
rattle_file("enum A { B = 1, C(u8), D { a: u8 } }").
rattle_file("trait A: B { ghost c: { x }; }").
rattle_file("impl<T> !A for *mut T { type B = u8; }").
rattle_file("type A<'a>: B where T: 'a; type C<T> where T: D = E<F<'_> = T> where T: G;").
rattle_file("const A: u8 = 1; static mut B: u8 = 2; mod c;").
rattle_file("unsafe extern \"C\" { safe fn f(a: u8) ensures { x }; }").
rattle_file("pub safe fn a(); safe static B: u8; unsafe fn safe(); safe!();").
rattle_file("asm fn a() -> u8 for \"x\" { body } { 1 } fn asm() {} asm!();").
rattle_file("#[unsafe(no_mangle)] #[unsafe(export_name = \"g\")] fn f() {}").
rattle_file("type F = fn(a: u8, _: u8);").
rattle_file("mod a;\t// ≤\r\n").
rattle_file(File) :- rattle_clause(C), format(string(File), "fn f() ensures {~w};", [C]).

% A clause ends where AnTT ends it (items.rt).
rattle_clause("\n a {- 6\" -} -- \" }} requires { False\n").
rattle_clause(" P a--b ").
rattle_clause(" P {- a -- b {- } -} -} ").
rattle_clause("\n P (--}\n) ").
rattle_clause(" \"}\\\"\" b'}' b'\\'' x' «}» ").
rattle_clause(" a // b ").
rattle_clause("\n  do a\n     b\n").
rattle_clause("\r\n  a\r\n").

% Files that Rattle refuses (items.rt). Each body counts: a file is valid
% only if all its bodies parse.
rattle_bad_file("extern \"C\" { fn f(a: u8, ...); }").
rattle_bad_file("extern \"C\" { fn f(a: u8, rest: ...); }").
rattle_bad_file("impl A fn f() {}").
rattle_bad_file("mod a { mod b {").
rattle_bad_file("fn f() { + } mod a;").
rattle_bad_file("#[a] pub fn f(a b) {} mod a;").
rattle_bad_file("fn f() { if a { } mod a;").
rattle_bad_file("} mod a;").
rattle_bad_file("impl A { fn () {} } mod a;").
rattle_bad_file("fn f() // note\r ensures { x }\n {}").
rattle_bad_file("mod a; // a comment that is longer than one vector: \x202e\").
rattle_bad_file("fn f() ensures { do a\n b };").
rattle_bad_file("type T = (a: u8,);").
rattle_bad_file("fn f(a: [u8; 4], b: impl X, c d) {} struct S;").

:- begin_tests(rattle_parser_cases).

test(expression, [forall(rattle_expr(E))]) :-
    format(string(B), "{ ~w }", [E]),
    rt_check_body(B, R),
    assertion(R == ok).

test(body, [forall(rattle_body(B))]) :-
    rt_check_body(B, R),
    assertion(R == ok).

test(refused_body, [forall(rattle_bad_body(B, Where))]) :-
    rt_check_body(B, R),
    assertion(R \== ok),
    assertion(R = Where).

test(file, [forall(rattle_file(F))]) :-
    rt_check_text(F, R),
    assertion(R == ok).

test(refused_file, [forall(rattle_bad_file(F))]) :-
    rt_check_text(F, R),
    assertion(R \== ok).

test(pin) :-
    grammar_pin(P),
    assertion(atom_length(P, 40)).

:- end_tests(rattle_parser_cases).
