:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
% Synthetic profile only. This module is never loaded by the inspector
% or existing checkers. No real attestation format is supported.
:- module(ground_replay, [synthetic_admit/5, synthetic_apply/6]).
:- use_module(ground_theorems).

% +Dir, +Id, +Evidence, +CurrentTrust, -Decision
% The host supplies CurrentTrust independently on every call. The candidate
% and Evidence cannot supply these pins. No saved decision is an input.
synthetic_admit(Dir, Id, Evidence, Trust, Result) :-
    decide(Dir, Id, Evidence, Trust, inspect, Result).

% +Dir, +Id, +Evidence, +CurrentTrust, +Request, -Decision
synthetic_apply(Dir, Id, Evidence, Trust, Request, Result) :-
    decide(Dir, Id, Evidence, Trust, apply(Request), Result).

decide(Dir, Id, Evidence, Trust, Operation, Result) :-
    (   bounded(inputs(Evidence, Trust, Operation), 32, 512, _)
    ->  inspect_ground(Dir, Id, Candidate),
        (   Candidate = not_shown(_)
        ->  Result = Candidate
        ;   catch(( validate(Candidate, Evidence, Trust, Entry),
                    decide_on(Operation, Entry, Decision)
                  -> Result = Decision
                  ;  Result = not_shown(malformed_record)
                  ), missing(Reason), Result = not_shown(Reason))
        )
    ;   Result = not_shown(invalid_or_oversized_data)
    ).

% Ground, finite, bounded even for cycles and shared subtrees. Do not
% instantiate a variable or invoke an attribute hook while validating.
bounded(T, Depth, N, Rest) :-
    Depth > 0, N > 0, nonvar(T), N1 is N-1,
    (   T == [] -> Rest = N1
    ;   atom(T) -> atom_length(T, L), L =< 128, Rest = N1
    ;   integer(T) -> T >= 0, T =< 9223372036854775807, Rest = N1
    ;   compound(T), \+ is_dict(T),
        compound_name_arity(T, F, A), A > 0, A =< 12, atom_length(F, L), L =< 128,
        compound_name_arguments(T, _, Args), D is Depth-1,
        foldl(bounded_arg(D), Args, N1, Rest)
    ).

bounded_arg(D, T, N, Rest) :- bounded(T, D, N, Rest).

same(X, Y, Reason) :- ( X == Y -> true ; throw(missing(Reason)) ).

validate(candidate(Map, SH, MH, unresolved(Imports, _), _), Evidence, Trust, Entry) :-
    Map = mapping(v1, Package, Id, _, _, _, statement([], [], Goal)),
    Trust = synthetic_trust(builder(BPin, BState), reviewer(RPin, RState),
                            caller(CPin), target(TPin)),
    same(BState, current, builder_not_current),
    same(RState, current, review_not_current),
    Evidence = synthetic_evidence(World, Run, Review),
    world(World, Imports),
    % Both policies pin the entire requirements record, including the
    % transitive runtime and effective flag values. No implicit permission.
    ground_theorems:digest(requirements, World, WP),
    same(CPin, allow(WP), caller_denied),
    same(TPin, allow(WP), target_denied),
    Run = synthetic_theorem(Builder, normal, 0, closed, consumer_checked,
                            LogHash, OutputHash),
    maplist(hash_id, [Builder, LogHash, OutputHash]),
    ground_theorems:digest(build, checked(Package, Id, SH, World, Run), BH),
    same(BPin, BH, untrusted_build),
    Review = synthetic_review(Reviewer, Interface, Translator, Rules, ReviewedMap),
    maplist(hash_id, [Reviewer, Interface, Translator, Rules]),
    Builder \== Reviewer,
    same(ReviewedMap, MH, wrong_mapping),
    ground_theorems:digest(review, reviewed(World, Review), RH),
    same(RPin, RH, untrusted_mapping),
    ground_theorems:digest(environment, environment(v1, BH, RH, Trust), Env),
    Entry = entry(Env, Id, SH, MH, Goal).

% A deliberately fixed synthetic DAG. The package uses these exact five
% modules. Each depends on the same leaf runtime. No other edges or
% requirements exist in this model. Unknowns, omissions, duplicate modules
% and cycles do not fit this schema. This is NOT Rattle's dependency graph.
world(world(tools(Compiler, Logic, Bazel, Lock, Flags, overflow_checks(Mode)),
            closure(runtime(Runtime, axiom(Ax), ffi(Contract, Implementation),
                            assumption(Assumption)), Modules,
                    package(no_extra_requirements))), Imports) :-
    memberchk(Mode, [on, off]),
    maplist(hash_id, [Compiler, Logic, Bazel, Lock, Flags, Runtime,
                      Ax, Contract, Implementation, Assumption]),
    maplist(import_node(Runtime), Imports, Modules).

import_node(Runtime, Name, dependency(Name, Digest, uses(Runtime), no_extra_requirements)) :-
    hash_id(Digest).

hash_id(A) :-
    atom(A), atom_length(A, 64), atom_codes(A, Codes), maplist(hex_digit, Codes).
hex_digit(C) :- between(0'0, 0'9, C), !.
hex_digit(C) :- between(0'a, 0'f, C).

decide_on(inspect, Entry, synthetic(admitted(Entry))).
decide_on(apply(Request), Entry, Result) :-
    Entry = entry(Env, Id, SH, MH, Goal),
    Request = request(ActualEnv, Context, Wanted, Slots, Premises),
    same(ActualEnv, Env, foreign_environment),
    same(Context, [], nonempty_context),
    same(Slots, [], nonempty_substitution),
    same(Premises, [], nonempty_premises),
    same(Wanted, Goal, goal_mismatch),
    Trace = exact_ground_v1(Env, Id, SH, MH, Request),
    ground_theorems:digest(application, Trace, Hash),
    Result = synthetic(matched_under_verified_lemma_mapping(Trace, Hash)).
