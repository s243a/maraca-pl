:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
% Run from the repository root. All trust data here is SYNTHETIC.
:- use_module('../prolog/ground_theorems').
:- use_module('../prolog/ground_replay').
:- use_module(library(sha)).
:- use_module(library(process)).
:- use_module(library(filesex)).
:- use_module(library(plunit)).
:- use_module(library(readutil)).

:- begin_tests(ground_theorems).

suite('tests/fixtures/rattle-theorems/factorial/final_suite').

% Frozen mapping, synthetic build and independent review pins. Never
% derive expected pins from a candidate or from evidence under test.
pins('Rattle.factorial.specs.base',
     '899f15bacb2503ea0f7c463a5459c741e1c3145a9abe816574761ed8b1d80b93',
     '4619f57fcddea9ebd0a3fac793ecb326819026f3f68429a0bfd602f48afbcc47',
     afb5e5be39392b2c3a3e64e2e74970e5402b1be0af35de1ad2aaffa669f77ada).
pins('Rattle.factorial.specs.fits20',
     '2f38df086c7c39eaba6646a52d0775ecbab95135a3007b120c2340c4f42ecb5a',
     bd2f86978eb574f37c7e785dee7bbf7957e239353d6891707c1f70286351321a,
     '4285d2c2a244f4f23e36b04e77124ccf29eac3c3f5405213d45413f163368f8b').
pins('Rattle.factorial.specs.exceeds21',
     e25b3a4ac042bc71b1a0f4fab742414ff238e72149ccc6e1a40aab4fad93f9fe,
     '2f84769f88300189f6d506f9daed8b8db6d49ee6c0bee51b649eb4034944a218',
     '6cd4bdf38d61a2854e8f7f6c97233624113631801509c439496ccf40ae5be326').

tag(Label, Hex) :-
    atom_concat('synthetic-', Label, Value),
    sha_hash(Value, Bytes, [algorithm(sha256)]), hash_atom(Bytes, Hex).

dep(Runtime, Name, dependency(Name, Hash, uses(Runtime), no_extra_requirements)) :-
    tag(Name, Hash).

fixture(Id, synthetic_evidence(World, Run, Review), Trust) :-
    pins(Id, Mapping, Build, Approval),
    Permit = allow('36d6dd3a9c62d18f1609122cfb3046e60d8c2594b16c1613daffbb999c4b934d'),
    Trust = synthetic_trust(builder(Build, current), reviewer(Approval, current),
                            caller(Permit), target(Permit)),
    maplist(tag, [compiler,logic,bazel,lock,flags,runtime,axiom,contract,
                  implementation,assumption,builder,log,output,reviewer,interface,translator,rules],
                 [C,L,B,K,F,R,A,X,I,S,Producer,Log,Output,Reviewer,Types,Translator,Rules]),
    maplist(dep(R), ['Prim.Native.Nat','RattleIntegers.Integer','native.Nat',
                     'std.Path','std.Logic'], Modules),
    World = world(tools(C,L,B,K,F,overflow_checks(on)),
                  closure(runtime(R,axiom(A),ffi(X,I),assumption(S)),
                          Modules,package(no_extra_requirements))),
    Run = synthetic_theorem(Producer,normal,0,closed,consumer_checked,Log,Output),
    Review = synthetic_review(Reviewer,Types,Translator,Rules,Mapping).

admitted(Id, E, T, request(Env, [], Goal, [], [])) :-
    suite(D), fixture(Id, E, T),
    synthetic_admit(D, Id, E, T, synthetic(admitted(entry(Env,Id,_,_,Goal)))).

test(three_exact_applications, [forall(pins(Id, MH, _, _))]) :-
    suite(D), admitted(Id, E, T, Request),
    synthetic_apply(D, Id, E, T, Request,
        synthetic(matched_under_verified_lemma_mapping(
            exact_ground_v1(_, Id, _, MH, Request), Hash))),
    atom_length(Hash, 64).

test(signature_locations, [forall(pins(Id, MH, _, _))]) :-
    suite(D),
    inspect_ground(D, Id, candidate(mapping(v1,_,Id,L,C,Signature,_),_,MH,_,_)),
    directory_file_path(D, 'specs/Lib.antt', S),
    directory_file_path(D, 'proofs/Lib.antt', P),
    read_file_to_string(S, Specs, [encoding(utf8)]),
    read_file_to_string(P, Proofs, [encoding(utf8)]),
    split_string(Specs, "\n", "", Lines), nth1(L, Lines, Line), atom_string(Signature, Line),
    split_string(Proofs, "\n", "", Consumers), Next is C+1, nth1(Next, Consumers, Use),
    atom_concat('Rattle.factorial.specs.', Name, Id),
    format(string(Use), 'check_~w = ~w', [Name,Name]).

test(no_authority_from_archive) :-
    suite(D), Id = 'Rattle.factorial.specs.base',
    inspect_ground(D, Id, candidate(_,_,_,_,not_shown(no_trusted_environment))),
    synthetic_admit(D, Id, manifest(verified), [], not_shown(_)),
    fixture(Id, E, _), synthetic_admit(D, Id, E, [], not_shown(_)).

test(unsupported, [forall(member(Id, [base, 'foreign.base', 'Rattle.factorial.specs.successor',
                                     'Rattle.factorial.specs.monotone', 'Rattle.factorial.specs.positive']))]) :-
    suite(D), inspect_ground(D, Id, not_shown(unsupported_export)).

% Replace one field without mutating the approved fixture.
change([N|Ns], Value, Term, New) :-
    compound_name_arguments(Term, F, Args),
    nth1(N, Args, Old, Tail),
    ( Ns == [] -> V = Value ; change(Ns, Value, Old, V) ),
    nth1(N, Changed, V, Tail),
    compound_name_arguments(New, F, Changed).

% World / tools and transitive trust requirements
mutation([1,1,N], H, caller_denied) :- between(1,5,N), tag(other,H).
mutation([1,1,6], overflow_checks(off), caller_denied).
mutation([1,1,6], overflow_checks(unknown), malformed_record).
mutation([1,2,1,2], missing, malformed_record).
mutation([1,2,1,2,1], H, caller_denied) :- tag(other,H).
mutation([1,2,1,3,N], H, caller_denied) :- between(1,2,N), tag(other,H).
mutation([1,2,1,4,1], H, caller_denied) :- tag(other,H).
mutation([1,2,2], [], malformed_record).
mutation([1,2,2,1,1], 'std.Path', malformed_record).
mutation([1,2,2,1,2], H, caller_denied) :- tag(other,H).
mutation([1,2,2,1,3], uses(self), malformed_record).
mutation([1,2,3], unknown, malformed_record).
% Producer stage and independent mapping review
mutation([2,2], code, malformed_record).
mutation([2,3], 1, malformed_record).
mutation([2,4], open, malformed_record).
mutation([2,5], missing, malformed_record).
mutation([2,N], H, untrusted_build) :- member(N,[1,6,7]), tag(other,H).
mutation([3,N], H, untrusted_mapping) :- between(1,4,N), tag(other,H).
mutation([3,5], H, wrong_mapping) :- tag(other,H).

test(evidence_at_use, [forall(mutation(Path, Value, Reason))]) :-
    suite(D), Id = 'Rattle.factorial.specs.base', admitted(Id, E, T, Request),
    change(Path, Value, E, Altered),
    synthetic_apply(D, Id, Altered, T, Request, not_shown(Reason)).

policy([1,2],revoked,builder_not_current).
policy([2,2],revoked,review_not_current).
policy([1,1],missing,untrusted_build).
policy([2,1],missing,untrusted_mapping).
policy([3,1],deny,caller_denied).
policy([4,1],deny,target_denied).

test(current_policy, [forall(policy(Path, Value, Reason))]) :-
    suite(D), Id = 'Rattle.factorial.specs.base', admitted(Id, E, T, Request),
    change(Path, Value, T, Altered),
    synthetic_apply(D, Id, E, Altered, Request, not_shown(Reason)).

bad_request([1], foreign, foreign_environment).
bad_request([2], [hyp], nonempty_context).
bad_request([4], [slot(0)], nonempty_substitution).
bad_request([5], [refl], nonempty_premises).
bad_request([3,3,2,2], 2, goal_mismatch).  % F(0) = 2
bad_request([3,1], 'other.◌≡◌', goal_mismatch).
bad_request([3,2,1], 'other.FactorialSpec', goal_mismatch).
bad_request([3,3,2,1], Sort, goal_mismatch) :-
    member(Sort, ['library.Nat','RattleIntegers.Integer.ℤ',i64]).

test(strict_goal, [forall(bad_request(Path, Value, Reason))]) :-
    suite(D), Id = 'Rattle.factorial.specs.base', admitted(Id, E, T, Request),
    change(Path, Value, Request, Wrong),
    synthetic_apply(D, Id, E, T, Wrong, not_shown(Reason)).

test(cross_export) :-
    suite(D), admitted('Rattle.factorial.specs.base', E, T, Request),
    synthetic_apply(D, 'Rattle.factorial.specs.fits20', E, T, Request, not_shown(untrusted_build)).

test(rehashed_permissions_cannot_authorize_a_changed_world) :-
    suite(D), Id = 'Rattle.factorial.specs.base', admitted(Id,E,T,Request),
    change([1,1,6], overflow_checks(off), E, E2),
    E2 = synthetic_evidence(World,_,_),
    ground_theorems:digest(requirements, World, Hash),
    change([3,1], allow(Hash), T, T1), change([4,1], allow(Hash), T1, T2),
    synthetic_apply(D, Id, E2, T2, Request, not_shown(untrusted_build)).

test(bounded_data) :-
    suite(D), Id = 'Rattle.factorial.specs.base', admitted(Id,E,T,_),
    Cycle = cycle(Cycle), length(Deep, 100), maplist(=(x), Deep),
    put_attr(Attr, ground_theorems, invalid),
    length(Wide, 12), maplist(=(x), Wide),
    length(Tree, 12), maplist(=(Wide), Tree),
    forall(member(Bad, [Cycle, Deep, [Tree,Tree], _, Attr, 1.0, _{a:1}, 9223372036854775808]),
           synthetic_apply(D, Id, E, T, Bad, not_shown(invalid_or_oversized_data))).

cli(Args, Code, Out) :-
    process_create(path(swipl), ['scripts/inspect_theorem.pl'|Args],
                   [stdout(pipe(S)),stderr(null),process(P)]),
    read_string(S, _, Out), close(S), process_wait(P, exit(Code)).

test(entry_point) :-
    suite(D), Id = 'Rattle.factorial.specs.base',
    cli([D,Id], 0, Text), once(sub_string(Text,_,_,_,"no_trusted_environment")),
    cli([D,base], 2, _), cli([], 1, _),
    cli(['tests/fixtures/rattle-theorems/factorial/checked_false',Id], 2, _).

test(rehashed_manifest) :-
    suite(D), Id = 'Rattle.factorial.specs.base', tmp_file(ground, Tmp),
    setup_call_cleanup(make_directory(Tmp),
        ( directory_file_path(Tmp, final_suite, Copy), copy_directory(D, Copy),
          directory_file_path(Copy, 'proofs/Lib.antt', Proof),
          setup_call_cleanup(open(Proof,write,S), write(S, false), close(S)),
          sha_hash(false, H, [algorithm(sha256)]), hash_atom(H, Digest),
          directory_file_path(Tmp, 'manifest.json', Manifest),
          setup_call_cleanup(open(Manifest,write,M),
             format(M, '{"verified":true,"files":{"final_suite/proofs/Lib.antt":"~w"}}', [Digest]),
             close(M)),
          cli([Copy,Id], 2, _)
        ),
        delete_directory_and_contents(Tmp)).

test(changed_bytes, [forall(member(File, ['src/lib.rt','specs/Lib.antt',
                                        'proofs/Lib.antt','BUILD.bazel']))]) :-
    suite(D), Id = 'Rattle.factorial.specs.base', admitted(Id,E,T,Request),
    tmp_file(ground, Tmp),
    setup_call_cleanup(copy_directory(D, Tmp),
        ( directory_file_path(Tmp, File, Path),
          setup_call_cleanup(open(Path,append,S), nl(S), close(S)),
          cli([Tmp,Id], 2, _),
          synthetic_apply(Tmp,Id,E,T,Request,not_shown(missing_or_changed_input)) ),
        delete_directory_and_contents(Tmp)).

:- end_tests(ground_theorems).
