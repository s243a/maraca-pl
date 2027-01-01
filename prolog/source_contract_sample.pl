:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
% Explicit finite bridge to UnifyWeaver's shared source-contract pilot.
% No default import, theorem admission or target compiler integration.
:- module(source_contract_sample, [sample_shared_contract/7]).
:- use_module(library(sha), [sha_hash/3, hash_atom/2]).
:- use_module(library(utf8), [utf8_codes//1]).
:- use_module(contract_search, [rt_function/2, run_function/4, eval_contract/5]).

% Exact shared canonical fixtures at UnifyWeaver a42f6b8e. The source
% validator accepts other alpha-equivalent spellings, but this v1 bridge
% deliberately refuses them, even with a freshly rebound metadata digest.
shared_pin(source, c83a5ddfabf11516977020fc2902ceda85182bf6378920388cc2090d845d583b).
shared_pin(metadata, dfb23ec2f23854085db4a515bb82d7cfb9aa993cc4d9ac4049333cc2824c43c4).
shared_pin(target, '962eea9c6096166d0be231db841b0ae0a163514b4e873aa56b9779c8a18f2573').

% require/2 executes only fixed internal goals, never supplied syntax.
require(Goal, Reason) :-
    ( once(Goal) -> true ; throw(refused(Reason)) ).
fresh_plain(Var) :- var(Var), \+ attvar(Var).

%% sample_shared_contract(+Module, +PI, +SourceBytes, +MetadataBytes,
%%                        +TargetBytes, +Args, -Report)
% Source and metadata are inert bytes, not programs loaded by this module.
% The only accepted target is the byte-pinned hand-written fixture. Neither
% a client-supplied candidate record nor a claimed theorem is authority.
% Args describes [ground Nat, fresh plain output]; the slot stays unbound.
% The finite interpreter result is not evidence of source/target equivalence,
% native machine behavior, general termination or theorem admission.
sample_shared_contract(Module, PI, Source, Metadata, Target, Args, Report) :-
    require(fresh_plain(Report), output_must_be_fresh_plain),
    require(Module == sum_to_pilot, unsupported_logical_module),
    require(PI == sum_to/2, unsupported_predicate),
    require((nonvar(Args), Args = [N|Tail], nonvar(Tail),
             Tail = [Slot|End], End == []), unsupported_call_arity),
    require((integer(N), N >= 0), unsupported_call_input),
    require((fresh_plain(Slot), Slot \== Report), unsupported_call_output),
    require(N =< 256, model_sample_budget),
    pin_bytes(source, Source, SH),
    pin_bytes(metadata, Metadata, MH),
    pin_bytes(target, Target, TH),
    require(phrase(utf8_codes(Codes), Target), target_utf8_decode_failed),
    string_codes(Text, Codes),
    catch((require(rt_function(Text, Fn), target_parse_failed),
           sample_function(Fn, N, Model, V)),
          rattle_fragment(Why), throw(refused(target_fragment(Why)))),
    Report = maraca_contract_sample(v1,
        source(logical_module(Module), PI, sha256(SH)),
        metadata_hash(sha256(MH)), target_hash(sha256(TH)),
        input(N), model_output(Model), interpreter_output(V),
        proposition_holds(true), evidence(finite_interpreter_only),
        status(source_proof(not_proved), lowering_proof(not_proved),
               target_safety(not_checked), admission(not_admitted))).

pin_bytes(Kind, Bytes, Hash) :-
    bounded_bytes(Kind, Bytes, 16384),
    sha_hash(Bytes, Digest, [algorithm(sha256), encoding(octet)]),
    hash_atom(Digest, Hash),
    shared_pin(Kind, Expected),
    require(Hash == Expected, pinned_bytes_mismatch(Kind)).

% Never walk more than the budget, nor bind an open or attributed tail.
% Only flat octet cells reach hashing (ASCII for the shared inputs); cyclic
% byte lists exhaust budget. Target UTF-8 is decoded only after its exact pin.
bounded_bytes(Kind, Bytes, Remaining) :-
    ( Bytes == [] -> true
    ; require(Remaining > 0, bytes_too_large_or_cyclic(Kind)),
      require((nonvar(Bytes), Bytes = [B|Tail], integer(B)),
              bytes_must_be_ground_list(Kind)),
      require(text_byte(Kind, B),
              unsupported_text_byte(Kind)),
      Next is Remaining - 1,
      bounded_bytes(Kind, Tail, Next)
    ).

text_byte(target, B) :- !, B >= 0, B =< 255.
text_byte(_, B) :- B == 9 ; B == 10 ; B == 13 ; B >= 32, B =< 126.

% Non-exported sampling mechanics. The exported API reaches this only
% after the exact byte pins above. Prolog modules are not a security
% boundary; the tests deliberately qualify this predicate to mutate Fn.
sample_function(Fn, N, Model, V) :-
    require(eval_contract([], Fn, [N], requires, Req), target_requires_failed),
    require(Req == true, target_requires_failed),
    require(run_function(Fn, [N], [], Outcome), target_did_not_return),
    require(Outcome = returned(V), target_did_not_return),
    require((integer(V), V >= 0), target_output_not_nat),
    sum_model(N, Model),
    require(V == Model, model_output_mismatch),
    require(2*V =:= N*(N+1), mathematical_postcondition_failed),
    require(eval_contract([], Fn, [N], ensures(V), Ens), target_ensures_failed),
    require(Ens == true, target_ensures_failed).

% Independent recursive Nat recurrence, not the supplied source predicate.
sum_model(0, 0) :- !.
sum_model(N, S) :-
    N > 0,
    Prev is N - 1,
    sum_model(Prev, T),
    S is N + T.
