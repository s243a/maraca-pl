:- encoding(utf8).
:- use_module('../prolog/source_contract_sample').
:- use_module('../prolog/contract_search', [rt_function/2]).
:- use_module(library(plunit)).
:- use_module(library(readutil)).
:- use_module(library(sha), [sha_hash/3, hash_atom/2]).
:- use_module(library(utf8), [utf8_codes//1]).

% Markers prove that no user source/metadata code is installed or invoked.
:- multifile user:attr_unify_hook/2.
user:attr_unify_hook(shared_sample_marker, _) :- nb_setval(shared_sample_callback,true).
user:shared_sample_marker :- nb_setval(shared_sample_callback,true).

:- begin_tests(source_contract_sample).

fixture(S,M,T) :-
    read_file_to_codes('tests/fixtures/source_contract/sum_to.pl',S,[type(binary)]),
    read_file_to_codes('tests/fixtures/source_contract/sum_to.contract',M,[type(binary)]),
    read_file_to_codes('tests/fixtures/source_contract/sum_to.rt',T,[type(binary)]).
sample(S,M,T,Args,R) :-
    sample_shared_contract(sum_to_pilot,sum_to/2,S,M,T,Args,R).

% Assert the refusal itself, not merely lack of a result.
refusal(Goal, Reason) :-
    catch((once(Goal) -> Outcome = accepted ; Outcome = failed),
          refused(R), Outcome = refused(R)),
    assertion(Outcome == refused(Reason)).

digest(B,H) :-
    sha_hash(B,D,[algorithm(sha256),encoding(octet)]),hash_atom(D,H).
expected(N,V,maraca_contract_sample(v1,
    source(logical_module(sum_to_pilot),sum_to/2,
           sha256(c83a5ddfabf11516977020fc2902ceda85182bf6378920388cc2090d845d583b)),
    metadata_hash(sha256(dfb23ec2f23854085db4a515bb82d7cfb9aa993cc4d9ac4049333cc2824c43c4)),
    target_hash(sha256('962eea9c6096166d0be231db841b0ae0a163514b4e873aa56b9779c8a18f2573')),
    input(N),model_output(V),interpreter_output(V),
    proposition_holds(true),evidence(finite_interpreter_only),
    status(source_proof(not_proved),lowering_proof(not_proved),
           target_safety(not_checked),admission(not_admitted)))).

test(exact_sample_once) :-
    fixture(S,M,T),
    findall(R,sample(S,M,T,[5,_],R),Answers),
    expected(5,15,E), assertion(Answers == [E]),
    sample(S,M,T,[5,Slot],R), assertion(R == E), assertion(var(Slot)).

% Run the single exact source fixture in a test-only module, not any
% caller-provided source. Check every output against Maraca and closed form.
test(all_257_inputs_against_pinned_source) :-
    fixture(S,M,T), digest(S,H),
    assertion(H == c83a5ddfabf11516977020fc2902ceda85182bf6378920388cc2090d845d583b),
    Path = 'tests/fixtures/source_contract/sum_to.pl',
    setup_call_cleanup(
        shared_sample_oracle:load_files(Path,[silent(true)]),
        forall(between(0,256,N),
            ( sample(S,M,T,[N,V],R), assertion(var(V)),
              Closed is N*(N+1)//2, expected(N,Closed,E), assertion(R == E),
              findall(A,shared_sample_oracle:sum_to(N,A),As),
              assertion(As == [Closed]) )),
        unload_file(Path)).
test(source_not_installed_by_adapter) :-
    fixture(S,M,T), sample(S,M,T,[0,_],_),
    assertion(\+ current_predicate(source_contract_sample:sum_to/2)),
    assertion(\+ current_predicate(sum_to_pilot:sum_to/2)),
    assertion(\+ current_predicate(source_contract_sample:proof_contract/5)).
test(wrong_module_and_predicate) :-
    fixture(S,M,T),
    refusal(sample_shared_contract(other,sum_to/2,S,M,T,[1,X],R),
            unsupported_logical_module),
    refusal(sample_shared_contract(sum_to_pilot,sum_to/3,S,M,T,[1,X],R),
            unsupported_predicate),
    assertion(var(X)),assertion(var(R)).

replace(Bytes, Old, New, Changed) :-
    string_codes(Text,Bytes),
    once(sub_string(Text,Before,Len,After,Old)),
    sub_string(Text,0,Before,_,Prefix),
    Start is Before+Len,
    sub_string(Text,Start,After,0,Suffix),
    string_concat(Prefix,New,Tmp), string_concat(Tmp,Suffix,Result),
    string_codes(Result,Changed).

test(rebound_source_refused_even_same_shape) :-
    fixture(S,M,T),
    replace(S,"sum_to(N, S)","sum_to(K, S)",Bad1),
    replace(Bad1,"N > 0","K > 0",Bad2),
    replace(Bad2,"N - 1","K - 1",Bad3),
    replace(Bad3,"N + S1","K + S1",Renamed),
    digest(Renamed,H),atom_string(H,NewHash),
    replace(M,"c83a5ddfabf11516977020fc2902ceda85182bf6378920388cc2090d845d583b",
            NewHash,RB),
    refusal(sample(Renamed,RB,T,[5,X],R),pinned_bytes_mismatch(source)),
    assertion(var(X)),assertion(var(R)).
test(source_directive_inert) :-
    fixture(S,M,T), nb_setval(shared_sample_callback,false),
    string_codes(":- user:shared_sample_marker.\n",Tail),append(S,Tail,Bad),
    refusal(sample(Bad,M,T,[1,_],R),pinned_bytes_mismatch(source)),
    assertion(var(R)), assertion(nb_getval(shared_sample_callback,false)).
test(metadata_mode_and_formula_refused) :-
    fixture(S,M,T),
    forall(member(Old-New,["out(fresh,nat)"-"out(ground,nat)",
                          "scope(one_answer)"-"scope(total)",
                          "mul(2,output(2))"-"mul(3,output(2))",
                          "proof_contract(v1"-"proof_contract(v2"]),
        (replace(M,Old,New,Mutated),
         refusal(sample(S,Mutated,T,[2,_],R),pinned_bytes_mismatch(metadata)),
         assertion(var(R)))).
test(metadata_extra_term_refused) :-
    fixture(S,M,T),nb_setval(shared_sample_callback,false),
    string_codes("end_of_file.\n:- user:shared_sample_marker.\n",Tail),
    append(M,Tail,Mutated),
    refusal(sample(S,Mutated,T,[2,_],R),pinned_bytes_mismatch(metadata)),
    assertion(var(R)),assertion(nb_getval(shared_sample_callback,false)).
test(target_byte_change_refused) :-
    fixture(S,M,T),append(T,[32],Mutated),
    refusal(sample(S,M,Mutated,[2,X],R),pinned_bytes_mismatch(target)),
    assertion(var(X)),assertion(var(R)).
test(malformed_bytes_no_binding) :-
    fixture(S,M,T),
    refusal(sample([32|Tail],M,T,[1,X],R),bytes_must_be_ground_list(source)),
    refusal(sample(S,[B],T,[1,X],R),bytes_must_be_ground_list(metadata)),
    refusal(sample(S,M,[256], [1,X],R),unsupported_text_byte(target)),
    refusal(sample([195],M,T,[1,X],R),unsupported_text_byte(source)),
    assertion(var(Tail)),assertion(var(B)),assertion(var(X)),assertion(var(R)).
test(cyclic_and_oversized_bytes) :-
    fixture(S,M,T), Cycle = [32|Cycle],
    refusal(sample(Cycle,M,T,[1,_],R),bytes_too_large_or_cyclic(source)),
    length(Big,16385),maplist(=(32),Big),
    refusal(sample(S,Big,T,[1,_],R),bytes_too_large_or_cyclic(metadata)),
    assertion(var(R)).
test(bad_call_inputs) :-
    fixture(S,M,T),
    forall(member(N,[-1,1.0,foo,1+2,_]),
        (refusal(sample(S,M,T,[N,X],R),unsupported_call_input),
         assertion(var(X)),assertion(var(R)))).
test(budget_refusal) :-
    fixture(S,M,T),
    refusal(sample(S,M,T,[257,X],R),model_sample_budget),
    assertion(var(X)),assertion(var(R)).
test(wrong_arity_open_and_cyclic) :-
    fixture(S,M,T),Cycle = [5|Cycle],
    forall(member(Args,[[5],[5,_,_],[5,_|_],Cycle,_]),
       refusal(sample(S,M,T,Args,R),unsupported_call_arity)),
    assertion(var(R)).
test(fresh_plain_result_slots_only) :-
    fixture(S,M,T),
    refusal(sample(S,M,T,[5,15],R),unsupported_call_output),
    refusal(sample(S,M,T,[5,Both],Both),unsupported_call_output),
    refusal(sample(S,M,T,[5,X],existing),output_must_be_fresh_plain),
    assertion(var(R)),assertion(var(X)),assertion(var(Both)).
test(attributed_input_or_output_does_not_fire) :-
    fixture(S,M,T),nb_setval(shared_sample_callback,false),
    put_attr(B,user,shared_sample_marker),
    refusal(sample(S,[B],T,[1,X],R),bytes_must_be_ground_list(metadata)),
    put_attr(Y,user,shared_sample_marker),
    refusal(sample(S,M,T,[1,Y],R),unsupported_call_output),
    put_attr(E,user,shared_sample_marker),
    refusal(sample(S,M,T,[1,X],E),output_must_be_fresh_plain),
    assertion(attvar(B)),assertion(attvar(Y)),assertion(attvar(E)),
    assertion(var(X)),assertion(var(R)),
    assertion(nb_getval(shared_sample_callback,false)).

% Mutation discrimination through the private sampling mechanics. The
% public bridge refuses all unpinned target bytes before parsing.
target_text(T,Text) :- phrase(utf8_codes(Codes),T),string_codes(Text,Codes).
test(wrong_target_body_detected) :-
    fixture(_,_,T),target_text(T,Text),
    string_codes(Text,Codes),replace(Codes,"acc += i;","acc += 1;",Wrong),
    string_codes(WrongText,Wrong),rt_function(WrongText,Fn),
    refusal(source_contract_sample:sample_function(Fn,5,_,_),model_output_mismatch).
test(wrong_target_ensures_detected) :-
    fixture(_,_,T),target_text(T,Text),
    string_codes(Text,Codes),replace(Codes,"pos 2 *ℤ result","pos 3 *ℤ result",Wrong),
    string_codes(WrongText,Wrong),rt_function(WrongText,Fn),
    refusal(source_contract_sample:sample_function(Fn,5,_,_),target_ensures_failed).
test(target_panic_refused_not_success) :-
    fixture(_,_,T),target_text(T,Text),
    string_codes(Text,Codes),replace(Codes,"acc += i;","acc += 9223372036854775807;",Wrong),
    string_codes(WrongText,Wrong),rt_function(WrongText,Fn),
    refusal(source_contract_sample:sample_function(Fn,2,_,_),target_did_not_return).


% Second shared case: exact identity and tuple pinning, not a generic
% source-to-target proof adapter.
square_fixture(S,M,T) :-
    read_file_to_codes('tests/fixtures/source_contract/sum_squares_to.pl',S,[type(binary)]),
    read_file_to_codes('tests/fixtures/source_contract/sum_squares_to.contract',M,[type(binary)]),
    read_file_to_codes('tests/fixtures/source_contract/sum_squares_to.rt',T,[type(binary)]).
square_sample(S,M,T,Args,R) :-
    sample_shared_contract(sum_squares_to_pilot,sum_squares_to/2,S,M,T,Args,R).

square_expected(N,V,maraca_contract_sample(v1,
    source(logical_module(sum_squares_to_pilot),sum_squares_to/2,
           sha256(b5f7f23f1991a9ce068e22a4a95884558979e01a0a5a48d1c9a198f128df9349)),
    metadata_hash(sha256('3dd9f0cd820f6dc1f46c4806f41bdfdf81da99aa21f77fa5bf88bdc4e3b75246')),
    target_hash(sha256('40bdb28a0f830b8d5c18838a95bbbd84b5873f902281649846874ccb67735049')),
    input(N),model_output(V),interpreter_output(V),
    proposition_holds(true),evidence(finite_interpreter_only),
    status(source_proof(not_proved),lowering_proof(not_proved),
           target_safety(not_checked),admission(not_admitted)))).

test(square_exact_sample_once) :-
    square_fixture(S,M,T), square_expected(5,55,E),
    findall(R,square_sample(S,M,T,[5,_],R),Answers),
    assertion(Answers == [E]),
    square_sample(S,M,T,[5,Slot],R), assertion(R == E), assertion(var(Slot)).

test(square_all_257_inputs_against_pinned_source) :-
    square_fixture(S,M,T), digest(S,H),
    assertion(H == b5f7f23f1991a9ce068e22a4a95884558979e01a0a5a48d1c9a198f128df9349),
    Path = 'tests/fixtures/source_contract/sum_squares_to.pl',
    setup_call_cleanup(
        square_sample_oracle:load_files(Path,[silent(true)]),
        forall(between(0,256,N),
            ( square_sample(S,M,T,[N,V],R), assertion(var(V)),
              Closed is N*(N+1)*(2*N+1)//6,
              square_expected(N,Closed,E), assertion(R == E),
              findall(A,square_sample_oracle:sum_squares_to(N,A),As),
              assertion(As == [Closed]) )),
        unload_file(Path)).

test(square_source_not_installed_by_adapter) :-
    square_fixture(S,M,T), square_sample(S,M,T,[0,_],_),
    assertion(\+ current_predicate(source_contract_sample:sum_squares_to/2)),
    assertion(\+ current_predicate(sum_squares_to_pilot:sum_squares_to/2)),
    assertion(\+ current_predicate(source_contract_sample:proof_contract/5)).

test(square_cross_model_substitutions_and_identity) :-
    fixture(S,M,T), square_fixture(Q,U,W),
    refusal(square_sample(S,U,W,[2,Slot],R),pinned_bytes_mismatch(source)),
    refusal(square_sample(Q,M,W,[2,Slot],R),pinned_bytes_mismatch(metadata)),
    refusal(square_sample(Q,U,T,[2,Slot],R),pinned_bytes_mismatch(target)),
    refusal(sample(Q,M,T,[2,Slot],R),pinned_bytes_mismatch(source)),
    refusal(sample(S,U,T,[2,Slot],R),pinned_bytes_mismatch(metadata)),
    refusal(sample(S,M,W,[2,Slot],R),pinned_bytes_mismatch(target)),
    refusal(sample_shared_contract(sum_squares_to_pilot,sum_to/2,Q,U,W,[2,Slot],R),unsupported_predicate),
    refusal(sample_shared_contract(sum_to_pilot,sum_squares_to/2,Q,U,W,[2,Slot],R),unsupported_predicate),
    refusal(sample_shared_contract(Module,sum_squares_to/2,Q,U,W,[2,Slot],R),unsupported_logical_module),
    refusal(sample_shared_contract(sum_squares_to_pilot,PI,Q,U,W,[2,Slot],R),unsupported_predicate),
    assertion(var(Module)), assertion(var(PI)), assertion(var(Slot)), assertion(var(R)).

test(square_mutated_source_even_rehashed_refused) :-
    square_fixture(S,M,T),
    replace(S,"N * N + S1","N + S1",Wrong), digest(Wrong,H),atom_string(H,NewHash),
    replace(M,"b5f7f23f1991a9ce068e22a4a95884558979e01a0a5a48d1c9a198f128df9349",NewHash,Rebound),
    refusal(square_sample(Wrong,Rebound,T,[5,X],R),pinned_bytes_mismatch(source)),
    assertion(var(X)), assertion(var(R)).

test(square_contract_and_target_mutation_refused) :-
    square_fixture(S,M,T),
    forall(member(Old-New,["mul(6,output(2))"-"mul(2,output(2))",
                           "out(fresh,nat)"-"out(ground,nat)",
                           "scope(one_answer)"-"scope(total)"]),
           (replace(M,Old,New,Bad),refusal(square_sample(S,Bad,T,[5,X],R),pinned_bytes_mismatch(metadata)))),
    append(T,[32],Mutated),
    refusal(square_sample(S,M,Mutated,[2,X],R),pinned_bytes_mismatch(target)),
    assertion(var(X)), assertion(var(R)).

test(square_invalid_call_and_byte_limits) :-
    square_fixture(S,M,T),
    refusal(square_sample(S,M,T,[257,X],R),model_sample_budget),
    refusal(square_sample(S,M,T,[1.0,X],R),unsupported_call_input),
    refusal(square_sample(S,M,T,[5,X],X),unsupported_call_output),
    refusal(square_sample([32|Tail],M,T,[2,X],R),bytes_must_be_ground_list(source)),
    Cycle=[32|Cycle],
    refusal(square_sample(S,Cycle,T,[2,X],R),bytes_too_large_or_cyclic(metadata)),
    assertion(var(X)), assertion(var(R)), assertion(var(Tail)).

% Deliberate private-mechanism mutations, never passed by the public pins.
square_mutation(Old,New,Fn) :-
    square_fixture(_,_,T),target_text(T,Text),string_codes(Text,Codes),
    replace(Codes,Old,New,Wrong),string_codes(WrongText,Wrong),rt_function(WrongText,Fn).

test(square_wrong_target_body_detected) :-
    square_mutation("acc += i * i;","acc += i;",Fn),
    refusal(source_contract_sample:sample_function(sum_squares_to_nat_v1,Fn,5,_,_),model_output_mismatch).
test(square_wrong_target_ensures_detected) :-
    square_mutation("pos 6 *ℤ result","pos 2 *ℤ result",Fn),
    refusal(source_contract_sample:sample_function(sum_squares_to_nat_v1,Fn,5,_,_),target_ensures_failed).
test(square_wrong_target_requires_detected) :-
    square_mutation("n ≤ℤ pos 256","n ≤ℤ pos 1",Fn),
    refusal(source_contract_sample:sample_function(sum_squares_to_nat_v1,Fn,5,_,_),target_requires_failed).
test(square_target_panic_refused) :-
    square_mutation("acc += i * i;","acc += 9223372036854775807;",Fn),
    refusal(source_contract_sample:sample_function(sum_squares_to_nat_v1,Fn,2,_,_),target_did_not_return).

:- end_tests(source_contract_sample).
