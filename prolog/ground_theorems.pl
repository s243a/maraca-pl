:- encoding(utf8).
% SPDX-License-Identifier: Apache-2.0
% Read-only inventory for exactly one package. No theorem authority.
:- module(ground_theorems, [inspect_ground/3]).
:- use_module(library(sha)).

% inspect_ground(+FinalSuite, +QualifiedId, -Result)
% Read only four fixed paths. Neither manifest data nor a proof term is
% interpreted. These pins identify historical bytes, not a trusted build.
inspect_ground(Dir, Id, Result) :-
    (   atom(Dir), atom(Id), export(Id, Line, Consumer, Signature, Goal)
    ->  (   catch(inputs(Dir, Package), error(_, _), fail)
        ->  Statement = statement([], [], Goal),
            digest(statement, Statement, StatementHash),
            Map = mapping(v1, Package, Id, Line, Consumer, Signature, Statement),
            digest(mapping, Map, MappingHash),
            imports(Imports),
            Result = candidate(Map, StatementHash, MappingHash,
                               unresolved(Imports, [closure, effective_flags,
                                   theorem_attestation, typed_interface,
                                   mapping_review, caller_policy, target_policy]),
                               not_shown(no_trusted_environment))
        ;   Result = not_shown(missing_or_changed_input)
        )
    ;   Result = not_shown(unsupported_export)
    ).

inputs(Dir, package('//final_suite:factorial', Build, Source, Producer, Consumer)) :-
    Build = f1828a4a1ed0c913584795574b096c476665a7814732fa5a8130975ad912c7da,
    Source = '33386ee5a6f8d955cd78095add5a2aff4491119f03f1d84b040bf75153750c57',
    Producer = ef2ec69ea3389b84018711adef321dcbb0e7b5823c813e841ef9358d575d7298,
    Consumer = '044024e3128e5268f3765098dd25452ac6bbbb7266c9c95e062445658834a0d7',
    raw(Dir, 'BUILD.bazel', Build),
    raw(Dir, 'src/lib.rt', Source),
    raw(Dir, 'specs/Lib.antt', Producer),
    raw(Dir, 'proofs/Lib.antt', Consumer).

raw(Dir, Name, Expected) :-
    directory_file_path(Dir, Name, File),
    exists_file(File), size_file(File, Size), Size > 0, Size =< 8192,
    setup_call_cleanup(open(File, read, Stream, [type(binary)]),
                       read_string(Stream, 8193, Bytes), close(Stream)),
    string_length(Bytes, Size),
    sha_hash(Bytes, Hash, [algorithm(sha256), encoding(octet)]),
    hash_atom(Hash, Expected).

imports(['Prim.Native.Nat', 'RattleIntegers.Integer', 'native.Nat',
         'std.Path', 'std.Logic']).

% Exact producer and consumer line numbers in the pinned files. The
% interpretation of zero as native 0 is part of the candidate for review.
export('Rattle.factorial.specs.base', 27, 6,
       'pub base : FactorialSpec (pos zero) ≡ pos 1',
       prop('std.Path.◌≡◌', F, One)) :-
    factorial_term(0, F), positive_term(1, One).
export('Rattle.factorial.specs.fits20', 66, 18,
       'pub fits20 : FactorialSpec (pos 20) ≤ℤ pos 9223372036854775807',
       prop('RattleIntegers.Integer.◌≤ℤ◌', F, Limit)) :-
    factorial_term(20, F), positive_term(9223372036854775807, Limit).
export('Rattle.factorial.specs.exceeds21', 70, 21,
       'pub exceeds21 : pos 9223372036854775807 <ℤ FactorialSpec (pos 21)',
       prop('RattleIntegers.Integer.◌<ℤ◌', Limit, F)) :-
    positive_term(9223372036854775807, Limit), factorial_term(21, F).

factorial_term(N, app('Rattle.factorial.specs.FactorialSpec', Arg,
                      'RattleIntegers.Integer.ℤ')) :-
    positive_term(N, Arg).
positive_term(N, app('RattleIntegers.Integer.pos', lit('Prim.Native.Nat.ℕ', N),
                     'RattleIntegers.Integer.ℤ')).

% Closed internal records only. Prefix encoding uses Unicode scalar counts,
% decimal lengths and arities. No reader, operator table or portray hooks.
digest(Domain, Term, Hex) :-
    phrase(encoded(maraca_ground_v1(Domain, Term)), Codes),
    sha_hash(Codes, Hash, [algorithm(sha256), encoding(utf8)]),
    hash_atom(Hash, Hex).

encoded([]) --> !, [0'e].
encoded(A) --> {atom(A)}, !, [0'a], name_codes_prefixed(A).
encoded(N) --> {integer(N)}, !, [0'i], decimal(N).
encoded(T) --> {compound_name_arguments(T, F, Args), length(Args, Arity)},
    [0'c], name_codes_prefixed(F), decimal(Arity), arguments(Args).

arguments([]) --> [].
arguments([X|Xs]) --> encoded(X), arguments(Xs).
name_codes_prefixed(A) --> {atom_codes(A, Cs), length(Cs, N)}, decimal(N), Cs.
decimal(N) --> {number_codes(N, Ds)}, Ds, [0':].
