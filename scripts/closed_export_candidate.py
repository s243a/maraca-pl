# SPDX-License-Identifier: Apache-2.0
"""Inspect one of three pinned source exports as an inert mapping candidate."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import sys

FORMAT = "maraca/closed-export-candidate/v1"
LIMIT = 16 * 1024
RATTLE = "Rattle.factorial.specs.base"
LEAN = "Pilot.fact_base"
ANTT = "uwfactorial.Model.factorial_base"
RATTLE_PINS = {
    "BUILD.bazel": "f1828a4a1ed0c913584795574b096c476665a7814732fa5a8130975ad912c7da",
    "src/lib.rt": "33386ee5a6f8d955cd78095add5a2aff4491119f03f1d84b040bf75153750c57",
    "specs/Lib.antt": "ef2ec69ea3389b84018711adef321dcbb0e7b5823c813e841ef9358d575d7298",
    "proofs/Lib.antt": "044024e3128e5268f3765098dd25452ac6bbbb7266c9c95e062445658834a0d7",
}
LEAN_PINS = {
    "Pilot.lean": "e31467342544a6aa6f42a827edc85aef31a8089b4cff0624d3ff6dd2dc173936",
    "lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
}

ANTT_PINS = {
    "antt-project.json": "5a0aa0ee7185b83b6685233514abf8c457210a44910d31bbc4e76af20b224ec2",
    "src/Lib.antt": "4251fe7a0cd9946966cce6f8a36819771dcd60603298ea45428d4d630eedfa1c",
    "src/Model.antt": "0dfd7b847ad4b6de2fe05ad3cd43450afb6a4015cc8e6b921a546aa85e58f3c7",
    "src/Consumer.antt": "e5c91d20da193e49f9fe563c786c95bb8ee8b6b5c9db25c639c6929ff37fb9ae",
}
ANTT_EVIDENCE_PINS = {
    "evidence/model_exact.core.antt": "40509f3a311610c19baec26d360dbd9af44346ae1de87f5c46ce20bf090c6210",
    "evidence/consumer_exact.core.antt": "438312ec37f82e9a74f23b71c0bca9d8b33e416c84df1bc64eb23a334975c0b1",
    "evidence/uwfactorial.Model.oantt": "736857528b3c78958fb655702846136a74bc930b508995d019ce08621a618920",
    "evidence/uwfactorial.Consumer.oantt": "a1471d44ddc606d1c6665f3fa6f1ffb6a0950b78771317c1d5fefe86f10d8c10",
    "evidence/uwfactorial.oantt": "6b7effd7cd69b7cd81efdb964ff351d719bb734b18f261ee5ace59c9c2293ef9",
    "evidence/factorial.inputs.json": "89484c9a82b226542abf61d66270e2ef0ad692e9a59c7efe2ac7d2581a929c97",
    "evidence/factorial.cache.json": "eb92e1e2703a28ddf210ae0b4ca460c6b0176f181a866549a2584e3000e2fab6",
    "evidence/factorial.log": "302d40a78f5689db903c9ecd8e6be93211d90b6142e5f26bc4c01b9bc9e05b9f",
    "evidence/factorial-base-show.txt": "318eb91684df4732b24345b4c565b9ce33b2325591ad24b43248ec17c0f03321",
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(record):
    """The v1 encoding for our fixed JSON subset (no floats or user values)."""
    return (json.dumps(record, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")


def digest(domain, record):
    return sha(domain.encode("ascii") + b"\0" + encode(record))


def read_fixed(root, rel, limit=LIMIT):
    """Read regular, bounded data under an explicitly selected directory.

    Open each component relative to descriptors, with no symlink following
    or FIFO blocking. Fail closed on unsupported operating systems.
    """
    require(os.open in os.supports_dir_fd and hasattr(os, "O_NOFOLLOW")
            and hasattr(os, "O_DIRECTORY") and hasattr(os, "O_NONBLOCK"),
            "requires POSIX descriptor-relative no-follow opens")
    parts = rel.split("/")
    require(all(x not in ("", ".", "..") for x in parts), "invalid relative path")
    directory_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    df = os.open(root, directory_flags)
    try:
        for part in parts[:-1]:
            child = os.open(part, directory_flags, dir_fd=df)
            os.close(df)
            df = child
        fd = os.open(parts[-1], os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK,
                     dir_fd=df)
        with os.fdopen(fd, "rb") as stream:
            require(stat.S_ISREG(os.fstat(stream.fileno()).st_mode), "not a regular file")
            data = stream.read(limit + 1)
            require(0 < len(data) <= limit, "empty or oversized input")
            return data
    finally:
        os.close(df)


def pinned_inputs(directory, pins):
    data = {}
    for name, expected in pins.items():
        raw = read_fixed(directory, name)
        require(sha(raw) == expected, f"changed input: {name}")
        data[name] = raw
    return data


def source_span(data, path, first, last, expected):
    lines = data[path].decode("utf-8").split("\n")
    text = "\n".join(lines[first - 1:last])
    require(text == expected, f"unexpected declaration span: {path}:{first}")
    return {"path": path, "lines": [first, last], "text": text}


def rattle_candidate(directory):
    data = pinned_inputs(directory, RATTLE_PINS)
    declaration = source_span(
        data, "specs/Lib.antt", 27, 29,
        "pub base : FactorialSpec (pos zero) ≡ pos 1\n"
        "unfolding FactorialSpec FactorialNat\nbase = refl")
    consumer = source_span(
        data, "proofs/Lib.antt", 6, 7,
        "pub check_base : FactorialSpec (pos 0) ≡ pos 1\ncheck_base = base")
    identity = {
        "provider": "rattle-antt",
        "source_repository": "https://github.com/s243a/maraca-pl",
        "source_revision": "d0d1c474fc6d3d997df0e6ff6a2ba4e5c285925c",
        "source_path": "tests/fixtures/rattle-theorems/factorial/final_suite",
        "package": "//final_suite:factorial",
        "module": "Rattle.factorial.specs",
        "declaration": RATTLE,
        "declared_upstream": "anthropics/rattle@3237c1496bb7566637d2bacf51c67d8c984d4e56",
        "source_sha256": dict(RATTLE_PINS),
    }
    z, nat = "RattleIntegers.Integer.ℤ", "Prim.Native.Nat.ℕ"

    def pos(n):
        return ["app", "RattleIntegers.Integer.pos", ["lit", nat, n], z]

    # Mirrors #13's static proposal, not its encoding or synthetic replay.
    mapping = {
        "status": "proposal only",
        "slots": [], "premises": [],
        "carrier": z,
        "goal": ["prop", "std.Path.◌≡◌",
                 ["app", "Rattle.factorial.specs.FactorialSpec", pos(0), z], pos(1)],
        "review_obligations": [
            "resolve native zero and numeral 0 and carrier of equality",
            "resolve imported symbols and kinds, visibility and unfolding",
        ],
    }
    return identity, declaration, consumer, mapping


def lean_candidate(directory):
    data = pinned_inputs(directory, LEAN_PINS)
    declaration = source_span(data, "Pilot.lean", 21, 21,
                              "theorem fact_base : fact 0 = 1 := rfl")
    identity = {
        "provider": "lean",
        "source_repository": "https://github.com/s243a/UnifyWeaver",
        "source_revision": "37a1e1bfafe4729261badd686a0d2bcbab498ce8",
        "source_path": "src/unifyweaver/targets/lean_sidecar_assets",
        "package": "lean_sidecar_assets",
        "module": "Pilot",
        "declaration": LEAN,
        "declared_toolchain": data["lean-toolchain"].decode("utf-8").rstrip("\n"),
        "source_sha256": dict(LEAN_PINS),
    }
    # Lean Nat is not Rattle's native natural, mathematical integer or i64.
    mapping = {
        "status": "proposal only",
        "slots": [], "premises": [],
        "carrier": "Nat",
        "goal": ["prop", "Eq",
                 ["app", "Pilot.fact", ["lit", "Nat", 0], "Nat"],
                 ["lit", "Nat", 1]],
        "review_obligations": [
            "resolve Eq carrier, universe and numeral elaboration against typed interface",
            "resolve all imported symbols, reducibility and dependencies",
        ],
    }
    return identity, declaration, None, mapping


def antt_candidate(directory):
    # Exact standalone package and selected offline archival evidence. No
    # compiler, kernel, .oantt parser, or submitted manifest is executed.
    data = pinned_inputs(directory, ANTT_PINS)
    evidence = pinned_inputs(directory, ANTT_EVIDENCE_PINS)
    declaration = source_span(
        data, "src/Model.antt", 8, 10,
        "pub factorial_base : factorial zero ≡ suc zero\n"
        "unfolding factorial\nfactorial_base = refl")
    consumer = source_span(
        data, "src/Consumer.antt", 5, 6,
        "base_again : factorial zero ≡ suc zero\nbase_again = factorial_base")
    modules = source_span(data, "src/Lib.antt", 1, 2,
                          "pub mod Model\nmod Consumer")
    # The archived --show report gives this type of the sealed exported
    # name (not the private .@unfolding helper). Its local consumer
    # has the same reported type, but is not an eligible export.
    nat = "std.Nat.ℕ"
    path_type = (
        '"std.Path.◌≡◌" {0} "std.Nat.ℕ" '
        '("uwfactorial.Model.factorial" "std.Nat.zero") '
        '("std.Nat.suc" "std.Nat.zero")')
    base_statement = source_span(
        evidence, "evidence/factorial-base-show.txt", 1, 2,
        f'"{ANTT}" : {path_type}\n'
        "-- it rests on 11 other items; items that took an answer "
        "from native code: 0; axioms: none")
    consumer_statement = source_span(
        evidence, "evidence/factorial-base-show.txt", 3, 4,
        f'"uwfactorial.Consumer.base_again" : {path_type}\n'
        "-- it rests on 14 other items; items that took an answer "
        "from native code: 0; axioms: none")
    identity = {
        "provider": "antt",
        "source_repository": "https://github.com/s243a/UnifyWeaver",
        "source_revision": "84a61d23917affd0afb9849ec99524a82b0a030d",
        "source_path": "tests/antt_sidecar/golden",
        "package": "uwfactorial",
        "module": "uwfactorial.Model",
        "declaration": ANTT,
        "source_visibility": "public declaration in public Model module",
        "declared_upstream": "anthropics/rattle@3237c1496bb7566637d2bacf51c67d8c984d4e56",
        "source_sha256": dict(ANTT_PINS),
    }
    zero = ["const", "std.Nat.zero", nat]
    mapping = {
        "status": "proposal only",
        "slots": [], "premises": [],
        "carrier": nat,
        "universe_level": 0,
        "goal": ["prop", "std.Path.◌≡◌",
                 ["app", "uwfactorial.Model.factorial", zero, nat],
                 ["app", "std.Nat.suc", zero, nat]],
        "review_obligations": [
            "independently validate typed mapping of the fully qualified exported core statement",
            "bind source visibility and independent source-to-core fidelity to the exact environment",
            "do not identify standalone std.Nat.ℕ with Lean Nat, Rattle native natural or integer",
        ],
    }
    recorded = {
        "status": "archived reports identified; not independently authorized",
        "archive_sha256": "9bd7e0dcb4565a743237e78d48a110fb35ffab5b3ac963df8e4a353791b02473",
        "selected_artifacts_sha256": dict(ANTT_EVIDENCE_PINS),
        "source_report": {
            "reported_exit": 0,
            "reported_declarations": 5,
            "reported_dependency_modules_elaborated": 7,
            "reported_rejected": 0,
            "reported_holes": 0,
            "log_sha256": "302d40a78f5689db903c9ecd8e6be93211d90b6142e5f26bc4c01b9bc9e05b9f",
            "invocation_record_sha256": "e1d6d1c38f3071230b16c0162e294af4a91cc23b9cc1671101e1b09d6356943a",
        },
        "proved_kernel_report": {
            "reported_exit": 0,
            "reported_checked_modules": 10,
            "reported_checked_items": 1172,
            "reported_native_answers": 0,
            "reported_base_axioms": [],
            "reported_consumer_axioms": [],
            "reported_export_statement": base_statement,
            "reported_consumer_statement": consumer_statement,
            "consumer_source_visibility": "local definition in non-public Consumer module",
            "full_log_sha256": "8a229c4f6523639e325fda3be894f27d1d9a6bd56b38c7646d1496cc2e9a3b57",
            "invocation_record_sha256": "54bddd1eb3e2ca4fe47089810caafed9af3d110da253147ce2deb2543dfd9d99",
        },
        "source_module_visibility_span": modules,
        "environment_pins_reported": {
            "antt_tree": "622e065c08bc3f4300aabff45c91902fb0d28b38",
            "stdlib_tree": "82058a7546e6ff7d96b794b39bd4cdc6d8d00dff",
            "source_input_manifest_sha256": "89484c9a82b226542abf61d66270e2ef0ad692e9a59c7efe2ac7d2581a929c97",
            "checked_cache_manifest_sha256": "eb92e1e2703a28ddf210ae0b4ca460c6b0176f181a866549a2584e3000e2fab6",
            "source_checker_sha256": "43574067398d49679caac2ad64629b1a34314703875b0dcf2f8b8b1b966accf0",
            "proved_checker_sha256": "4679bb51b4cc2634af585425f5f1025cded5b42e233c57dd6390f48515ff19ea",
            "rust_nightly": "2026-08-15 x86_64-unknown-linux-gnu",
            "cargo_lock_sha256": "c8c347f6a3fadb2ff47ae90d5407c86db8d345a13157a2f02df9d7765ea49447",
        },
        "unavailable_for_local_replay": [
            "compiler binaries and build inputs",
            "standard library source and seven dependency .oantt modules",
            "full invocation logs and per-declaration record packs",
        ],
    }
    return identity, declaration, consumer, mapping, recorded


def inspect(provider, directory, export):
    # No short-name search, fallback, cross-provider alias or arbitrary export.
    if (provider, export) == ("rattle-antt", RATTLE):
        identity, declaration, consumer, mapping = rattle_candidate(directory)
    elif (provider, export) == ("lean", LEAN):
        identity, declaration, consumer, mapping = lean_candidate(directory)
    elif (provider, export) == ("antt", ANTT):
        identity, declaration, consumer, mapping, recorded = antt_candidate(directory)
    else:
        raise ValueError("unsupported provider or exact export")
    target = {"identity": identity, "declaration_span": declaration,
              "consumer_span": consumer, "mapping_candidate": mapping}
    if provider == "antt":
        target["recorded_evidence"] = recorded
    return {
        "format": FORMAT,
        "review_target": target,
        "review_target_sha256": digest(FORMAT + "/target", target),
        "observation": "source bytes match fixed experimental pins",
        "proof_execution": "not run by this inspector",
        "decision": "not shown",
        "missing": [
            "independently authenticated complete proof and consumer replay",
            "resolved typed interface and independent mapping approval",
            "complete dependency, assumptions, axiom and relevant FFI closure",
            "effective compiler, logic, build settings and environment identity",
            "current independent caller and target policy, grants and revocation",
        ] + (["independent source-to-core fidelity and public visibility validation",
              "independent typed mapping signature binding this export and environment"]
             if provider == "antt" else []),
    }


class Usage(argparse.ArgumentParser):
    def error(self, message):
        raise ValueError(message)


def main():
    parser = Usage(description=__doc__)
    parser.add_argument("provider")
    parser.add_argument("directory", type=Path, help="selected exact source directory")
    parser.add_argument("export", help="qualified export")
    parser.add_argument("--compare", type=Path,
                        help="require byte-identical output; never interpret it")
    try:
        args = parser.parse_args()
        report = encode(inspect(args.provider, args.directory, args.export))
        if args.compare:
            require(read_fixed(args.compare.parent, args.compare.name, len(report)) == report,
                    "candidate bytes differ")
    except (OSError, ValueError) as exc:
        print(f"not shown: {exc}", file=sys.stderr)
        return 1
    sys.stdout.buffer.write(report)
    return 2


if __name__ == "__main__":
    sys.exit(main())
