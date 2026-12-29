# SPDX-License-Identifier: Apache-2.0
"""Reconstruct a blocked review candidate for one export. Never grant authority."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests/fixtures/rattle-theorems/factorial"
ORIGINAL = "47aa709c789ea00628f88ed82b2661fcb45613ebca80810fb6ab08da709e5ee0"
REPLAY = "2cbbeef407f0e6b78269857dd9d04a659e1f625c357fb8b29d3ae833c534a557"
MAPPER = "6d1e2a5717ea3936da111a24212a76dc3911438c3e57a074e7bcfe9c241cc935"
EXPORT = "Rattle.factorial.specs.base"
CASES = ("final_suite", "checked_base", "checked_false")
FILES = ("BUILD.bazel", "src/lib.rt", "specs/Lib.antt", "proofs/Lib.antt")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def bounded(path, limit):
    require(path.is_file(), f"expected file {path.name}")
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    require(len(data) <= limit, f"oversized input {path.name}")
    return data


def archive(path, pin):
    # Check the exact externally identified bytes before parsing anything.
    # Never extract archive paths or execute supplied wrappers.
    data = bounded(path, 32 * 1024 * 1024)
    require(sha(data) == pin, f"unexpected archive {path.name}")
    return zipfile.ZipFile(io.BytesIO(data))


def term(value):
    """#13 encoding for the fixed closed subset used below. No reader."""
    if value == []:
        return "e"
    if isinstance(value, int):
        return f"i{value}:"
    if isinstance(value, str):
        return f"a{len(value)}:{value}"
    functor, *args = value
    return f"c{len(functor)}:{functor}{len(args)}:" + "".join(map(term, args))


def digest(domain, value):
    return sha(term(["maraca_ground_v1", domain, value]).encode())


def mapping(files, signature, sources):
    # Separate review target. Neither digest constitutes mapping approval.
    z = "RattleIntegers.Integer.ℤ"
    nat = "Prim.Native.Nat.ℕ"

    def pos(n):
        return ["app", "RattleIntegers.Integer.pos", ["lit", nat, n], z]

    goal = ["prop", "std.Path.◌≡◌",
            ["app", "Rattle.factorial.specs.FactorialSpec", pos(0), z], pos(1)]
    statement = ["statement", [], [], goal]
    package = ["package", "//final_suite:factorial", *[files[f] for f in FILES]]
    proposal = ["mapping", "v1", package, EXPORT, 27, 6, signature, statement]
    sh = digest("statement", statement)
    mh = digest("mapping", proposal)
    require(sh == "ed06b5e50bbc9bfb9055a398f483da2d459c38c956daed4232596821e5ec467e",
            "unexpected closed statement")
    require(mh == "899f15bacb2503ea0f7c463a5459c741e1c3145a9abe816574761ed8b1d80b93",
            "unexpected candidate mapping")
    return {
        "export": EXPORT, "target": package[1],
        "producer": "specs/Lib.antt:27", "consumer": "proofs/Lib.antt:6-7",
        "signature": signature, "context": [], "slots": [], "premises": [],
        "factorial_type": [z, z], "operator_type": [z, z, "Type 0"],
        "mapping_sources": {name: sources[name] for name in (
            "antt/crates/antt-native/src/nat.rs", "rattle/compiler/antt-facade/src/check.rs",
            "antt/crates/antt-native/modules/Nat.antt", "antt/lib/src/Path.antt",
            "rattle/logic/semantics/integers/src/Integer.antt")},
        "zero_candidate": ["Prim.Native.Nat.zero", nat, 0],
        "equality_carrier": [z, "Type 0"], "goal": goal,
        "mapper_sha256": MAPPER, "statement_sha256": sh, "mapping_sha256": mh,
    }


def encode(record):
    return (json.dumps(record, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def inputs(original, replay, case):
    hashes = {}
    for part in FILES:
        name = f"{case}/{part}"
        data = original.read(name)
        require(data == bounded(FIXTURE / name, 8192), f"changed fixture {name}")
        require(data == replay.read(name), f"changed replay input {name}")
        hashes[part] = sha(data)
    return hashes


def action(replay, actions, case, stage):
    base = f"bazel-out/k8-fastbuild/bin/{case}/factorial"
    last = base + ".theorem" if stage == "typing" else f"{case}/src/lib.rt"
    # Match the ordinary action exactly, excluding tests and linked-theorem actions.
    matches = [a for a in actions if a["mnemonic"] == "Rattle" + stage.title()
               and "--tests" not in a["arguments"]
               and a["arguments"][-1] == last]
    require(len(matches) == 1, "missing or ambiguous action")
    plan = matches[0]
    prefix = f"logs/{case}-{stage}"
    record = replay.read(prefix + ".json")
    run = json.loads(record)
    args = run["cmd"]
    env = {e["key"]: e["value"] for e in plan["environmentVariables"]}
    require(args == plan["arguments"] and run["env"] == env and not run["guard"]
            and args[1] == stage and args[args.index("--output") + 1] == f"{base}.{stage}",
            "wrong compiler invocation")
    if stage in ("contracts", "theorem"):
        folder = "specs" if stage == "contracts" else "proofs"
        require(f"Lib.antt={case}/{folder}/Lib.antt" in args, "wrong AnTT file")
    if stage == "theorem":
        require(base + ".contracts" in args, "missing producer reference")
    stderr = replay.read(prefix + ".err")
    row = {
        "exit": run["code"], "invocation_sha256": sha(record),
        "stdout_sha256": sha(replay.read(prefix + ".out")), "stderr_sha256": sha(stderr),
    }
    output = f"outputs/{case}/factorial.{stage}"
    if case == "checked_false" and stage == "theorem":
        require(run["code"] == 1 and output not in replay.namelist()
                and b"checked_false/proofs/Lib.antt:6:14" in stderr
                and "expected type `FactorialSpec (pos 0) ≡ pos 2`, but this has type "
                    "`FactorialSpec (pos 0) ≡ pos 1`".encode() in stderr,
                "missing expected type mismatch")
    else:
        artifact = replay.read(output)
        require(run["code"] == 0 and artifact, "missing compiler result")
        row["result"] = {"sha256": sha(artifact), "bytes": len(artifact)}
    return row


def observations(original, replay):
    """Distinguish direct stages from the incomplete default build."""
    manifest = json.loads(original.read("manifest.json"))
    inventory = json.loads(replay.read("inventory.json"))
    lock = sha(replay.read("MODULE.bazel.lock"))
    require(original.read("MODULE.bazel") == replay.read("MODULE.bazel"), "module changed")
    require(lock == manifest["module_lock_sha256"], "wrong dependency lock")
    require(inventory["compiler"] == manifest["compiler_sha256"] and
            inventory["bazel"] == manifest["bazel_sha256"], "wrong tools")
    graph = replay.read("logs/graph.out")
    actions = json.loads(graph)["actions"]
    dependencies = json.loads(replay.read("generated-dependencies.json"))
    regenerated = json.loads(replay.read("logs/typing-deps.json"))
    require(regenerated and regenerated == {
        name: meta["sha256"] for name, meta in dependencies.items()
        if name.startswith("external/rattle+/library/core/core.contracts")
    }, "typing inputs changed")
    runs = {}
    for case in CASES:
        row = {
            "target": f"//{case}:factorial",
            "contracts": action(replay, actions, case, "contracts"),
            "theorem": action(replay, actions, case, "theorem"),
            "archived_log_sha256": sha(original.read(f"logs/{case}.theorem.log")),
        }
        if case != "checked_false":
            row["typing"] = action(replay, actions, case, "typing")
            previous = next(c for c in manifest["cases"] if c["id"] == case)
            for stage in ("contracts", "theorem", "typing"):
                require(row[stage]["result"] == previous["artifacts"][f"factorial.{stage}"],
                        "result differs from historical report")
        runs[case] = row
    require(runs["checked_base"]["contracts"]["result"] ==
            runs["checked_false"]["contracts"]["result"], "control producers differ")
    stops = {}
    for name in ("warm", "cold", "core_retry", "normal_attempt"):
        record = json.loads(replay.read(f"logs/{name}.json"))
        require(record["guard"] and record["code"] != 0, "expected interrupted build")
        stops[name] = {"target": record["cmd"][-1], "exit": record["code"],
                       "log_sha256": sha(replay.read(f"logs/{name}.err"))}
    return {
        "normal_build": "incomplete", "interrupted_builds": stops,
        "direct_actions": runs, "root_lock_sha256": lock, "action_graph_sha256": sha(graph),
        "logic_hashes_sha256": sha(replay.read("logic/logic.hashes")),
        "inventory_sha256": sha(replay.read("inventory.json")),
        "source_comparison_sha256": sha(replay.read("upstream-files.json")),
        "generated_dependencies_sha256": sha(replay.read("generated-dependencies.json")),
        "toolchain": {k: inventory[k] for k in ("compiler", "bazel", "release_archive", "upstream")},
        "observed_unproved_modules": inventory["unproved_modules"],
        "settings": {
            "planned_rust_overflow_checks_on": inventory["rust_overflow_on_actions"],
            "upstream_debug_assertions_default": True,
            "upstream_factorial_limits": json.loads(replay.read("source-settings.json"))[
                "factorial_source_limits"],
            "prebuilt_compiler_effective_flags": "unknown",
        },
        "transitive_trust": "unresolved",
        "axiom_and_assumption_closure": "unknown",
        "ffi_contracts_and_implementations": "unknown",
    }


def candidate(original, replay):
    require(sha(bounded(ROOT / "prolog/ground_theorems.pl", 16384)) == MAPPER,
            "mapper bytes changed")
    cases = {case: inputs(original, replay, case) for case in CASES}
    signature = original.read("final_suite/specs/Lib.antt").decode().splitlines()[26]
    consumer = original.read("final_suite/proofs/Lib.antt").decode().splitlines()[5:7]
    require(consumer == ["pub check_base : FactorialSpec (pos 0) ≡ pos 1",
                         "check_base = base"], "wrong base consumer")
    sources = json.loads(replay.read("source-settings.json"))["sources"]
    m = mapping(cases["final_suite"], signature, sources)
    for part in FILES:
        expected = original.read(f"checked_base/{part}")
        if part == "proofs/Lib.antt":
            require(expected.count(b"pos 1") == 1, "unexpected positive control")
            expected = expected.replace(b"pos 1", b"pos 2")
        require(expected == original.read(f"checked_false/{part}"), "wrong false control")
    return {
        "format": "maraca/base-evidence-candidate/v1",
        "original_zip_sha256": ORIGINAL, "replay_zip_sha256": REPLAY,
        "package_inputs": cases,
        "mapping_candidate": m,
        "review_target_sha256": sha(b"maraca/base-review/v1\0" + encode(m)),
        "observations": observations(original, replay),
        "decision": "not shown",
        "missing": [
            "completed default build including core theorem",
            "independently accepted replay anchor or authenticated builder attestation",
            "resolved interface and independent approval of this exact typed mapping",
            "complete transitive dependencies, assumptions, axioms and FFI contracts and implementations",
            "complete effective settings and defaults including applicable overflow checks",
            "current caller and target grants, environment identity and revocation check",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("replay", type=Path)
    parser.add_argument("--compare", type=Path, help="require an identical blocked candidate")
    args = parser.parse_args()
    try:
        with archive(args.original, ORIGINAL) as original, archive(args.replay, REPLAY) as replay:
            data = encode(candidate(original, replay))
        if args.compare:
            require(bounded(args.compare, len(data)) == data, "candidate bytes differ")
    except (OSError, ValueError, KeyError, zipfile.BadZipFile) as exc:
        print(f"not shown: {exc}", file=sys.stderr)
        return 1
    sys.stdout.buffer.write(data)
    return 2


if __name__ == "__main__":
    sys.exit(main())
