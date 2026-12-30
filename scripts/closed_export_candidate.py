# SPDX-License-Identifier: Apache-2.0
"""Inspect one of two pinned source exports as an inert mapping candidate."""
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


def inspect(provider, directory, export):
    # No short-name search, fallback, cross-provider alias or arbitrary export.
    if (provider, export) == ("rattle-antt", RATTLE):
        identity, declaration, consumer, mapping = rattle_candidate(directory)
    elif (provider, export) == ("lean", LEAN):
        identity, declaration, consumer, mapping = lean_candidate(directory)
    else:
        raise ValueError("unsupported provider or exact export")
    target = {"identity": identity, "declaration_span": declaration,
              "consumer_span": consumer, "mapping_candidate": mapping}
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
        ],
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
