# SPDX-License-Identifier: Apache-2.0
"""Opt-in byte-level integration controls. Supply the exact two ZIP paths."""
import copy
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = Path("scripts/factorial_base_evidence.py")
FIXTURE = Path("tests/fixtures/rattle-theorems/factorial")
MAPPER = Path("prolog/ground_theorems.pl")


def encode(obj):
    return (json.dumps(obj, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


class Evidence(unittest.TestCase):
    def command(self, *args, status, root=ROOT):
        run = subprocess.run([sys.executable, root / SCRIPT, *args],
                             capture_output=True, timeout=15)
        self.assertEqual(run.returncode, status, run.stderr)
        if status == 1:
            self.assertTrue(run.stderr.startswith(b"not shown: "), run.stderr)
            self.assertFalse(run.stdout)
        else:
            self.assertEqual(json.loads(run.stdout)["decision"], "not shown")
        return run.stdout

    def test_review_only(self):
        report = self.command(ORIGINAL, REPLAY, status=2)
        data = json.loads(report)
        self.assertEqual(data["mapping_candidate"]["export"], "Rattle.factorial.specs.base")
        self.assertEqual(data["observations"]["normal_build"], "incomplete")
        runs = data["observations"]["direct_actions"]
        self.assertTrue(all(r["contracts"]["exit"] == 0 for r in runs.values()))
        self.assertEqual([runs[k]["theorem"]["exit"] for k in
                          ("final_suite", "checked_base", "checked_false")],
                         [0, 0, 1])
        self.assertEqual([runs[k]["typing"]["exit"] for k in ("final_suite", "checked_base")],
                         [0, 0])
        self.assertNotIn("typing", runs["checked_false"])
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "candidate.json"
            path.write_bytes(report)
            output = self.command(ORIGINAL, REPLAY, "--compare", path, status=2)
            self.assertEqual(output, report)
            self.assertEqual(path.read_bytes(), report)

    def test_modified_inputs(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            for file in [SCRIPT, MAPPER]:
                (root / file).parent.mkdir(parents=True)
                shutil.copyfile(ROOT / file, root / file)
            shutil.copytree(ROOT / FIXTURE, root / FIXTURE)
            self.command(ORIGINAL, REPLAY, status=2, root=root)
            for part in ("src/lib.rt", "BUILD.bazel", "specs/Lib.antt", "proofs/Lib.antt",
                         "../checked_false/proofs/Lib.antt", "../checked_base/specs/Lib.antt",
                         "../checked_base/proofs/Lib.antt"):
                with self.subTest(part=part):
                    p = root / FIXTURE / "final_suite" / part
                    raw = p.read_bytes()
                    p.write_bytes(raw + b" ")
                    self.command(ORIGINAL, REPLAY, status=1, root=root)
                    p.write_bytes(raw)
            (root / MAPPER).write_bytes(b"changed")
            self.command(ORIGINAL, REPLAY, status=1, root=root)

    def test_archive_identity(self):
        with tempfile.TemporaryDirectory() as d:
            bad = Path(d) / "changed.zip"
            for source in [ORIGINAL, REPLAY]:
                bad.write_bytes(source.read_bytes() + b"untrusted")
                self.command(bad if source == ORIGINAL else ORIGINAL,
                             bad if source == REPLAY else REPLAY, status=1)

    def test_repack_cannot_authorize_itself(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "repacked.zip"
            with zipfile.ZipFile(REPLAY) as src, zipfile.ZipFile(path, "w") as dst:
                inventory = json.loads(src.read("inventory.json"))
                inventory["compiler"] = "0" * 64
                inventory["verified"] = True
                sums = []
                for name in sorted(set(src.namelist()) - {"SHA256SUMS"}):
                    data = encode(inventory) if name == "inventory.json" else src.read(name)
                    dst.writestr(name, data, compress_type=zipfile.ZIP_DEFLATED)
                    sums.append(f"{hashlib.sha256(data).hexdigest()}  {name}\n")
                dst.writestr("SHA256SUMS", "".join(sums))
            self.command(ORIGINAL, path, status=1)

    def test_no_grant_or_record_override(self):
        data = json.loads(self.command(ORIGINAL, REPLAY, status=2))
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "candidate.json"
            for field, value in [
                ("decision", "verified"), ("missing", []), ("revoked", True),
                ("revoked", False), ("grants", ["caller"]), ("grants", ["target"]),
                ("grants", ["caller", "target"]), ("environment", "foreign"),
                ("observations.normal_build", "success"),
                ("observations.generated_dependencies_sha256", "0" * 64),
                ("observations.direct_actions.final_suite.contracts.result.sha256", "0" * 64),
                ("observations.direct_actions.final_suite.theorem.result.sha256", "0" * 64),
                ("observations.direct_actions.checked_base.typing.result.sha256", "0" * 64),
                ("observations.settings.upstream_factorial_limits.max_type_depth", 2),
                ("observations.transitive_trust", "complete"),
                ("observations.axiom_and_assumption_closure", []),
                ("observations.ffi_contracts_and_implementations", []),
                ("observations.observed_unproved_modules", []),
                ("observations.toolchain.compiler", "0" * 64),
                ("observations.root_lock_sha256", "0" * 64),
                ("observations.settings", {"overflow_checks": "off"}),
                ("observations.direct_actions.final_suite.theorem.exit", 1),
                ("observations.direct_actions.checked_false.theorem.exit", 0),
                ("mapping_candidate.target", "//checked_base:factorial"),
                ("mapping_candidate.export", "other.base"),
                ("mapping_candidate.context", ["branch"]),
                ("mapping_candidate.premises", ["stronger"]),
                ("mapping_candidate.slots", ["x"]),
                ("mapping_candidate.factorial_type.0", "i64"),
                ("mapping_candidate.operator_type.0", "other.integer"),
                ("mapping_candidate.goal.1", "other.equality"),
                ("mapping_candidate.goal.2.1", "other.FactorialSpec"),
                ("mapping_candidate.zero_candidate.0", "std.Nat.zero"),
                ("mapping_candidate.goal.3.2.2", 2),
                ("mapping_candidate.goal.2.2.2.1", "i64"),
                ("mapping_candidate.mapping_sha256", "0" * 64),
            ]:
                with self.subTest(field=field):
                    altered = copy.deepcopy(data)
                    node = altered
                    *parts, last = [int(k) if k.isdigit() else k for k in field.split(".")]
                    for part in parts:
                        node = node[part]
                    node[last] = value
                    altered["review_target_sha256"] = hashlib.sha256(
                        b"maraca/base-review/v1\0" + encode(altered["mapping_candidate"])).hexdigest()
                    path.write_bytes(encode(altered))
                    self.command(ORIGINAL, REPLAY, "--compare", path, status=1)


if __name__ == "__main__":
    ORIGINAL, REPLAY = map(Path, sys.argv[1:])
    unittest.main(argv=sys.argv[:1])
