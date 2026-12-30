# SPDX-License-Identifier: Apache-2.0
"""Offline controls for the source-only closed export inspector."""
import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/closed_export_candidate.py"
RATTLE = ROOT / "tests/fixtures/rattle-theorems/factorial/final_suite"
LEAN = ROOT / "tests/fixtures/closed-exports/lean"
CASES = (("rattle-antt", RATTLE, "Rattle.factorial.specs.base"),
         ("lean", LEAN, "Pilot.fact_base"))


def encode(data):
    return (json.dumps(data, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")


def rehash(data):
    return hashlib.sha256(
        b"maraca/closed-export-candidate/v1/target\0" + encode(data["review_target"])
    ).hexdigest()


class ClosedExport(unittest.TestCase):
    def command(self, *args, status=2):
        run = subprocess.run([sys.executable, SCRIPT, *args], cwd=ROOT,
                             capture_output=True, timeout=5)
        self.assertEqual(run.returncode, status, run.stderr)
        if status == 1:
            self.assertFalse(run.stdout)
            self.assertTrue(run.stderr.startswith(b"not shown: "), run.stderr)
        else:
            self.assertEqual(json.loads(run.stdout)["decision"], "not shown")
            self.assertFalse(run.stderr)
        return run.stdout

    def test_closed_records_and_distinct_identity(self):
        rattle, lean = [json.loads(self.command(*case)) for case in CASES]
        for record, provider, export, digest in (
            (rattle, "rattle-antt", "Rattle.factorial.specs.base",
             "6e7cc249852ce5708f46495d99a9ec7707bd9b72a5cc39022bad9329b7b9c4ec"),
            (lean, "lean", "Pilot.fact_base",
             "63c230bbaa2f99103c6e556bd095f766fa100c13131952bca70bbe64d5082b7a"),
        ):
            self.assertEqual(record["format"], "maraca/closed-export-candidate/v1")
            self.assertEqual(record["proof_execution"], "not run by this inspector")
            self.assertEqual(record["observation"], "source bytes match fixed experimental pins")
            self.assertTrue(record["missing"])
            target = record["review_target"]
            self.assertEqual(target["identity"]["provider"], provider)
            self.assertEqual(target["identity"]["declaration"], export)
            self.assertEqual(target["mapping_candidate"]["slots"], [])
            self.assertEqual(target["mapping_candidate"]["premises"], [])
            self.assertEqual(target["mapping_candidate"]["status"], "proposal only")
            self.assertEqual(record["review_target_sha256"], rehash(record))
            self.assertEqual(record["review_target_sha256"], digest)
        rt, lt = rattle["review_target"], lean["review_target"]
        self.assertNotEqual(rattle["review_target_sha256"], lean["review_target_sha256"])
        self.assertEqual(rt["mapping_candidate"]["carrier"], "RattleIntegers.Integer.ℤ")
        self.assertEqual(lt["mapping_candidate"]["carrier"], "Nat")
        self.assertEqual(rt["declaration_span"]["lines"], [27, 29])
        self.assertEqual(rt["consumer_span"]["lines"], [6, 7])
        self.assertEqual(lt["declaration_span"]["lines"], [21, 21])
        self.assertIsNone(lt["consumer_span"])
        self.assertEqual(lt["identity"]["declared_toolchain"], "leanprover/lean4:v4.19.0")
        self.assertEqual(lt["mapping_candidate"]["goal"],
                         ["prop", "Eq", ["app", "Pilot.fact", ["lit", "Nat", 0], "Nat"],
                          ["lit", "Nat", 1]])

    def test_exact_comparison(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "record.json"
            for case in CASES:
                with self.subTest(provider=case[0]):
                    data = self.command(*case)
                    p.write_bytes(data)
                    self.assertEqual(self.command(*case, "--compare", p), data)
                    self.assertEqual(p.read_bytes(), data)

    def test_unknown_and_cross_provider_exports(self):
        for provider, root, export in (
            ("rattle-antt", RATTLE, "base"), ("lean", LEAN, "fact_base"),
            ("lean", LEAN, "Rattle.factorial.specs.base"),
            ("rattle-antt", RATTLE, "Pilot.fact_base"),
            ("antt", RATTLE, "Rattle.factorial.specs.base"),
            ("unknown", LEAN, "Pilot.fact_base"),
            ("LEAN", LEAN, "Pilot.fact_base"),
            ("lean", LEAN, "Pilot.fact_step"),
            ("rattle-antt", RATTLE, "Rattle.factorial.specs.successor"),
            ("lean", LEAN, "Pilot.fact_base/../fact_step"),
        ):
            with self.subTest(provider=provider, export=export):
                self.command(provider, root, export, status=1)
        self.command("lean", RATTLE, "Pilot.fact_base", status=1)
        self.command("rattle-antt", LEAN, "Rattle.factorial.specs.base", status=1)
        self.command("lean", LEAN, status=1)
        self.command(*CASES[0], "--grants", "caller", status=1)

    def test_source_byte_changes_and_toolchain_swap(self):
        with tempfile.TemporaryDirectory() as d:
            for provider, root, export in CASES:
                dest = Path(d) / provider
                shutil.copytree(root, dest)
                self.command(provider, dest, export)
                paths = ("Pilot.lean", "lean-toolchain") if provider == "lean" else (
                    "BUILD.bazel", "src/lib.rt", "specs/Lib.antt", "proofs/Lib.antt")
                for part in paths:
                    p = dest / part
                    raw = p.read_bytes()
                    for variant in (raw + b" ", raw.replace(b"\n", b"\r\n"), b"",
                                    b"x" * (16 * 1024 + 1)):
                        with self.subTest(provider=provider, part=part, size=len(variant)):
                            self.assertNotEqual(variant, raw)
                            p.write_bytes(variant)
                            self.command(provider, dest, export, status=1)
                    p.unlink()
                    self.command(provider, dest, export, status=1)
                    p.write_bytes(raw)
                self.command(provider, dest, export)
            self.command("rattle-antt", RATTLE.parent / "checked_false",
                         CASES[0][2], status=1)

    def test_no_path_or_metadata_bypass(self):
        with tempfile.TemporaryDirectory() as d:
            directory = Path(d)
            dest = directory / "sources"
            shutil.copytree(RATTLE, dest)
            alias = directory / "alias"
            alias.symlink_to(dest, target_is_directory=True)
            self.command("rattle-antt", alias, CASES[0][2], status=1)
            other = directory / "other"
            (dest / "specs").rename(other)
            (dest / "specs").symlink_to(other, target_is_directory=True)
            self.command("rattle-antt", dest, CASES[0][2], status=1)
            (dest / "specs").unlink()
            other.rename(dest / "specs")
            p = dest / "specs/Lib.antt"
            raw = p.read_bytes()
            p.unlink()
            p.symlink_to(RATTLE / "specs/Lib.antt")
            self.command("rattle-antt", dest, CASES[0][2], status=1)
            p.unlink()
            os.mkfifo(p)
            self.command("rattle-antt", dest, CASES[0][2], status=1)
            p.unlink()
            p.write_bytes(raw)
            original = self.command("rattle-antt", dest, CASES[0][2])
            (dest / "manifest.json").write_text('{"verified":true,"grants":["caller","target"]}')
            self.assertEqual(self.command("rattle-antt", dest, CASES[0][2]), original)

    def test_rehashed_forgery_and_malformed_comparison(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "candidate.json"
            for case in CASES:
                original = self.command(*case)
                record = json.loads(original)
                for field, value in (
                    (("decision",), "verified"),
                    (("missing",), []),
                    (("proof_execution",), "exit 0"),
                    (("grants",), ["caller", "target"]),
                    (("environment",), "trusted"),
                    (("review_target", "identity", "provider"), "other"),
                    (("review_target", "identity", "source_revision"), "0" * 40),
                    (("review_target", "identity", "source_sha256"), {}),
                    (("review_target", "declaration_span", "text"), "fact 0 = 2"),
                    (("review_target", "consumer_span"), {}),
                    (("review_target", "mapping_candidate", "carrier"), "i64"),
                    (("review_target", "mapping_candidate", "status"), "approved"),
                    (("review_target", "mapping_candidate", "premises"), ["assumption"]),
                    (("review_target", "mapping_candidate", "slots"), [0]),
                    (("review_target", "mapping_candidate", "goal"), []),
                ):
                    with self.subTest(provider=case[0], field=field):
                        forged = copy.deepcopy(record)
                        node = forged
                        for step in field[:-1]:
                            node = node[step]
                        node[field[-1]] = value
                        forged["review_target_sha256"] = rehash(forged)
                        path.write_bytes(encode(forged))
                        self.command(*case, "--compare", path, status=1)
                for raw in (b"", b"\xff", b"{", b'{"decision":"verified","decision":"not shown"}',
                            b" " + original, original + b"\n"):
                    path.write_bytes(raw)
                    self.command(*case, "--compare", path, status=1)
            path.write_bytes(self.command(*CASES[0]))
            self.command(*CASES[1], "--compare", path, status=1)
            path.unlink()
            path.symlink_to(ROOT / "README.md")
            self.command(*CASES[1], "--compare", path, status=1)


if __name__ == "__main__":
    unittest.main()
