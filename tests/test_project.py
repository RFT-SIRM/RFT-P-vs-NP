from __future__ import annotations

import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class ProjectBaselineTests(unittest.TestCase):
    def test_main_problem_is_still_open(self) -> None:
        registry = json.loads((ROOT / "data" / "claims.json").read_text(encoding="utf-8"))
        self.assertEqual(registry["overall_status"], "OPEN_PROBLEM")
        claim = next(item for item in registry["claims"] if item["id"] == "PNP-001")
        self.assertEqual(claim["status"], "OPEN_PROBLEM")

    def test_arithion_pin_is_exact_and_not_claimed_as_integrated(self) -> None:
        pins = json.loads((ROOT / "data" / "engine-pins.json").read_text(encoding="utf-8"))
        self.assertEqual(pins["arithion"]["release"], "v0.2.1")
        self.assertEqual(pins["arithion"]["commit"], "57f6454d4caecd32f795beae703561c881d8bdf8")
        self.assertEqual(pins["arithion"]["status"], "PINNED_NOT_INTEGRATED")

    def test_formal_model_boundary_is_explicit(self) -> None:
        source = (ROOT / "RFTPvsNP" / "Basic.lean").read_text(encoding="utf-8")
        self.assertIn("abbrev Input", source)
        self.assertIn("abbrev Language", source)
        self.assertNotIn("def P", source)
        self.assertNotIn("def NP", source)

    def test_deterministic_machine_and_p_definitions_exist(self) -> None:
        source = (ROOT / "RFTPvsNP" / "Machine.lean").read_text(encoding="utf-8")
        for declaration in (
            "structure DTM",
            "structure Configuration",
            "def initialConfiguration",
            "def applyAction",
            "def step",
            "def run",
            "def IsPolynomialTimeBound",
            "def DecidesWithin",
            "def InP",
            "def P",
            "theorem P_complement_closed",
        ):
            with self.subTest(declaration=declaration):
                self.assertIn(declaration, source)
        self.assertNotIn("sorry", source)
        self.assertNotIn("admit", source)

    def test_nondeterministic_model_and_np_contract_exist(self) -> None:
        source = (ROOT / "RFTPvsNP" / "Nondeterministic.lean").read_text(encoding="utf-8")
        for declaration in (
            "structure NTM",
            "def NTM.nextConfigurations",
            "inductive NTMPath",
            "theorem NTM.exists_path",
            "def NTMDecidesWithin",
            "def InNP",
            "def NP",
        ):
            with self.subTest(declaration=declaration):
                self.assertIn(declaration, source)
        self.assertNotIn("sorry", source)
        self.assertNotIn("admit", source)

    def test_deterministic_class_embeds_into_np(self) -> None:
        source = (ROOT / "RFTPvsNP" / "DeterministicEmbedding.lean").read_text(encoding="utf-8")
        self.assertIn("theorem P_subset_NP", source)
        self.assertIn("theorem DTM.decidesWithin_asNTM", source)
        self.assertNotIn("sorry", source)
        self.assertNotIn("admit", source)

    def test_mathlib_and_lean_are_pinned(self) -> None:
        toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
        pins = json.loads((ROOT / "data" / "engine-pins.json").read_text(encoding="utf-8"))
        self.assertEqual(toolchain, pins["formalization"]["lean_toolchain"])
        self.assertEqual(pins["formalization"]["mathlib_commit"], "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf")


if __name__ == "__main__":
    unittest.main()
