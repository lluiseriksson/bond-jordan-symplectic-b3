"""Pytest verification suite for the Bond-Jordan (JPAA 2013) B_3(A'_{2n}) resolution."""

import ast
import json
from pathlib import Path
import pytest


REPO = Path(__file__).resolve().parent.parent


def test_zero_float_ast_hygiene():
    """Verify scripts/verify_zero_float.py contains zero float/complex literals, names, or calls."""
    src = (REPO / "scripts" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_consts = 0
    float_names = 0
    float_calls = 0
    banned_names = {"float", "complex", "math", "numpy", "scipy", "mpmath"}
    banned_attrs = {"sqrt", "log", "exp", "sin", "cos", "tan", "truediv"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_consts += 1
        elif isinstance(node, ast.Name) and node.id in banned_names:
            float_names += 1
        elif isinstance(node, ast.Attribute) and node.attr in banned_attrs:
            float_calls += 1
        elif isinstance(node, ast.Div):
            float_calls += 1
    assert (float_consts, float_names, float_calls) == (0, 0, 0)


def test_verification_manifest_complete():
    manifest = json.loads((REPO / "results" / "verification_manifest.json").read_text(encoding="utf-8"))
    assert manifest["schema_version"] == 1
    assert manifest["l4_ce_structure"]["all_l4_multiples_of_generator"] is True
    assert manifest["l4_ce_structure"]["ell_on_l4_generator"] == 0
    assert len(manifest["theta_yk_evaluations"]) == 4
    for rec in manifest["theta_yk_evaluations"]:
        k = rec["k"]
        assert rec["ell_value"] == -k * (k + 1) * (2 ** ((k + 1) // 2))
        assert rec["ell_value"] != 0
    fn = manifest["two_term_functionals"]
    assert fn["y10_n3_ell_value"] == -2
    assert fn["z10_n2_ell_value"] == -4
    assert fn["y10_n2_in_om_plus_l4"] is True
    assert fn["y10_n3_partial_l_verified"] is True
    for zrec in manifest["differential_identities"]["z_k_identities"]:
        assert zrec["exact_match"] is True
        assert zrec["derivatives_verified"] == 2 * zrec["n"]
    for yrec in manifest["differential_identities"]["y_n_minus_1_fedosov"]:
        assert yrec["fedosov_sum_zero"] is True
    z30 = manifest["z30_full_A6_check"]
    assert z30["phi_a2_dx5_nonzero_mod_L4"] is True
    assert z30["phi_a2_dx5_in_L4_plus_omega_2primes"] is True
    assert z30["partial2_w3_om_matches_2_phi_a2_dx5_mod_L4_2primes"] is True
    dims = manifest["dimension_table"]
    assert len(dims) == 11
    for row in dims:
        assert row["diff"] == 0
        assert row["dim_B3_A"] - row["dim_B3_Aprime"] == row["ker_dim"]
    large = json.loads((REPO / "results" / "large_sectors_manifest.json").read_text(encoding="utf-8"))
    ldims = large["large_dimension_table"]
    assert len(ldims) == 3
    for row in ldims:
        assert row["diff"] == 0
        assert row["dim_B3_A"] - row["dim_B3_Aprime"] == row["ker_dim"]


def test_hp_check_manifest():
    hp = json.loads((REPO / "results" / "hp_check_manifest.json").read_text(encoding="utf-8"))
    assert hp["precision_dps"] == 50
    assert hp["all_passed"] is True
    assert hp["two_term_functional_bounds"]["y10_n3_ell_nonzero"] is True
    assert hp["two_term_functional_bounds"]["z10_n2_ell_nonzero"] is True
    assert len(hp["dimension_checks"]) == 14
    for row in hp["dimension_checks"]:
        assert row["diff_zero"] is True and row["ker_exact"] is True


def test_lean_source_hygiene():
    import re
    raw = (REPO / "lean" / "BondJordanB3.lean").read_text(encoding="utf-8")
    # Strip block comments /- ... -/ and line comments -- ...
    src = re.sub(r"/-.*?-/", "", raw, flags=re.DOTALL)
    src = re.sub(r"--.*", "", src)
    for forbidden in ("sorry", "admit", "unsafe", "native_decide", "ofReduceBool", "import Mathlib"):
        assert forbidden not in src, f"Forbidden token in Lean code: {forbidden}"


def test_branching_keys_match_sp2n():
    manifest = json.loads((REPO / "results" / "verification_manifest.json").read_text(encoding="utf-8"))
    br = manifest["branching_sp2n"]
    assert set(br.keys()) == {"2", "3", "4", "5"}
    # n=2, k=3 -> (1^1) only
    assert br["2"]["3"] == {"(1^1)": 1}
    # n=3, k=3 -> (2,1^1) + (1^3) + (1^1)
    assert br["3"]["3"] == {"(2,1^1)": 1, "(1^3)": 1, "(1^1)": 1}
    # n=4, k=5 -> (2,1^1) + (1^3) + (1^1)
    assert br["4"]["5"] == {"(2,1^1)": 1, "(1^3)": 1, "(1^1)": 1}
    # n=5, k=5 -> (2,1^3) + (2,1^1) + (1^5) + (1^3) + (1^1)
    assert br["5"]["5"] == {"(2,1^3)": 1, "(2,1^1)": 1, "(1^5)": 1, "(1^3)": 1, "(1^1)": 1}


if __name__ == "__main__":
    pytest.main([__file__])
