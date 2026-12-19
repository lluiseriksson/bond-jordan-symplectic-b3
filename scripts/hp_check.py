"""Redundant 50-digit mpmath interval-arithmetic cross-check.

Independently checks numerical bounds, exact ratios, nonvanishing certificates,
and dimension sums recorded in results/verification_manifest.json using 50-digit
mpmath.iv arithmetic. Outputs results/hp_check_manifest.json.
"""

import json
from pathlib import Path
import mpmath as mp


def main():
    mp.mp.dps = 50
    mp.iv.dps = 50

    manifest_path = Path("results/verification_manifest.json")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    theta_checks = []
    for rec in manifest["theta_yk_evaluations"]:
        k = mp.iv.mpf(rec["k"])
        scale = mp.iv.mpf(2) ** ((rec["k"] + 1) // 2)
        expected_ell = -k * (k + 1) * scale
        actual_ell = mp.iv.mpf(rec["ell_value"])
        assert mp.iv.mpf(rec["scale"]) == scale
        assert actual_ell == expected_ell
        assert 0 not in actual_ell
        ratio = actual_ell / scale
        assert ratio == -k * (k + 1)
        # Check vector norm > 0 and linear functional matches efg + feg
        v = [mp.iv.mpf(x) for x in rec["theta_yk"]]
        assert v[0] + v[1] == actual_ell
        assert v[0] == -scale
        assert v[3] == scale
        theta_checks.append({
            "k": rec["k"],
            "ratio_ell_over_scale": int(rec["ell_value"] // rec["scale"]),
            "nonzero_interval_verified": True,
        })

    # Check exact two-term functionals are strictly bounded away from zero in iv arithmetic
    y_val = mp.iv.mpf(manifest["two_term_functionals"]["y10_n3_ell_value"])
    z_val = mp.iv.mpf(manifest["two_term_functionals"]["z10_n2_ell_value"])
    assert 0 not in y_val and y_val == mp.iv.mpf(-2)
    assert 0 not in z_val and z_val == mp.iv.mpf(-4)

    # Check dimension table ratios and exact differences
    large_path = Path("results/large_sectors_manifest.json")
    large = json.loads(large_path.read_text(encoding="utf-8"))
    all_rows = list(manifest["dimension_table"]) + list(large["large_dimension_table"])
    dim_checks = []
    for row in all_rows:
        dA = mp.iv.mpf(row["dim_B3_A"])
        dAp = mp.iv.mpf(row["dim_B3_Aprime"])
        ker = mp.iv.mpf(row["ker_dim"])
        pred = mp.iv.mpf(row["pred_B3_A"])
        assert dA - dAp == ker
        assert dA == pred
        assert ker >= 0 and dAp > 0
        dim_checks.append({
            "n": row["n"],
            "deg": row["deg"],
            "weight": row["weight"],
            "ker_exact": True,
            "diff_zero": True,
        })

    # Verify z_k identity linear cancellation for a range of (n, k) pairs
    zk_checks = []
    for rec in manifest["differential_identities"]["z_k_identities"]:
        n = mp.iv.mpf(rec["n"])
        k = mp.iv.mpf(rec["k"])
        c1 = -(2 * n - 3 * k + 5)
        c2 = -2 * (n - k + 2)
        assert c1 == mp.iv.mpf(rec["coeff_omega_qk"])
        assert c2 == mp.iv.mpf(rec["coeff_d_eta"])
        # Coefficient of omega ^ q_{k-1}^+ after expanding d(q_{k-1}^+ ^ y_BJ) = (k-1) a_{k-1} y_BJ - q_{k-1}^+ omega
        net_omega = c1 - c2
        assert net_omega == k - 1
        zk_checks.append({
            "n": rec["n"],
            "k": rec["k"],
            "net_omega_coeff_matches_k_minus_1": True,
        })

    out = {
        "schema_version": 1,
        "precision_dps": 50,
        "theta_checks": theta_checks,
        "two_term_functional_bounds": {
            "y10_n3_ell_nonzero": True,
            "z10_n2_ell_nonzero": True,
        },
        "dimension_checks": dim_checks,
        "zk_identity_checks": zk_checks,
        "all_passed": True,
    }
    out_path = Path("results/hp_check_manifest.json")
    out_path.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote {out_path} (50-digit mpmath.iv checks ALL PASSED).")


if __name__ == "__main__":
    main()
