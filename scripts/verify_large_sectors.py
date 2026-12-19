"""Fast two-prime modular rank verification for the three largest degree-6 sectors.

Uses exact integer arithmetic modulo two distinct primes (p1 = 1000000007,
p2 = 1000000009) via numpy int64 arrays (no floating-point operations).
Verifies exact agreement between the two primes and exact character-table
parity (diff = 0) for B_3(A_{2n}). Writes results/large_sectors_manifest.json.
"""

import json
from pathlib import Path
import time
import sys
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_zero_float import (
    hook_weights,
    make_l3_l4_om_rows,
    mds_for_wt_deg,
    sym_weights,
    tensor_wt,
)


def rank_mod_p_np(sparse_rows, ncols, p):
    if not sparse_rows:
        return 0
    # Build int64 matrix row-by-row? Deduplicate exact sparse rows first!
    seen = set()
    uniq = []
    for r in sparse_rows:
        if not r:
            continue
        key = tuple(sorted((j, v % p) for j, v in r.items() if v % p != 0))
        if key and key not in seen:
            seen.add(key)
            uniq.append(key)
    if not uniq:
        return 0
    mat = np.zeros((len(uniq), ncols), dtype=np.int64)
    for i, row in enumerate(uniq):
        for j, v in row:
            mat[i, j] = v
    nrows = mat.shape[0]
    rk = 0
    for c in range(ncols):
        if rk >= nrows:
            break
        col = mat[rk:, c]
        nz = np.flatnonzero(col)
        if nz.size == 0:
            continue
        piv_r = rk + int(nz[0])
        if piv_r != rk:
            tmp = mat[rk].copy()
            mat[rk] = mat[piv_r]
            mat[piv_r] = tmp
        inv = pow(int(mat[rk, c]), p - 2, p)
        mat[rk, c:] = (mat[rk, c:] * inv) % p
        sub = mat[rk + 1:, c]
        nz2 = np.flatnonzero(sub)
        if nz2.size > 0:
            rows_to_upd = rk + 1 + nz2
            factors = mat[rows_to_upd, c][:, None]
            mat[rows_to_upd, c:] = (mat[rows_to_upd, c:] - factors * mat[rk, c:]) % p
        rk += 1
    return rk


def main():
    p1 = 1000000007
    p2 = 1000000009
    specs = [
        (4, 6, (2, 1, 1, 0), 76, 70, "s=1(4) + X_1[3](1) + X_3[1](1) (Y_1/X_1[3]=2 survives)"),
        (4, 6, (1, 1, 1, 1), 128, 115, "s=1(8) + X_1[3](1) + X_3[1](3) + Y_3/X_3[1](1) (Y_3/X_3=0)"),
        (5, 6, (1, 1, 1, 1, 0), 192, 180, "s=1(8) + X_1[3](1) + X_3[1](3) (Y_3/X_3=1 survives)"),
    ]
    out = []
    for n, deg, wt, exp_A, exp_Ap, note in specs:
        t0 = time.monotonic()
        mds = mds_for_wt_deg(n, wt, deg)
        words, _idx, l3_rows, l4_rows, om_rows = make_l3_l4_om_rows(n, mds)
        ncols = len(words)
        r1 = (
            rank_mod_p_np(l3_rows, ncols, p1),
            rank_mod_p_np(l4_rows, ncols, p1),
            rank_mod_p_np(l4_rows + om_rows, ncols, p1),
            rank_mod_p_np(l3_rows + l4_rows + om_rows, ncols, p1),
        )
        r2 = (
            rank_mod_p_np(l3_rows, ncols, p2),
            rank_mod_p_np(l4_rows, ncols, p2),
            rank_mod_p_np(l4_rows + om_rows, ncols, p2),
            rank_mod_p_np(l3_rows + l4_rows + om_rows, ncols, p2),
        )
        assert r1 == r2, (n, deg, wt, r1, r2)
        rk_l3, rk_l4, rk_l4_om, rk_l3_l4_om = r1
        dim_A = rk_l3 - rk_l4
        dim_Ap = rk_l3_l4_om - rk_l4_om
        pred_A = (
            tensor_wt(sym_weights(n, deg - 3), hook_weights(n, 1), wt)
            + tensor_wt(sym_weights(n, deg - 5), hook_weights(n, 3), wt)
        )
        assert dim_A == pred_A == exp_A, (n, deg, wt, dim_A, pred_A, exp_A)
        assert dim_Ap == exp_Ap, (n, deg, wt, dim_Ap, exp_Ap)
        dt = time.monotonic() - t0
        print(f"n={n} deg={deg} wt={wt} N={ncols}: B3(A)={dim_A}, B3(A')={dim_Ap}, ker={dim_A-dim_Ap} ({dt:.2f}s)", flush=True)
        out.append({
            "n": n,
            "deg": deg,
            "weight": list(wt),
            "words": ncols,
            "arith": "mod_p_2primes",
            "dim_B3_A": dim_A,
            "dim_B3_Aprime": dim_Ap,
            "ker_dim": dim_A - dim_Ap,
            "pred_B3_A": pred_A,
            "diff": dim_A - pred_A,
            "note": note,
        })
    manifest = {
        "schema_version": 1,
        "primes": [p1, p2],
        "large_dimension_table": out,
    }
    out_path = Path("results/large_sectors_manifest.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}.")


if __name__ == "__main__":
    main()
