"""Check parity between paper/main.tex tables/values and results/verification_manifest.json."""

import json
from pathlib import Path
import re
import sys


REPO = Path(__file__).resolve().parent.parent


def parse_env_block(tex, label):
    pattern = re.compile(
        r"\\begin\{table\}(?:(?!\\end\{table\}).)*?\\label\{" + re.escape(label) + r"\}.*?\\end\{table\}",
        re.DOTALL,
    )
    m = pattern.search(tex)
    assert m, f"Could not find table with label {label}"
    return m.group(0)


def parse_tabular_rows(block):
    m = re.search(r"\\begin\{tabular\}\{[^}]+\}(.*?)\\end\{tabular\}", block, re.DOTALL)
    assert m, "Could not find tabular environment"
    body = m.group(1)
    rows = []
    for raw_line in body.split(r"\\"):
        line = raw_line.strip()
        line = re.sub(r"\\(hline|toprule|midrule|bottomrule)\b", "", line).strip()
        if not line or "&" not in line:
            continue
        cells = [c.strip() for c in line.split("&")]
        rows.append(cells)
    return rows


def clean_int(s):
    s = s.replace("$", "").replace("{", "").replace("}", "").replace(",", "").strip()
    return int(s)


def main():
    tex_path = REPO / "paper" / "main.tex"
    tex = tex_path.read_text(encoding="utf-8")
    manifest = json.loads((REPO / "results" / "verification_manifest.json").read_text(encoding="utf-8"))

    # 1. Forbidden dashes / tilde in author name
    for bad in ("\u2013", "\u2014"):
        assert bad not in tex, f"Forbidden Unicode dash found in main.tex: {repr(bad)}"
    # Allow LaTeX comments? Still check non-comment lines for "--"
    for idx, line in enumerate(tex.splitlines(), 1):
        code = line.split("%", 1)[0]
        # Allow CLI flags like --fresh inside \texttt{...}
        code_prose = re.sub(r"\\texttt\{[^}]*\}", "", code)
        assert "--" not in code_prose, f"Forbidden '--' on line {idx}: {line}"
    assert "Llu\\'is" not in tex and "Lluís" not in tex, "Author name must be 'Lluis Eriksson' without accent"
    assert "Lluis Eriksson" in tex

    # 2. Check Theta_k table parity (tab:theta-yk)
    theta_block = parse_env_block(tex, "tab:theta-yk")
    theta_rows = parse_tabular_rows(theta_block)[1:]  # skip header
    exp_theta = manifest["theta_yk_evaluations"]
    assert len(theta_rows) == len(exp_theta), (len(theta_rows), len(exp_theta))
    for cells, rec in zip(theta_rows, exp_theta):
        k_tex = clean_int(cells[0])
        scale_tex = clean_int(cells[1])
        ell_tex = clean_int(cells[5])
        assert k_tex == rec["k"], (cells, rec)
        assert scale_tex == rec["scale"], (cells, rec)
        assert ell_tex == rec["ell_value"], (cells, rec)

    # 3. Check exact dimension parity table (tab:dims)
    large = json.loads((REPO / "results" / "large_sectors_manifest.json").read_text(encoding="utf-8"))
    dim_block = parse_env_block(tex, "tab:dims")
    dim_rows = parse_tabular_rows(dim_block)[1:]  # skip header
    exp_dims = list(manifest["dimension_table"]) + list(large["large_dimension_table"])
    assert len(dim_rows) == len(exp_dims), (len(dim_rows), len(exp_dims))
    for cells, rec in zip(dim_rows, exp_dims):
        n_tex = clean_int(cells[0])
        deg_tex = clean_int(cells[1])
        wt_tex = [int(x.strip()) for x in cells[2].replace("$", "").replace("(", "").replace(")", "").split(",")]
        words_tex = clean_int(cells[3])
        dim_a_tex = clean_int(cells[4])
        dim_ap_tex = clean_int(cells[5])
        ker_tex = clean_int(cells[6])
        assert n_tex == rec["n"]
        assert deg_tex == rec["deg"]
        assert wt_tex == rec["weight"]
        assert words_tex == rec["words"]
        assert dim_a_tex == rec["dim_B3_A"]
        assert dim_ap_tex == rec["dim_B3_Aprime"]
        assert ker_tex == rec["ker_dim"]
        assert dim_a_tex - dim_ap_tex == ker_tex

    # 4. Check key scalars in text
    assert f"\\ell_y(Y^{{(1)}}) = {manifest['two_term_functionals']['y10_n3_ell_value']}" in tex
    assert f"\\ell_z(\\bz_{{1,0}}^{{\\mathrm{{lift}}}}) = {manifest['two_term_functionals']['z10_n2_ell_value']}" in tex
    assert "\\text{axiom-free}" not in tex.lower()
    assert "axiom-free" not in tex.lower()
    assert "completely self-contained analytical proof" not in tex.lower()

    print(
        f"PARITY OK: {len(theta_rows)} Theta_k rows, {len(dim_rows)} dimension rows, "
        "zero forbidden dashes, author clean, honesty guardrails verified."
    )


if __name__ == "__main__":
    sys.exit(main())
