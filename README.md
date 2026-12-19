# Bond-Jordan Symplectic Quotient $B_3(A'_{2n})$ Resolution

Companion verification repository for the paper:

> **Resolution of Bond and Jordan's Conjecture on the Third Lower Central Series Quotient of the Symplectic Quotient of a Free Algebra**
> Lluis Eriksson (December 2026)

This work disproves **Bond and Jordan (J. Pure Appl. Algebra 217, 2013, 689-699, arXiv:1111.2316), Conjecture 1.9** (and refutes the accompanying remark for $2n = 6$) for every $n \ge 3$ via two independent all-dimension mechanisms, while confirming Conjecture 1.9 for $n = 2$ ($2n = 4$):

1. **Omitted factors $Y_k/X_k$** survive with exact multiplicity $1$ for all $n \ge 3$ and all odd $1 \le k \le n - 2$ (certified by the universal homomorphism $\Theta_k : A'_{2n} \to C \otimes \Lambda(z_0,\dots,z_{k+1})$ with $\ell(\Theta_k(Y^{(k)})) = -k(k+1) 2^{(k+1)/2} \neq 0$, and at $n=3,k=1$ by $\ell_y(\bar{y}_{1,0}) = -2$).
2. **Spurious factors $Z_k/X_k$** vanish in $B_3(A'_{2n})$ for all $n \ge 4$ and all odd $3 \le k \le n - 1$ (and $\mathcal{F}_{(1^n)}/X_n$ vanishes for odd $n \ge 3$) via a Fedosov commutator and associative Jacobi identity.

For $n = 2$, $n = 3$, and all odd $n \ge 5$, every composition factor of $B_3(A'_{2n})$ is completely determined with exact multiplicity $1$. For even $n \ge 4$, every factor is determined except the single boundary candidate $\mathcal{F}_{(1^{n-1})}/T_{n-1}$ (either present with multiplicity $1$ or absent).

## Verification Layers

| Layer | Command | Scope |
|---|---|---|
| Exact zero-float Python | `python scripts/verify_zero_float.py` | Branching ($n=2..5$), $L_4(C \otimes E)$ parity check, $\Theta_k$ ($k=1,3,5,7$), exact $\mathbb{Q}$ functionals $\ell_y, \ell_z$, $z_k$ form identities, Fedosov checks, 11 dimension sectors (9 exact $\mathbb{Q}$, 2 two-prime mod $p_1, p_2$) |
| Large degree-6 sectors | `python scripts/verify_large_sectors.py` | Exact `int64` arithmetic mod $10^9+7$ and $10^9+9$ for the 3 largest degree-6 sectors (`DIFF=0`) |
| 50-digit interval check | `python scripts/hp_check.py` | Redundant `mpmath.iv` check of ratios, nonvanishing bounds, and differences |
| Unit & AST hygiene tests | `pytest -W error` | AST `(0,0,0)` zero-float check, manifest consistency, Lean hygiene |
| LaTeX parity | `python scripts/check_tex_parity.py` | Parses Table 2 and Table 3 directly against `results/verification_manifest.json` |
| Pure-`Init` Lean 4.36.0 | `cd lean && lake build BondJordanB3 AuditAxioms && lake env leanchecker --fresh BondJordanB3` | 20 theorems (`warningAsError=true`, axioms $\subseteq$ `{propext, Quot.sound}`, no Mathlib) |
| Integrity | `sha256sum -c SHA256SUMS` | LF-normalized SHA-256 checksums |

## Scope Note

Lean 4.36.0 formalizes the core associative Jacobi identity, degree-4 word-reversal cancellation, symplectic non-adjacency certificates, $C[1,1,1]$ / $\Theta_k$ algebraic identities, differential-form coefficient cancellation, and $\mathcal{F}_{(1^k)}$ submodule lattice elimination. It does **not** formalize the full representation theory of $H_{2n}$, the Feigin-Shoikhet isomorphism, or the Arbesfeld-Jordan theorem; those classical results are cited from the literature.

## License

MIT License (see `LICENSE`).
