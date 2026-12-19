# Bond-Jordan Symplectic Quotient $B_3(A'_{2n})$ Verification Repo

Companion verification repository for the paper:

> **Nonvanishing of the Distinguished $Y$-Vectors, Endpoint Structure, and Comparison with Bond and Jordan's Conjecture on $B_3(A'_{2n})$**
> Lluis Eriksson (December 2026)

Main results on **Bond and Jordan (J. Pure Appl. Algebra 217, 2013, 689-699, arXiv:1111.2316)**:

1. **Universal nonvanishing of $Y^{(k)}$ (all $n \ge 3$, odd $1 \le k \le n - 2$):** refutes Bond and Jordan's claim that $\bar{y}_{k,0}$ is divisible by $\omega$ via the universal homomorphism $\Theta_k : A'_{2n} \to C \otimes \Lambda(z_0,\dots,z_{k+1})$ with $\ell(\Theta_k(Y^{(k)})) = -k(k+1)\,2^{(k+1)/2} \neq 0$, and refutes the remark for $2n = 6$ via $\ell_y(Y^{(1)}) = -2$ and exact $\mathbb{Q}$ dimensions $\dim B_3(A_6) = 16$, $\dim B_3(A'_6) = 15$ (weight $(1,1,0)$, degree $4$).
2. **Nonvanishing of $v_{k,0}$ and $\bar{z}_{1,0}^{\mathrm{lift}}$** (with exact all-$n$ derivative proof $\partial_\ell \bar{z}_{1,0}^{\mathrm{lift}} = \mp 6[x_{\ell\pm n},\omega]$ and $\ell_z(\bar{z}_{1,0}^{\mathrm{lift}}) = -4$).
3. **Exact vanishing identities and sign corrections:** image of $X_k$ vanishes (all odd $1 \le k \le n$); corrected primitive generator $\mathbf{z}_k = \omega \wedge q_{k-1}^+ + (n-k+2)\,y \wedge a_{k-1}$ with exact Feigin-Shoikhet-Jacobi identity $[w_k, \omega] = \phi_0(1 \otimes d\eta_k)$; canonical Euler-primitive Fedosov sum in $L_3(A_{2n}) \cap \langle\omega\rangle$ for even $n \ge 2$.
4. **Refutation of Bond and Jordan Theorem 2.6:** $\mathcal{F}_{(1^n)}$ has length at least $3$ ($0 \subsetneq X_n \subsetneq \ker(dd_-) \subsetneq \mathcal{F}_{(1^n)}$).
5. **Exact comparison table vs. Conjecture 1.9** (explicitly noting $Y_{k-2}/X_{k-2} \cong X_{k-1} \cong Z_k/X_k$ and stating conditional assumptions for $n \ge 4$).

## Verification Layers

| Layer | Command | Scope |
|---|---|---|
| Exact zero-float Python | `python scripts/verify_zero_float.py` | Branching ($n=2..5$), $L_4(C \otimes E)$ parity check, $\Theta_k$ ($k=1,3,5,7$), exact $\mathbb{Q}$ functionals $\ell_y, \ell_z$, exact derivative checks, primitive $\mathbf{z}_k$ identities (7 pairs), Euler-primitive Fedosov sums ($n=2,4,6$), $(n,k)=(3,3)$ two-prime scaling check, first 11 rows of Table 4 (9 exact $\mathbb{Q}$, 2 two-prime mod $p_1, p_2$) |
| Large degree-6 sectors | `python scripts/verify_large_sectors.py` | Exact `int64` arithmetic mod $10^9+7$ and $10^9+9$ for the last 3 rows of Table 4 (`DIFF=0`; note $\operatorname{rank}_{\mathbb{F}_p} \le \operatorname{rank}_{\mathbb{Q}}$) |
| 50-digit interval check | `python scripts/hp_check.py` | Redundant `mpmath.iv` check of ratios, nonvanishing bounds, and differences |
| Unit & AST hygiene tests | `pytest -W error` | AST `(0,0,0)` zero-float check, manifest consistency, Lean hygiene |
| LaTeX parity | `python scripts/check_tex_parity.py` | Parses Tables 3 and 4 directly against the manifests |
| Pure-`Init` Lean 4.36.0 | `cd lean && lake build BondJordanB3 AuditAxioms && lake env leanchecker --fresh BondJordanB3` | 21 subsidiary algebraic/combinatorial/lattice theorems (`warningAsError=true`, axioms $\subseteq$ `{propext, Quot.sound}`, no Mathlib) |
| Integrity | `sha256sum -c SHA256SUMS` | LF-normalized SHA-256 checksums |

## License

MIT License (see `LICENSE`).
