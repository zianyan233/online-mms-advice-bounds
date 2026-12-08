# Tightened Bounds for Online Maximin Share Allocations with Advice

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24963161.svg)](https://doi.org/10.5281/zenodo.24963161)

Yuanhongde Wang · December 8, 2026 · cs.GT · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [End-to-end Lean audit](lean/END_TO_END_AUDIT.md) · [Build status](BUILD_STATUS.txt)

This repository establishes four tightened bounds in online maximin share (MMS) fair division with advice, following up the concurrent preprints of Berlin, Eden, and Feldman (`arXiv:2611.40073v1`) and Chen and Zhu (`arXiv:2612.05266v1`):

1. **Deterministic two-agent goods upper bound ($5/8 < 12/19$):** An explicit finite adaptive arrival tree (102 leaves on the canonical branch, 204 with reflection, maximum length 26, exact share $M=64$) forces every deterministic online allocator to leave at least one agent with value at most $40 = (5/8) \cdot 64$, even if the horizon is disclosed.
2. **Oblivious expected full-MMS count ($1$ for $n=2$, $2$ for $n=3$):** Against an oblivious adversary with identical rows, exact share advice, totals, and horizon disclosed, the optimal worst-case expected number of full-MMS recipients is exactly $1$ for $n=2$ and $2$ for $n=3$, and at most $\min\{n-1, \frac{31}{36}n + O(1)\}$ for general $n$. Against a decision-observing adversary, the optimal expected realized minimum equals $G_n$ for every finite $n$.
3. **Queue-weighted interval-advice algorithm ($47/17$ constant):** Under interval advice $0 \le L_i \le \mu_i^g \le U_i \le Q L_i$, a queue-weighted four-rule allocator guarantees
   $$R_n(Q) \ge \max\left\{\frac{a_n}{Q},\; \frac{1}{1 + (47/17)(n-1)\sqrt{Q}}\right\}$$
   for every $n \ge 2$ and $Q \ge 1$ (improving the denominator coefficient $3$ to $47/17$), with sharper constants $27/10, 68/25, 41/15, 11/4$ for $n=2,3,4,5$.
4. **Sharp chore removal threshold:** For partial-information chores with $k < n$ known shares and normalized known singletons bounded by $\sigma \in (0, 1]$, the exact uniform cap at which the removal algorithm of Chen and Zhu completes on all valid inputs is $b_\sigma(j) = [n + (j - 1 - d)\sigma]/j$, where $d = \min(n-j, j-1)$ (specializing to $\max(n/j, 2 - 1/j)$ at $\sigma = 1$).

## Reproduce the checks

Run the Python verifier from the repository root (standard library only):

```bash
set -o pipefail
OPENBLAS_NUM_THREADS=1 python3 -B scripts/verify.py | diff -u scripts/results.txt -
```

An empty diff with exit status `0` confirms all finite tree, linear programming, chore threshold, and interval certificates against [expected output](scripts/results.txt).

Type-check the end-to-end Lean 4 formalization under Lean 4.36.0 + Mathlib with warnings treated as errors:

```bash
lake env lean -DwarningAsError=true lean/EndToEnd.lean
```

See [lean/END_TO_END_AUDIT.md](lean/END_TO_END_AUDIT.md) and [lean/end_to_end_verification.log](lean/end_to_end_verification.log) for the theorem mapping, axiom checks, and verification scope.

Rebuild the manuscript PDF from `paper/`:

```bash
(cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex && bibtex main && pdflatex -interaction=nonstopmode -halt-on-error main.tex && pdflatex -interaction=nonstopmode -halt-on-error main.tex)
```

## Licensing

- The manuscript and its TeX sources in `paper/` are © 2026 Yuanhongde Wang and licensed under [CC BY 4.0](paper/LICENSE).
- The verification scripts, Lean 4 formalization, and accompanying documentation are licensed under the [MIT License](LICENSE).
