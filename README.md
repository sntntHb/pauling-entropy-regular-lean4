# Unconditional Validity of Pauling's Residual Entropy Estimate for Regular Simple Graphs (`ORB-PHYS-62`)

[![Verify Lean 4](https://github.com/sntntHb/pauling-entropy-regular-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/pauling-entropy-regular-lean4/actions/workflows/verify.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24716254.svg)](https://doi.org/10.5281/zenodo.24716254)
[![Unsolved Science PR #3422](https://img.shields.io/badge/unsolved--science-PR%20%233422-blue)](https://github.com/Okidoki9903/unsolved-science/pull/3422)

- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24716254](https://doi.org/10.5281/zenodo.24716254) ([Record 24716254](https://zenodo.org/records/24716254))
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24716253](https://doi.org/10.5281/zenodo.24716253)

A **self-contained pure Lean 4 (`v4.36.0`) core formalization** and standalone mathematical paper resolving **ORB-PHYS-62** inside OpenProblemBench (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)): proving **Conjecture 1.1** of Hasheminezhad, Isaev, McKay, and Zhang ([`arXiv:2509.20671`](https://arxiv.org/abs/2509.20671)) **unconditionally** — without any assumptions on short trails, adjacency eigenvalues, girth, or Cartesian-product structure:

$$0 \le \rho(G) - \widehat{\rho}(G) = O\!\left(\frac{\log d}{d^{1/14}}\right) = o(1) \qquad (d(n)\text{ even},\; d(n) \to \infty).$$

---

## Proof Overview

1. **Exact Eulerian-Partition Representation & Hölder Splitting ($`k = \lfloor d^{1/14}\rfloor`$, $`L = \binom{k}{2}`$):**
   Writing $`\mathrm{EO}(G)((d/2)!)^n = \sum_{P \in \mathcal{P}(G)} 2^{|\mathcal{T}(P)|}`$ splits $`|\mathcal{T}(\mathbf{P})| = L_k(\mathbf{P}) + S_k(\mathbf{P})`$ via Hölder's inequality ($`\frac{2}{7} + \frac{5}{7} = 1`$). Since $`L_k(\mathbf{P}) \le 2 Y(U)`$ for an explicit hitting subset $`U \subseteq V(G)`$ of size $`\lfloor n/k \rfloor`$, choosing $`\lambda = 7\log 2`$ bounds $`\mathbb{E}[2^{\frac{7}{2} L_k(\mathbf{P})}] \le \mathbb{E}[e^{\lambda Y(U)}] = \exp(O(n d^{-1/14}\log d))`$.
2. **Stratified Potential-Drop Switching Bound on $`S_k(\mathbf{P})`$:**
   Inverse $`\ell`$-switchings $`P \to P'`$ are stratified by the actual drop $`r = S_k(P) - S_k(P')`$:
   - **Range 1 ($`r \le 20`$):** Universal simple-graph count $`n d^{\ell - 1}`$ yields $`\hat{\alpha}(e) \le 4^{-20}`$ above $`M_0 = \lceil 2^{45} n L^3 / d \rceil = O(n d^{-4/7})`$.
   - **Range 2 ($`r \ge 21`$):** Destroying $`r`$ short trails destroys $`T`$ plus $`s \ge r - 1`$ edge-disjoint short trails $`R_j`$ occupying disjoint proper non-empty visit subsets $`I_j \subsetneq \mathbb{Z}/\ell\mathbb{Z}`$. Their intact $`P'`$-segments induce a non-self-loop multigraph $`H_{\mathrm{rem}}`$ on the $`\ell`$ edge-nodes of $`T`$ with max degree $`\le 2`$ and a deleted-edge-node acyclic forest $`F^*`$ of size $`F \ge \lceil s/2\rceil - 2 \ge (r-5)/2 \ge 8`$. Because every root has $`k(r_a) \in \{1,2\}`$ and every non-root has $`k(u) \in \{0,1\}`$, there are at most $`2^t \cdot 2^F \le 4^F`$ BFS child-count sequences, yielding lossless reconstruction of $`T`$ from $`P'`$ with $`\hat{\alpha}(e) \le 4^{-r}`$ whenever $`128 L^6 \le d`$.
   - **Tail & Moment:** Applying `switching_potential_theorem` gives $`\Pr(S_k(\mathbf{P}) > M) \le 2 \cdot 4^{-(M - M_0)}`$, and $`(27/10)^5 > 2^7 \cdot 10^5`$ yields $`\mathbb{E}[2^{\frac{7}{5} S_k(\mathbf{P})}] \le 23 (27/10)^{M_0} = \exp(O(n d^{-4/7}))`$.

---

## Verification in Lean 4 & Python

In [`PaulingEntropy.lean`](PaulingEntropy.lean) (1,724 lines, **292 audited declarations**, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

| Lean Theorem | Formalized Content |
|---|---|
| `switching_potential_theorem` | Exact `NNRat` potential-drop switching bound for finite coloured directed multigraphs |
| `sum_cnt_tail_bound`, `two_pow_seven_fifths_le`, `w27_q4_geom_constant` | Exact tail-to-moment bound $`\sum c_m (27/10)^m \le 23 N_{\mathrm{tot}}(27/10)^{M_0}`$ |
| `exists_boundary_visit`, `exists_non_loop_segment` | Cyclic boundary lemma guaranteeing non-self-loop $`H_{\mathrm{rem}}`$ edges for every destroyed $`R_j`$ |
| `deg_le_two_forest_bound`, `deleteVertex_forest_bound` | Max-degree-2 greedy forest bound $`|E| \le 2|F|`$ and vertex-deletion bound $`|E| \le 2|F^*| + 4`$ |
| `bernoulli_sub_mul_ge`, `range1_hatAlpha_bound`, `range2_hatAlpha_bound` | Exact Bernoulli & Range 1 / Range 2 switching-ratio bounds $`\hat{\alpha}(e) \le 4^{-r}`$ |
| `eo_partition_double_counting`, `c4_eo_exact`, `k4_eo_zero` | Double-counting identity $`\mathrm{EO}(G) A = \sum_P 2^{T(P)}`$ & kernel-verified counts |

The independent pure-stdlib Python verifier [`verify_all.py`](verify_all.py) passes all **126 checks** across exact double counting, excursion distributions, 99 lossless BFS trail reconstructions on $`4 \times K_{19}`$-linked / $`K_{33}`$ / $`K_{20,20}`$, asymptotic `Fraction` ratio checks up to $`d=10^{30}`$, adversarial irregular/multigraph counterexamples, and exact switching LP checks.

## Repository Contents

- [`PaulingEntropy.lean`](PaulingEntropy.lean) — Self-contained pure Lean 4 (`v4.36.0`) formalization.
- [`verify_all.py`](verify_all.py) — Independent pure-stdlib Python verifier (`126` checks passed, exit code 0).
- [`paper/pauling_entropy_regular.tex`](paper/pauling_entropy_regular.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Verification

```bash
lean PaulingEntropy.lean
python verify_all.py
```

## License

MIT License. See [`LICENSE`](LICENSE).
