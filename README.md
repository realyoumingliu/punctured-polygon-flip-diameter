# The Exact Flip-Graph Diameter of Every Once-Punctured Convex Polygon

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25399974.svg)](https://doi.org/10.5281/zenodo.25399974)

**Author:** Youming Liu  
**Preprint (Zenodo DOI):** [10.5281/zenodo.25399974](https://doi.org/10.5281/zenodo.25399974) (Concept DOI: [10.5281/zenodo.25399973](https://doi.org/10.5281/zenodo.25399973))

## Main Results

1. **Theorem 1 (Exact Diameter).** For every integer $m \ge 4$, every strictly convex $m$-gon $P = (v_0, \dots, v_{m-1}) \subset \mathbb{R}^2$, and every general-position interior point $p \in \operatorname{int}(P)$ (no two vertices of $P$ are collinear with $p$), the diagonal flip graph $\mathcal{F}(P^\star)$ of $P^\star = \{v_0, \dots, v_{m-1}, p\}$ has exact diameter
   $$\operatorname{diam}(\mathcal{F}(P^\star)) = 2m - 6.$$
   This completely closes the gap between the universal lower bound $2m - 12$ (and existential lower bound $2m - 8$) and the upper bound $2m - 6$ of Parlier and Pournin (*Annals of Combinatorics* **22**(3), 2018, pp. 619–640).

2. **Theorem 2 (Sharpness of General Position).** For every $m \ge 4$, placing $p = (v_0, v_2) \cap (v_1, v_3)$ at the intersection of two adjacent-ear diagonals forces $\operatorname{diam}(\mathcal{F}(P^\star)) = 0$ for $m = 4$ and $\operatorname{diam}(\mathcal{F}(P^\star)) \le 2m - 7 < 2m - 6$ for all $m \ge 5$.

## Repository Layout

- [`paper/conj1_exact_diameter.pdf`](paper/conj1_exact_diameter.pdf) — Complete 9-page preprint PDF
- [`paper/conj1_exact_diameter.tex`](paper/conj1_exact_diameter.tex) — Full LaTeX source
- [`PuncturedFlip/`](PuncturedFlip/) — Zero-`sorry` Lean 4 + Mathlib formalization (1,927 lines across 5 modules, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):
  - `PuncturedFlip/OddCentral.lean` — Explicit modular-sum zigzags `outerTrisA`/`outerTrisB`, pure outer-triangle 2-cochain `fVal`, `outer_quad_lipschitz`, `odd_central_explicit_lower_bound`, `odd_central_property_B`
  - `PuncturedFlip/RealDichotomy.lean` — Real $\mathbb{R}^2$ `ConvexPuncture m`, `ray_sign_monotone`, `oppDist_step_ge`, `real_dichotomy`, `odd_central_inPosTri_iff`, `deleteZeroOppRay`
  - `PuncturedFlip/Geometry.lean` — `orient_plucker`, `slide_preserves_inPosTri`, `blocking_lift_plus_two`, `wheel_diameter_upper_bound`, `collinear_sharpness_upper_bound`
  - `PuncturedFlip/BaseCase4.lean` — Real $\mathbb{R}^2$ $m = 4$ exact diameter `2`, Property $\mathcal{B}$, and collinear counterexample (`diam = 0`)
  - `PuncturedFlip/Main.lean` — `lift_preserves_property_B` and master induction `conj1_exact_diameter`

## Citation

```bibtex
@misc{liu2026exactflipdiameter,
  author       = {Youming Liu},
  title        = {The Exact Flip-Graph Diameter of Every Once-Punctured Convex Polygon},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25399974},
  url          = {https://doi.org/10.5281/zenodo.25399974}
}
```
