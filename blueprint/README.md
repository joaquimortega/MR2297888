# Blueprint: Configurations of balls that Brownian motion cannot avoid (MR2297888)

Paper: `literature/vol32pp223-234.pdf` (authoritative; pp. 223–234). TeX: `literature/arXiv-math-0601632v1.tex` (an earlier version).
Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, Tau Ceti `b1f62893` (`.lake/packages/TauCeti`; search it first). Namespace `UB`.

## 1. Scope
Everything the paper proves, in `ℝᵈ`, `d ≥ 3`:
* Proposition 1; Lemma 1 with its constant and Theorem 1; the Remark on p. 228 (centres on a subspace of dimension `d-1`, `d-2`, `d-3`; the string of beads);
* Theorem 2, Lemma 2 and the Remark on p. 231 (`ψ`-regularly located balls);
* the answer to Akeroyd's question (p. 224), Proposition 2 and Theorem 3;
* the addendum: Lemma 3 and Proposition 3, for closed sets;
* the harmonic measure of a sphere (p. 224) and the fact that a disk hides infinity in the plane (p. 223);
* **Brownian motion**: the harmonic measure used in the statements is the hitting probability of Brownian motion (`Mathlib`'s `IsBrownianReal` in each coordinate, independent coordinates).

Not formalized: the description of avoidable sets by functions equal to `1` quasi-everywhere on the boundary (p. 233–234; upper functions are used instead) and the equality of the harmonic measure with the hitting probability for the general closed sets of the addendum (it is proved for locally finite balls), the configuration of balls on spheres of p. 224 (replaced by lattice points), the comparison of the solid angle with `(r/|c|)^(d-1)`,
the existence of Brownian motion (the theorems hold for every Brownian motion; Mathlib has the definition only).

## 2. Route, and where it differs from the paper
* **Definition.** `harmonicMeasure D A x` is the Perron–Wiener–Brelot harmonic measure: infimum of the upper functions. It makes sense for all closed sets, so the addendum has the same definition as the rest.
* **No Markov property.** `P_{j+1} ≤ Q_j P_j` is replaced by a recursion for `sup (1 - v)`, `v` an upper function (M05). Only the maximum principle is used. Brownian motion appears only in M11.
* **One criterion** (`not_avoidableFrom_of_not_summable`) gives Theorem 1, its variants, Lemma 2 and Theorem 2. If the sum `u` over the annulus `j` is at most `K_j` on the balls, then `1 - Q_j ≥ c σ_j/K_j`.
  For regularly located balls we use the smaller radii `φ(2^{j+1})` in the annulus `j`; then `K_j = 1 + Cσ_j`, so Theorem 2 does not need Lemma 2 nor the alternative between bounded and unbounded `r²φ^(d-2)`.
* **Clusters** (M08) are cubes of the lattice; the lower bound of `u` on a cluster uses only its diameter.

## 3. Modules
| Module | File | Content | Uses |
|---|---|---|---|
| — | `Defs` | definitions of the statements (only Mathlib) | |
| M01 | `Superharmonic` | superharmonic functions, comparison, harmonic measure, base point | |
| M02 | `Kernel` | `∑ (rₙ/\|x-cₙ\|)^(d-2)`, one ball | M01 |
| M03 | `Geometry` | counting, local finiteness, connectedness | |
| M04 | `Summable` | Proposition 1 | M01–M03 |
| M05 | `Annuli` | comparison in an annulus, iteration, criterion | M01, M02 |
| M06 | `TheoremOne` | Lemma 1, Theorem 1, Remark p. 228 | M03–M05 |
| M07 | `Regular` | Theorem 2, Lemma 2, Remark p. 231 | M03–M05 |
| M08 | `ExamplesLattice`, `Examples` | lattice points and clusters; Akeroyd's question, Proposition 2, Theorem 3 | M02, M03, M04, M06 |
| M09 | `Addendum` | Lemma 3, Proposition 3 | M01 |
| M10 | `Exhaustion` | Dirichlet problems, `ω` is harmonic with boundary values `1` | M01–M03 |
| M11 | `BrownianIncrements`, `Brownian`, `Main` | hitting probability; the theorems for Brownian motion | M10, M04, M06, M07 |

Every module can be implemented independently: use the statements of the others as black boxes.
