# Formalization of Carroll–Ortega-Cerdà, *Configurations of balls in Euclidean space that Brownian motion cannot avoid* (2007)

A Lean 4 / Mathlib formalization of

> T. Carroll, J. Ortega-Cerdà, *Configurations of balls in Euclidean space that Brownian motion cannot avoid*, Ann. Acad. Sci. Fenn. Math. **32** (2007), 223–234. MR2297888.

Page numbers are those of the journal. The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

Disjoint closed balls `B̄(cₙ, rₙ)` in `ℝᵈ`, `d ≥ 3`, are *avoidable* if Brownian motion starting at `0` has a positive probability of never hitting any of them. The paper relates this to
the convergence of `∑ (rₙ/|cₙ|)^(d-2)`.

| Paper | Lean (namespace `UB`) |
|---|---|
| **Proposition 1**: if `∑ (rₙ/\|cₙ\|)^(d-2) < ∞`, the balls are avoidable | `proposition1`, `proposition1_brownian` |
| Lemma 1, with the constant of the paper | `lemma1` |
| **Theorem 1**: for separated centres and `rₙ^(d-2) \|cₙ\|² ≤ M`, avoidable implies `∑ (rₙ/\|cₙ\|)^(d-2) < ∞` | `theorem1`, `theorem1_brownian` |
| Remark p. 228: centres on a subspace of dimension `d-1`, `d-2`, `d-3`; the string of beads | `theorem1_hyperplane`, `theorem1_codim_two`, `avoidableFrom_codim_three`, `beads_avoidableFrom_iff` |
| **Theorem 2**: regularly located balls are avoidable iff `∫^∞ r φ(r)^(d-2) dr < ∞` | `theorem2`, `theorem2_brownian`, `summable_iff_integrableOn` |
| Lemma 2 | `lemma2` |
| Remark p. 231: the same with a metric `ψ` | `avoidableFrom_iff_integrableOn_psi` |
| Akeroyd's question (p. 224): unavoidable balls with `∑ (rₙ/\|cₙ\|)^(d-1)` as small as we want | `exists_unavoidable_small_solid_angle` |
| Proposition 2 and **Theorem 3**: separated avoidable balls with `∑ (rₙ/\|cₙ\|)^(d-2) = ∞` and `rₙ^(d-2)\|cₙ\|² ≤ f(\|cₙ\|)` | `proposition2`, `theorem3` |
| Lemma 3 and **Proposition 3** (Rosay): the union of two avoidable closed sets is avoidable | `lemma3`, `proposition3` |
| Harmonic measure of a sphere; in the plane one disk hides infinity (pp. 223–224) | `harmonicMeasure_closedBall`, `harmonicMeasure_closedBall_two` |
| Avoidable iff infinity has positive harmonic measure (p. 223) | `avoidableFrom_iff_exists_harmonic` |
| **Harmonic measure is the hitting probability of Brownian motion** | `brownian_hitting_probability`, `avoidableFrom_iff_brownian` |

All definitions used in these statements are in [`UnavoidableBalls/Defs.lean`](UnavoidableBalls/Defs.lean), which imports only Mathlib. Harmonic measure is defined by the method of Perron, Wiener and
Brelot (the infimum of the upper functions). That it is the hitting probability is proved for locally finite families of closed balls, for every Brownian motion in the sense of Mathlib's
`IsBrownianReal` with independent coordinates. No result from the literature is assumed.

**Not formalized**
- The existence of Brownian motion. Mathlib has the definition only; the theorems with `_brownian` hold for every Brownian motion.
- For the general closed sets of Lemma 3 and Proposition 3, the equality of harmonic measure and hitting probability, and the description of avoidable sets by functions equal to `1` quasi-everywhere on the boundary (pp. 233–234).
- On p. 224, the configuration of balls evenly spaced on spheres (we use lattice points), and the comparison of the solid angle with `(r/|c|)^(d-1)`: the theorem is about the sum.

## What the formalization found

All the numbered statements of the paper are correct. [`NOTEBOOK.md`](NOTEBOOK.md) has 29 entries; the main ones:

- **An error in the proof of Theorem 3, repairable** (N-08): the radii are chosen with `f(m_n)`, but the centres are closer to the origin than `m_n`, so that the bound by `f(|cₙ|)` may fail. `f(m_n/4)` works.
- **Gaps** (N-04, N-13 to N-16): annuli left out of two counting arguments, the distance to the other centres in Lemma 2, the case of a large `ψ` in the Remark on p. 231, the position of the clusters in Theorem 3.
- **Simplification** (N-06): one criterion gives Theorems 1 and 2. Theorem 2 needs neither Theorem 1 nor Lemma 2, and Lemma 2 follows from it.
- **No Markov property is needed for the theorems on harmonic measure**: the recursion `P_{j+1} ≤ Q_j P_j` is replaced by one for upper functions, with the maximum principle only.

A corrected version of the paper is [`fixed/unavoidable_balls_fixed.pdf`](fixed/unavoidable_balls_fixed.pdf).

## Status

**No `sorry`.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, and have no hypothesis from the literature. The 24 theorems of
[`comparator/statements.lean`](comparator/statements.lean) are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file
[`UBChallenge.lean`](UBChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). The library (5417 lines, 15 files) builds without warnings with the Mathlib standard linter set, and
`#lint` reports no error; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md) for the quality pass.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (subharmonic functions, Dirichlet problem, Harnack's inequality and convergence theorem, mean value property).

```sh
lake exe cache get
lake build UnavoidableBalls   # the Tau Ceti modules used are compiled on the first build
```

## Repository

| Path | Content |
|---|---|
| `UnavoidableBalls/` | the formalization, one file per module (`blueprint/README.md`, §3) |
| `UBChallenge.lean`, `UBSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design, one detailed proof document per module, quality pass |
| `reviews/` | independent reviews: paper audit (rv0), scaffold (rv1, rv2) |
| `NOTEBOOK.md` | errors, gaps, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (55 changes; the TeX and the red-marked version are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by Claude Opus 5.6, implementation by Claude Sonnet. License: Apache-2.0.
