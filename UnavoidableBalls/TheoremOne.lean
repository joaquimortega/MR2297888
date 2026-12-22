/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Summable
public import UnavoidableBalls.Annuli

/-!
# Lemma 1, Theorem 1 and the remarks on hyperplanes

`UB.lemma1` is the estimate (3.2) with the constant of the paper. Theorem 1 follows from the
criterion of `UnavoidableBalls.Annuli`, and so do the variants for centres on an affine subspace
(Remark on p. 228).
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r : ι → ℝ}

/-- **Lemma 1**, in the form (3.2). Let the centres satisfy `|cₙ - cₘ| ≥ 2ε` and
`rₙ^(d-2) |cₙ|² ≤ M`, let `I` consist of the `n` with `ε 2^(m-1) < |cₙ| ≤ ε 2ᵐ`, and let
`R = ε 2^(m-1)`. For `x` on the sphere `S(0, R)`, outside the balls with index in `I`, the harmonic
measure of these balls in `B(0, 16R)` is at least `(2^(d-1) C)⁻¹ ∑_{n ∈ I} (rₙ / |cₙ|)^(d-2)`, where
`C = 1 + 4^(d+3) M ε^(-d)`. -/
theorem lemma1 (hd : 3 ≤ d) (h : IsBallConfiguration c r) {ε M : ℝ} (hε : 0 < ε)
    (hsep : ∀ n m, n ≠ m → 2 * ε ≤ dist (c n) (c m)) (hM : ∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ M)
    (m : ℕ) (I : Finset ι) (hI : ∀ n, n ∈ I ↔ ε * 2 ^ m / 2 < ‖c n‖ ∧ ‖c n‖ ≤ ε * 2 ^ m)
    {x : Space d} (hx : ‖x‖ = ε * 2 ^ m / 2) (hxA : ∀ n ∈ I, x ∉ closedBall (c n) (r n)) :
    1 / (2 ^ (d - 1) * (1 + 4 ^ (d + 3) * M / ε ^ d)) * ∑ n ∈ I, (r n / ‖c n‖) ^ (d - 2) ≤
      harmonicMeasure (ball 0 (16 * (ε * 2 ^ m / 2))) (⋃ n ∈ I, closedBall (c n) (r n)) x := by
  sorry

/-- **Theorem 1.** Let `d ≥ 3`, and suppose that the balls satisfy the separation condition (S) and
`rₙ^(d-2) |cₙ|² ≤ M`. If the collection of balls is avoidable, then `∑ (rₙ / |cₙ|)^(d-2) < ∞`. -/
theorem theorem1 (hd : 3 ≤ d) (h : IsBallConfiguration c r) (hsep : IsSeparated c)
    (hM : ∃ M, ∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ M) (hav : AvoidableFrom (ballUnion c r) 0) :
    Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2) := by
  sorry

/-- **Remark on p. 228**, first part: if the centres lie on a hyperplane, (1.2) may be replaced in
Theorem 1 by the weaker condition `rₙ^(d-2) |cₙ| ≤ M`. -/
theorem theorem1_hyperplane (hd : 3 ≤ d) (h : IsBallConfiguration c r) (hsep : IsSeparated c)
    (V : AffineSubspace ℝ (Space d)) (hV : Module.finrank ℝ V.direction ≤ d - 1)
    (hcV : ∀ n, c n ∈ V) (hM : ∃ M, ∀ n, r n ^ (d - 2) * ‖c n‖ ≤ M)
    (hav : AvoidableFrom (ballUnion c r) 0) : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2) := by
  sorry

/-- **Remark on p. 228**, second part: if the centres lie on an affine subspace of dimension
`d - 2`, (1.2) may be replaced in Theorem 1 by `rₙ^(d-2) log |cₙ| ≤ M`. -/
theorem theorem1_codim_two (hd : 3 ≤ d) (h : IsBallConfiguration c r) (hsep : IsSeparated c)
    (V : AffineSubspace ℝ (Space d)) (hV : Module.finrank ℝ V.direction ≤ d - 2)
    (hcV : ∀ n, c n ∈ V) (hM : ∃ M, ∀ n, r n ^ (d - 2) * Real.log ‖c n‖ ≤ M)
    (hav : AvoidableFrom (ballUnion c r) 0) : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2) := by
  sorry

/-- **Remark on p. 228**, third part: balls of uniformly bounded radii whose centres are separated
and lie on an affine subspace of dimension `d - 3` are always avoidable. -/
theorem avoidableFrom_codim_three (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hsep : IsSeparated c) (V : AffineSubspace ℝ (Space d))
    (hV : Module.finrank ℝ V.direction ≤ d - 3) (hcV : ∀ n, c n ∈ V) (hM : ∃ M, ∀ n, r n ≤ M) :
    AvoidableFrom (ballUnion c r) 0 := by
  sorry

/-- **The string of beads** (p. 228): put a closed ball of radius `rₙ ≤ M / log n` at the point
`(n, 0, 0)` of `ℝ³`, for `n ≥ 2` (here `n + 2`, `n ≥ 0`), the balls being disjoint. The balls are
avoidable if and only if `∑ rₙ / n < ∞`. -/
theorem beads_avoidableFrom_iff {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hdisj : ∀ n m : ℕ, n ≠ m →
      Disjoint (closedBall (EuclideanSpace.single (0 : Fin 3) (n + 2 : ℝ)) (r n))
        (closedBall (EuclideanSpace.single (0 : Fin 3) (m + 2 : ℝ)) (r m)))
    (hM : ∃ M, ∀ n : ℕ, r n ≤ M / Real.log (n + 2)) :
    AvoidableFrom (ballUnion (fun n : ℕ ↦ EuclideanSpace.single (0 : Fin 3) (n + 2 : ℝ)) r) 0 ↔
      Summable fun n : ℕ ↦ r n / (n + 2) := by
  sorry

end UB
