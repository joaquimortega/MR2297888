/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Defs

/-!
# Separated points and disjoint balls

Packing estimates for separated points in a ball, and the sum of `|x - cₙ|^(2-d)` over separated
points of an affine subspace of dimension `k`; local finiteness of separated balls; the complement
of a locally finite family of disjoint closed balls is connected.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r : ι → ℝ} {x : Space d}

/-! ### Counting -/

/-- At most `(1 + T / s)ᵏ` points of an affine subspace of dimension `k`, with mutual distances at
least `2s`, lie at distance at most `T` from a given point `x` of the space. -/
theorem card_le_of_separated (I : Finset ι) (V : AffineSubspace ℝ (Space d)) {k : ℕ}
    (hk : Module.finrank ℝ V.direction ≤ k) (hV : ∀ n ∈ I, c n ∈ V) {s T : ℝ} (hs : 0 < s)
    (hT : 0 ≤ T) (hsep : ∀ n ∈ I, ∀ m ∈ I, n ≠ m → 2 * s ≤ dist (c n) (c m))
    (hI : ∀ n ∈ I, dist x (c n) ≤ T) : (I.card : ℝ) ≤ (1 + T / s) ^ k := by
  sorry

/-- If balls of radius `s` around the `cₙ`, `n ∈ I`, cover a ball of radius `T`, there are at least
`(T / s)ᵈ` of them. -/
theorem le_card_of_cover (I : Finset ι) {s T : ℝ} (hs : 0 < s) (hT : 0 < T)
    (hI : ball x T ⊆ ⋃ n ∈ I, ball (c n) s) : (T / s) ^ d ≤ I.card := by
  sorry

/-- Dyadic summation: if the points `cₙ`, `n ∈ I`, lie in an affine subspace of dimension `k`, have
mutual distances at least `2s` and `s ≤ |x - cₙ| < 2ᵐ s`, then
`∑ |x - cₙ|^(2-d) ≤ 4ᵏ s^(2-d) ∑_{i < m} 2^(ik) / 2^(i(d-2))`. -/
theorem sum_inv_norm_sub_pow_le (I : Finset ι) (V : AffineSubspace ℝ (Space d)) {k m : ℕ}
    (hk : Module.finrank ℝ V.direction ≤ k) (hV : ∀ n ∈ I, c n ∈ V) {s : ℝ} (hs : 0 < s)
    (hsep : ∀ n ∈ I, ∀ m ∈ I, n ≠ m → 2 * s ≤ dist (c n) (c m))
    (hlo : ∀ n ∈ I, s ≤ ‖x - c n‖) (hhi : ∀ n ∈ I, ‖x - c n‖ < 2 ^ m * s) :
    ∑ n ∈ I, 1 / ‖x - c n‖ ^ (d - 2) ≤ 4 ^ k / s ^ (d - 2) *
      ∑ i ∈ Finset.range m, (2 : ℝ) ^ (i * k) / 2 ^ (i * (d - 2)) := by
  sorry

/-- At most one of the points is at distance less than `s` from `x`: for `u = ∑ (rₙ/|x - cₙ|)^(d-2)`
at a point outside the open balls this gives `u ≤ 1 + τ ∑' |x - cₙ|^(2-d)`, with
`rₙ^(d-2) ≤ τ`, and the last sum is estimated by `UB.sum_inv_norm_sub_pow_le`. -/
theorem sum_div_norm_sub_pow_le (I : Finset ι) (V : AffineSubspace ℝ (Space d)) {k m : ℕ}
    (hk : Module.finrank ℝ V.direction ≤ k) (hV : ∀ n ∈ I, c n ∈ V) {s τ : ℝ} (hs : 0 < s)
    (hsep : ∀ n ∈ I, ∀ m ∈ I, n ≠ m → 2 * s ≤ dist (c n) (c m))
    (hr : ∀ n ∈ I, 0 ≤ r n) (hx : ∀ n ∈ I, r n ≤ ‖x - c n‖) (hτ0 : 0 ≤ τ)
    (hτ : ∀ n ∈ I, r n ^ (d - 2) ≤ τ)
    (hhi : ∀ n ∈ I, ‖x - c n‖ < 2 ^ m * s) :
    ∑ n ∈ I, (r n / ‖x - c n‖) ^ (d - 2) ≤
      1 + τ * (4 ^ k / s ^ (d - 2) *
        ∑ i ∈ Finset.range m, (2 : ℝ) ^ (i * k) / 2 ^ (i * (d - 2))) := by
  sorry

/-! ### Local finiteness -/

/-- Only finitely many separated points lie in a ball. -/
theorem IsSeparated.finite_norm_le (hc : IsSeparated c) (T : ℝ) : {n | ‖c n‖ ≤ T}.Finite := by
  sorry

/-- Disjoint closed balls with separated centres are a locally finite family. -/
theorem IsBallConfiguration.locallyFinite (h : IsBallConfiguration c r)
    (hc : IsSeparated c) : LocallyFinite fun n ↦ closedBall (c n) (r n) := by
  sorry

theorem isClosed_ballUnion (h : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    IsClosed (ballUnion c r) := by
  sorry

theorem IsBallConfiguration.zero_notMem_ballUnion (h : IsBallConfiguration c r) :
    (0 : Space d) ∉ ballUnion c r := by
  sorry

/-- The radius of each ball is less than the distance of its centre to the origin. -/
theorem IsBallConfiguration.lt_norm (h : IsBallConfiguration c r) (n : ι) : r n < ‖c n‖ := by
  sorry

/-! ### The complement is connected -/

/-- In dimension at least two, the complement of a locally finite family of disjoint closed balls
is connected. -/
theorem isPreconnected_compl_ballUnion (hd : 2 ≤ d) (hr : ∀ n, 0 < r n)
    (hdisj : ∀ n m, n ≠ m → Disjoint (closedBall (c n) (r n)) (closedBall (c m) (r m)))
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    IsPreconnected (ballUnion c r)ᶜ := by
  sorry

end UB
