/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Kernel
public import UnavoidableBalls.Geometry

/-!
# Balls in one annulus, and the iteration over the annuli

`UB.le_harmonicMeasure_ball` is the comparison at the heart of Lemmas 1 and 2 of the paper: it
bounds from below the probability of hitting the balls with centres in an annulus of radius `R`
before leaving the ball of radius `16 R`. `UB.one_sub_le_of_annulus` inserts it in the iteration
`P_{j+1} ≤ Q_j P_j`, and `UB.not_avoidableFrom_of_not_summable` is the resulting criterion, from
which Theorems 1 and 2 follow.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r ρ : ι → ℝ} {A : Set (Space d)} {x : Space d}
  {R K : ℝ}

/-- The comparison of Lemma 1. Let the closed set `A` contain the closed balls `B(cₙ, ρₙ)`, `n ∈ I`,
with `|cₙ| ≤ 2R`, and let `u = ∑ (ρₙ / |x - cₙ|)^(d-2)` be at most `K` on the boundary of `A`. Then
the harmonic measure of `A` in `B(0, 16R)` is at least `(u - ∑ (ρₙ / 14R)^(d-2)) / K`. -/
theorem le_harmonicMeasure_ball (hd : 3 ≤ d) (hA : IsClosed A) (I : Finset ι) (hR : 0 < R)
    (hρ : ∀ n ∈ I, 0 < ρ n) (hsub : ∀ n ∈ I, closedBall (c n) (ρ n) ⊆ A)
    (hc : ∀ n ∈ I, ‖c n‖ ≤ 2 * R) (hK : 0 < K)
    (hu : ∀ ξ ∈ frontier A, ‖ξ‖ ≤ 16 * R → potential I c ρ ξ ≤ K)
    (hx : x ∈ ball 0 (16 * R) \ A) :
    (potential I c ρ x - ∑ n ∈ I, (ρ n / (14 * R)) ^ (d - 2)) / K ≤
      harmonicMeasure (ball 0 (16 * R)) A x := by
  sorry

/-- One step of the iteration (`P_{j+1} ≤ Q_j P_j`): let `v` be an upper function for the harmonic
measure of `A` in `ℝᵈ \ A`. If `1 - v ≤ m` on `B(0, 16R)` and the harmonic measure of `A` in
`B(0, 16R)` is at least `δ` on `B(0, R)`, then `1 - v ≤ m (1 - δ)` on `B(0, R)`. -/
theorem one_sub_le_of_annulus (hA : IsClosed A) {v : Space d → ℝ}
    (hv : IsSupersolution univ A v) (hR : 0 < R) {m δ : ℝ} (hm : 0 ≤ m)
    (hvm : ∀ x ∈ closedBall 0 (16 * R) \ A, 1 - v x ≤ m)
    (hδ : ∀ x ∈ closedBall 0 R \ A, δ ≤ harmonicMeasure (ball 0 (16 * R)) A x) :
    ∀ x ∈ closedBall 0 R \ A, 1 - v x ≤ m * (1 - δ) := by
  sorry

/-- **The criterion for unavoidable sets.** Let `A` be closed, `0 ∉ A`, `lam > 0`, and for each `k`
let `I k` be a finite set of indices with `lam 2ᵏ ≤ |cₙ| ≤ lam 2ᵏ⁺¹` and `B(cₙ, ρ k n) ⊆ A`. If
`u_k = ∑_{n ∈ I k} (ρ k n / |x - cₙ|)^(d-2) ≤ K k` on the boundary of `A` in `B(0, 16 lam 2ᵏ)` and
`∑_k (1 / K k) ∑_{n ∈ I k} (ρ k n / |cₙ|)^(d-2) = ∞`, then `A` is unavoidable. -/
theorem not_avoidableFrom_of_not_summable (hd : 3 ≤ d) (hA : IsClosed A)
    (h0 : (0 : Space d) ∉ A) {lam : ℝ} (hlam : 0 < lam) (I : ℕ → Finset ι) (ρ : ℕ → ι → ℝ)
    (K : ℕ → ℝ) (hρ : ∀ k, ∀ n ∈ I k, 0 < ρ k n)
    (hsub : ∀ k, ∀ n ∈ I k, closedBall (c n) (ρ k n) ⊆ A)
    (hlo : ∀ k, ∀ n ∈ I k, lam * 2 ^ k ≤ ‖c n‖)
    (hhi : ∀ k, ∀ n ∈ I k, ‖c n‖ ≤ lam * 2 ^ (k + 1)) (hK : ∀ k, 0 < K k)
    (hu : ∀ k, ∀ ξ ∈ frontier A, ‖ξ‖ ≤ 16 * (lam * 2 ^ k) → potential (I k) c (ρ k) ξ ≤ K k)
    (hdiv : ¬ Summable fun k ↦ (∑ n ∈ I k, (ρ k n / ‖c n‖) ^ (d - 2)) / K k) :
    ¬ AvoidableFrom A 0 := by
  sorry

end UB
