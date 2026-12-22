/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Summable
public import UnavoidableBalls.TheoremOne

/-!
# Examples: Akeroyd's question, Proposition 2 and Theorem 3

Clusters of small balls contribute less to the harmonic measure than the balls would one by one.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ}

/-- **Akeroyd's question in space** (p. 224): there are unavoidable, separated balls that satisfy
(1.2) and whose solid angles, comparable to `(rₙ / |cₙ|)^(d-1)`, have an arbitrarily small sum. -/
theorem exists_unavoidable_small_solid_angle (hd : 3 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ (c : ℕ → Space d) (r : ℕ → ℝ), IsBallConfiguration c r ∧ IsSeparated c ∧
      (∃ M, ∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ M) ∧ ¬ AvoidableFrom (ballUnion c r) 0 ∧
      (Summable fun n ↦ (r n / ‖c n‖) ^ (d - 1)) ∧ ∑' n, (r n / ‖c n‖) ^ (d - 1) < η := by
  sorry

/-- A sequence of clusters: if the balls of the cluster `j` (a nonempty finite set of indices) have
centres at distance at least `a j` from the origin, and
`∑_{i} |x - cᵢ|^(2-d) ≥ L j > 0` on the balls of the cluster, then the harmonic measure at `0` of
all the balls is at most `∑_j (#cluster j) a_j^(2-d) / L_j`. -/
theorem harmonicMeasure_clusters_le (hd : 3 ≤ d) {κ : ℕ → Type*} [∀ j, Fintype (κ j)]
    {c : (Σ j, κ j) → Space d} {r : (Σ j, κ j) → ℝ} (hr : ∀ n, 0 < r n)
    (hcl : IsClosed (ballUnion c r)) (h0 : (0 : Space d) ∉ ballUnion c r) {a L : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (hac : ∀ j i, a j ≤ ‖c ⟨j, i⟩‖) (hL : ∀ j, 0 < L j)
    (hcL : ∀ j i, ∀ x ∈ closedBall (c ⟨j, i⟩) (r ⟨j, i⟩), (∀ i', x ≠ c ⟨j, i'⟩) →
      L j ≤ ∑ i', 1 / ‖x - c ⟨j, i'⟩‖ ^ (d - 2))
    (hs : Summable fun j ↦ Fintype.card (κ j) / (a j ^ (d - 2) * L j)) :
    harmonicMeasure univ (ballUnion c r) 0 ≤
      ∑' j, Fintype.card (κ j) / (a j ^ (d - 2) * L j) := by
  sorry

/-- **Proposition 2.** There is an avoidable, separated configuration of balls in `ℝ³`, all of
radius `1/4` and with centres on a line through the origin, for which `∑ rₙ / |cₙ| = ∞`. -/
theorem proposition2 :
    ∃ (c : ℕ → Space 3) (r : ℕ → ℝ), IsBallConfiguration c r ∧ IsSeparated c ∧
      (∀ n, r n = 1 / 4) ∧ (∀ n, ∃ t : ℝ, c n = EuclideanSpace.single 0 t) ∧
      AvoidableFrom (ballUnion c r) 0 ∧ ¬ Summable fun n ↦ r n / ‖c n‖ := by
  sorry

/-- **Theorem 3.** Let `d ≥ 3` and let `f` be an increasing unbounded function on `[0, ∞)`. There is
a separated and avoidable collection of balls for which `rₙ^(d-2) |cₙ|² ≤ f(|cₙ|)` and
`∑ (rₙ / |cₙ|)^(d-2) = ∞`. -/
theorem theorem3 (hd : 3 ≤ d) {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0))
    (hunb : ¬ BddAbove (f '' Ici 0)) :
    ∃ (c : ℕ → Space d) (r : ℕ → ℝ), IsBallConfiguration c r ∧ IsSeparated c ∧
      AvoidableFrom (ballUnion c r) 0 ∧ (∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ f ‖c n‖) ∧
      ¬ Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2) := by
  sorry

end UB
