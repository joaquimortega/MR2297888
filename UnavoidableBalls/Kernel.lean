/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Superharmonic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm

/-!
# The functions `∑ (rₙ / |x - cₙ|)^(d-2)`

These sums are harmonic away from the centres, also for infinitely many balls, and give upper
functions for unions of balls. For one ball they are the harmonic measure (p. 224).
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r ρ b : ι → ℝ} {U : Set (Space d)}
  {a p x : Space d}

/-- The finite sum `∑_{n ∈ I} (ρₙ / |x - cₙ|)^(d-2)`, the function `u` of the paper. -/
def potential (I : Finset ι) (c : ι → Space d) (ρ : ι → ℝ) (x : Space d) : ℝ :=
  ∑ n ∈ I, (ρ n / ‖x - c n‖) ^ (d - 2)

/-- `(ρ / |x - a|)^(d-2)` is harmonic off `a`. -/
theorem harmonicOnNhd_div_norm_sub_pow (hd : 2 ≤ d) (a : Space d) (s : ℝ) :
    HarmonicOnNhd (fun x : Space d ↦ (s / ‖x - a‖) ^ (d - 2)) {a}ᶜ := by
  sorry

theorem harmonicOnNhd_potential (hd : 2 ≤ d) (I : Finset ι) (hU : ∀ n ∈ I, c n ∉ U) :
    HarmonicOnNhd (potential I c ρ) U := by
  sorry

/-- If `∑ bₙ |p - cₙ|^(2-d)` converges at one point, then `∑ bₙ |x - cₙ|^(2-d)` converges at every
point of an open set without centres. -/
theorem summable_div_norm_sub_pow (hU : IsOpen U) (hc : ∀ n, c n ∉ U) (hb : ∀ n, 0 ≤ b n)
    (hp : ∀ n, p ≠ c n) (hs : Summable fun n ↦ b n / ‖p - c n‖ ^ (d - 2)) (hx : x ∈ U) :
    Summable fun n ↦ b n / ‖x - c n‖ ^ (d - 2) := by
  sorry

/-- The sum of such a series is harmonic. -/
theorem harmonicOnNhd_tsum_div_norm_sub_pow (hd : 2 ≤ d) (hU : IsOpen U) (hc : ∀ n, c n ∉ U)
    (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, p ≠ c n)
    (hs : Summable fun n ↦ b n / ‖p - c n‖ ^ (d - 2)) :
    HarmonicOnNhd (fun x ↦ ∑' n, b n / ‖x - c n‖ ^ (d - 2)) U := by
  sorry

/-- For `d ≥ 3` the harmonic measure of the sphere `S(a, s)` at `x` in `ℝᵈ \ B(a, s)` is
`(s / |x - a|)^(d-2)` (p. 224). -/
theorem harmonicMeasure_closedBall (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (hx : x ∉ closedBall a s) :
    harmonicMeasure univ (closedBall a s) x = (s / ‖x - a‖) ^ (d - 2) := by
  sorry

/-- In the plane a single disk hides infinity (p. 223). -/
theorem harmonicMeasure_closedBall_two {a x : Space 2} {s : ℝ} (hs : 0 < s) :
    harmonicMeasure univ (closedBall a s) x = 1 := by
  sorry

end UB
