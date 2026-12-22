/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Exhaustion

/-!
# Brownian motion

The harmonic measure of a family of balls is the probability that Brownian motion hits one of the
balls. The proof uses neither stochastic integrals nor the strong Markov property: Brownian motion
is observed at the dyadic times of `[0, t]` until it comes close to the closed set `K`, and the mean
value property of the harmonic function `f` controls the increments.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r : ι → ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {B : ℝ≥0 → Ω → Space d}

theorem IsBrownianMotion.isProbabilityMeasure (hd : d ≠ 0) (hB : IsBrownianMotion B P) :
    IsProbabilityMeasure P := by
  sorry

theorem IsBrownianMotion.aemeasurable (hB : IsBrownianMotion B P) (t : ℝ≥0) :
    AEMeasurable (B t) P := by
  sorry

/-- Almost all paths are continuous and start at the origin. -/
theorem IsBrownianMotion.ae_continuous (hB : IsBrownianMotion B P) :
    ∀ᵐ ω ∂P, Continuous (B · ω) ∧ B 0 ω = 0 := by
  sorry

/-- The increment `B (s + δ) - B s` is independent of the values of `B` at finitely many times
`t ≤ s`. -/
theorem IsBrownianMotion.indepFun_increment (hB : IsBrownianMotion B P) (s δ : ℝ≥0)
    (T : Finset ℝ≥0) (hT : ∀ t ∈ T, t ≤ s) :
    IndepFun (fun ω ↦ B (s + δ) ω - B s ω) (fun ω (t : T) ↦ B t ω) P := by
  sorry

/-- **The local estimate.** If `f` is continuous, `|f| ≤ M`, and `f` is harmonic in `B(y, η)`, then
`|E f(y + B (s + δ) - B s) - f y| ≤ C M δ² / η⁴`, with `C` depending only on the dimension. -/
theorem exists_abs_integral_increment_sub_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space d},
      d ≠ 0 → IsBrownianMotion B P → ∀ {f : Space d → ℝ} {M η : ℝ} {y : Space d}, Continuous f →
      (∀ x, |f x| ≤ M) → 0 < η → HarmonicOnNhd f (ball y η) → ∀ s δ : ℝ≥0,
      |∫ ω, f (y + (B (s + δ) ω - B s ω)) ∂P - f y| ≤ C * M * δ ^ 2 / η ^ 4 := by
  sorry

/-- **Optional stopping.** Let `f` be a bounded continuous function, harmonic outside the closed set
`K`, and `t ≥ 0`. There is a measurable random time `S ≤ t` such that `E f(x + B_S) = f x`, and such
that almost surely either `S` is the first time at which the path `x + B` is in `K`, or `S = t` and
the path does not meet `K` before the time `t`. -/
theorem exists_stopping (hd : d ≠ 0) (hB : IsBrownianMotion B P) {f : Space d → ℝ}
    (hf : Continuous f) (hfb : ∃ M, ∀ x, |f x| ≤ M) {K : Set (Space d)} (hK : IsClosed K)
    (hfK : HarmonicOnNhd f Kᶜ) (x : Space d) (t : ℝ≥0) :
    ∃ S : Ω → ℝ≥0, AEMeasurable S P ∧ AEMeasurable (fun ω ↦ B (S ω) ω) P ∧ (∀ ω, S ω ≤ t) ∧
      (∀ᵐ ω ∂P, (∀ s < S ω, x + B s ω ∉ K) ∧ (x + B (S ω) ω ∈ K ∨ S ω = t)) ∧
      ∫ ω, f (x + B (S ω) ω) ∂P = f x := by
  sorry

/-- Brownian motion leaves every ball: `P(|x + B_t| < R) → 0` as `t → ∞`. -/
theorem IsBrownianMotion.tendsto_measure_ball (hd : d ≠ 0) (hB : IsBrownianMotion B P)
    (x : Space d) (R : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ P {ω | x + B t ω ∈ ball 0 R}) atTop (𝓝 0) := by
  sorry

/-- **Harmonic measure is the hitting probability of Brownian motion**, for a locally finite family
of disjoint closed balls in `ℝᵈ`, `d ≥ 3`. -/
theorem brownian_hitting_probability (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hdisj : ∀ n m, n ≠ m → Disjoint (closedBall (c n) (r n)) (closedBall (c m) (r m)))
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) (hB : IsBrownianMotion B P)
    (x : Space d) :
    P {ω | ∃ t, x + B t ω ∈ ballUnion c r} =
      ENNReal.ofReal (harmonicMeasure univ (ballUnion c r) x) := by
  sorry

/-- The definition of the paper (p. 223): a collection of balls is avoidable if and only if there is
a positive probability that Brownian motion, starting from `0`, never hits any of the balls. -/
theorem avoidableFrom_iff_brownian (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) (hB : IsBrownianMotion B P) :
    AvoidableFrom (ballUnion c r) 0 ↔ 0 < P {ω | ∀ t, B t ω ∉ ballUnion c r} := by
  sorry

end UB
