/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Defs
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Increments of Brownian motion

Elementary facts about `UB.IsBrownianMotion`: measurability, continuity of the paths, independence
of the increments, and the local estimate `UB.exists_abs_integral_increment_sub_le` for a function
that is harmonic near the starting point.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace UB

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space d}

theorem IsBrownianMotion.isProbabilityMeasure (hB : IsBrownianMotion B P) :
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
      IsBrownianMotion B P → ∀ {f : Space d → ℝ} {M η : ℝ} {y : Space d}, Continuous f →
      (∀ x, |f x| ≤ M) → 0 < η → HarmonicOnNhd f (ball y η) → ∀ s δ : ℝ≥0,
      |∫ ω, f (y + (B (s + δ) ω - B s ω)) ∂P - f y| ≤ C * M * δ ^ 2 / η ^ 4 := by
  sorry

/-- Brownian motion leaves every ball: `P(|x + B_t| < R) → 0` as `t → ∞`. -/
theorem IsBrownianMotion.tendsto_measure_ball (hd : d ≠ 0) (hB : IsBrownianMotion B P)
    (x : Space d) (R : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ P {ω | x + B t ω ∈ ball 0 R}) atTop (𝓝 0) := by
  sorry

end UB
