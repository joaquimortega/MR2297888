/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Defs
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Superharmonic functions and the harmonic measure of a closed set

Calculus of `UB.SuperharmonicOn`, the comparison principle, elementary properties of
`UB.harmonicMeasure`, and two facts for arbitrary closed sets: whether the harmonic measure is
less than `1` does not depend on the base point in a connected open set
(`UB.harmonicMeasure_lt_one_of_isPreconnected`), and an avoidable set has harmonic measure
arbitrarily close to `0` at some points (`UB.exists_harmonicMeasure_lt`).
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {D A B U V : Set (Space d)} {u v w h : Space d → ℝ} {p q x : Space d}

/-! ### Superharmonic functions -/

theorem SuperharmonicOn.mono (hv : SuperharmonicOn v U) (h : V ⊆ U) : SuperharmonicOn v V := by
  sorry

/-- A finite sum of superharmonic functions is superharmonic. -/
theorem SuperharmonicOn.sum {ι : Type*} {f : ι → Space d → ℝ} (I : Finset ι)
    (hf : ∀ i ∈ I, SuperharmonicOn (f i) U) (hU : IsOpen U) :
    SuperharmonicOn (fun x ↦ ∑ i ∈ I, f i x) U := by
  sorry

/-- Superharmonicity is a local property. -/
theorem SuperharmonicOn.union (hv : SuperharmonicOn v U) (hw : SuperharmonicOn v V)
    (hU : IsOpen U) (hV : IsOpen V) : SuperharmonicOn v (U ∪ V) := by
  sorry

/-- Superharmonicity on an open set depends only on the values there. -/
theorem SuperharmonicOn.congr (hv : SuperharmonicOn v U) (hU : IsOpen U) (h : EqOn w v U) :
    SuperharmonicOn w U := by
  sorry

theorem SuperharmonicOn.add (hv : SuperharmonicOn v U) (hw : SuperharmonicOn w U)
    (hU : IsOpen U) : SuperharmonicOn (fun x ↦ v x + w x) U := by
  sorry

theorem SuperharmonicOn.const_mul (hv : SuperharmonicOn v U) {a : ℝ} (ha : 0 ≤ a) :
    SuperharmonicOn (fun x ↦ a * v x) U := by
  sorry

theorem SuperharmonicOn.add_const (hv : SuperharmonicOn v U) (hU : IsOpen U) (a : ℝ) :
    SuperharmonicOn (fun x ↦ v x + a) U := by
  sorry

theorem SuperharmonicOn.min (hv : SuperharmonicOn v U) (hw : SuperharmonicOn w U)
    (hU : IsOpen U) : SuperharmonicOn (fun x ↦ min (v x) (w x)) U := by
  sorry

/-- Harmonic functions are superharmonic. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.superharmonicOn (hh : HarmonicOnNhd h U) :
    SuperharmonicOn h U := by
  sorry

/-- The negative of a superharmonic function is subharmonic in the sense of Tau Ceti. -/
theorem SuperharmonicOn.subharmonicOn_neg (hv : SuperharmonicOn v U) :
    TauCeti.SubharmonicOn (-v) U := by
  sorry

/-- **Comparison principle.** If `h` is harmonic and `v` superharmonic on the bounded open set `U`
and `h ≤ v` at the boundary, in the sense of limits, then `h ≤ v` on `U`. -/
theorem SuperharmonicOn.le_of_frontier (hd : d ≠ 0) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hv : SuperharmonicOn v U) (hh : HarmonicOnNhd h U)
    (hle : ∀ z ∈ frontier U, ∀ δ > 0, ∀ᶠ x in 𝓝[U] z, h x ≤ v x + δ) : ∀ x ∈ U, h x ≤ v x := by
  sorry

/-- Poisson modification: a superharmonic function `v ≤ 1` on `U`, with `v < 1` at one point of a
closed ball in `U`, lies above a superharmonic function that is less than `1` in the open ball and
agrees with `v` outside the ball. -/
theorem SuperharmonicOn.exists_lift (hd : d ≠ 0) (hU : IsOpen U) (hv : SuperharmonicOn v U)
    (hv1 : ∀ x ∈ U, v x ≤ 1) {s : ℝ} (hs : closedBall x s ⊆ U) (hp : p ∈ ball x s)
    (hvp : v p < 1) :
    ∃ w, SuperharmonicOn w U ∧ (∀ y ∈ U, w y ≤ v y) ∧ EqOn w v (ball x s)ᶜ ∧
      (∀ m : ℝ, (∀ y ∈ U, m ≤ v y) → ∀ y ∈ U, m ≤ w y) ∧ ∀ y ∈ ball x s, w y < 1 := by
  sorry

/-! ### Upper functions and harmonic measure -/

/-- The constant `1` is an upper function. -/
theorem isSupersolution_one (D A : Set (Space d)) :
    IsSupersolution D A (fun _ ↦ 1) := by
  sorry

theorem IsSupersolution.min_one (hv : IsSupersolution D A v) (hU : IsOpen (D \ A)) :
    IsSupersolution D A (fun x ↦ min (v x) 1) := by
  sorry

/-- The sum of upper functions for `A` and `B` is an upper function for `A ∪ B`. -/
theorem IsSupersolution.add_union (hv : IsSupersolution D A v) (hw : IsSupersolution D B w)
    (hU : IsOpen (D \ (A ∪ B))) : IsSupersolution D (A ∪ B) (fun x ↦ v x + w x) := by
  sorry

theorem harmonicMeasure_of_mem (hx : x ∈ A) : harmonicMeasure D A x = 1 := by
  sorry

theorem harmonicMeasure_nonneg (hx : x ∈ D ∪ A) : 0 ≤ harmonicMeasure D A x := by
  sorry

theorem harmonicMeasure_le_one (hx : x ∈ D ∪ A) :
    harmonicMeasure D A x ≤ 1 := by
  sorry

theorem harmonicMeasure_le (hv : IsSupersolution D A v) (hx : x ∈ D \ A) :
    harmonicMeasure D A x ≤ v x := by
  sorry

theorem le_harmonicMeasure (hx : x ∈ D \ A) {t : ℝ}
    (h : ∀ v, IsSupersolution D A v → t ≤ v x) : t ≤ harmonicMeasure D A x := by
  sorry

theorem exists_isSupersolution_lt (hx : x ∈ D \ A) {t : ℝ}
    (h : harmonicMeasure D A x < t) : ∃ v, IsSupersolution D A v ∧ v x < t := by
  sorry

/-- By the maximum principle, in a connected open set the harmonic measure is less than `1` at
every point if it is less than `1` at one point. -/
theorem harmonicMeasure_lt_one_of_isPreconnected (hd : d ≠ 0) (hU : IsOpen (D \ A))
    (hc : IsPreconnected (D \ A)) (hp : p ∈ D \ A) (hq : q ∈ D \ A)
    (h : harmonicMeasure D A p < 1) : harmonicMeasure D A q < 1 := by
  sorry

/-- If the harmonic measure is less than `1` at some point, then its infimum is `0` (p. 233: "but
`inf u = 0`"). -/
theorem exists_harmonicMeasure_lt (hU : IsOpen (D \ A)) (hp : p ∈ D \ A)
    (h : harmonicMeasure D A p < 1) {η : ℝ} (hη : 0 < η) :
    ∃ q ∈ D \ A, harmonicMeasure D A q < η := by
  sorry

end UB
