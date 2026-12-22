/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Superharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.Harnack.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Addendum: the union of two avoidable sets is avoidable

Lemma 3 and Proposition 3 (due to J.-P. Rosay), for arbitrary closed sets.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {A B : Set (Space d)} {p q x : Space d}

/-- **Lemma 3.** Let `A` be a closed set, avoidable from some point. For all large `R`, the points
`x` of the sphere `S(0, R)` outside `A` at which the harmonic measure of `A` is at most `1/4` fill
more than three quarters of the area of the sphere. (The sphere is parametrised by the unit sphere,
and `volume.toSphere` is its surface measure.) -/
theorem lemma3 (hd : 3 ≤ d) (hA : IsClosed A) (hp : p ∉ A) (hav : AvoidableFrom A p) :
    ∃ R₀ > 0, ∀ R ≥ R₀,
      3 / 4 * (volume : Measure (Space d)).toSphere.real univ <
        (volume : Measure (Space d)).toSphere.real
          {θ | R • (θ : Space d) ∉ A ∧ harmonicMeasure univ A (R • (θ : Space d)) ≤ 1 / 4} := by
  sorry

/-- **Proposition 3.** If the closed sets `A` and `B` are avoidable and `ℝᵈ \ (A ∪ B)` is connected,
then `A ∪ B` is avoidable, from every point outside it. -/
theorem proposition3 (hd : 3 ≤ d) (hA : IsClosed A) (hB : IsClosed B)
    (hconn : IsPreconnected (A ∪ B)ᶜ) (hp : p ∉ A) (hAp : AvoidableFrom A p) (hq : q ∉ B)
    (hBq : AvoidableFrom B q) (hx : x ∉ A ∪ B) : AvoidableFrom (A ∪ B) x := by
  sorry

end UB
