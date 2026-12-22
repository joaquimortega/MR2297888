/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Kernel
public import UnavoidableBalls.Geometry

/-!
# Proposition 1

If `∑ (rₙ / |cₙ|)^(d-2) < ∞`, the balls are avoidable. The general form
`UB.avoidableFrom_of_summable` only asks that the complement `Ω` of the balls be a region, that is,
open and connected; for locally finite families of disjoint closed balls this is a theorem.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r : ι → ℝ}

/-- For every point `p` outside the balls, `x ↦ ∑ (rₙ / |x - cₙ|)^(d-2)` is an upper function for
the harmonic measure of the balls. -/
theorem isSupersolution_tsum (hd : 3 ≤ d) (hr : ∀ n, 0 < r n) (hcl : IsClosed (ballUnion c r))
    {p : Space d} (hp : p ∉ ballUnion c r)
    (hs : Summable fun n ↦ (r n / ‖p - c n‖) ^ (d - 2)) :
    IsSupersolution univ (ballUnion c r) (fun x ↦ ∑' n, (r n / ‖x - c n‖) ^ (d - 2)) := by
  sorry

/-- **Proposition 1**, for balls whose complement is a region: if `∑ (rₙ / |cₙ|)^(d-2)` converges,
the balls are avoidable. The balls may overlap, and they need not be locally finite. -/
theorem avoidableFrom_of_summable (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hcl : IsClosed (ballUnion c r)) (hconn : IsPreconnected (ballUnion c r)ᶜ)
    (h0 : (0 : Space d) ∉ ballUnion c r) (hs : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)) :
    AvoidableFrom (ballUnion c r) 0 := by
  sorry

/-- **Proposition 1.** Let `d ≥ 3`. If `∑ (rₙ / |cₙ|)^(d-2) < ∞`, then the collection of
(disjoint, locally finite) closed balls is avoidable. -/
theorem proposition1 (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n))
    (hs : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)) : AvoidableFrom (ballUnion c r) 0 := by
  sorry

end UB
