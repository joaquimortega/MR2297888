/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Regular
public import UnavoidableBalls.TheoremOne
public import UnavoidableBalls.Brownian

/-!
# The main theorems in terms of Brownian motion

Proposition 1 and Theorems 1 and 2 with the definition of avoidable balls of p. 223: with positive
probability, Brownian motion started at `0` never hits any of the balls.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped NNReal

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r : ι → ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {B : ℝ≥0 → Ω → Space d}

/-- **Proposition 1** for Brownian motion. -/
theorem proposition1_brownian (hd : 3 ≤ d) (hB : IsBrownianMotion B P)
    (h : IsBallConfiguration c r) (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n))
    (hs : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)) :
    0 < P {ω | ∀ t, B t ω ∉ ballUnion c r} :=
  (avoidableFrom_iff_brownian hd h hfin hB).1 (proposition1 hd h hfin hs)

/-- **Theorem 1** for Brownian motion. -/
theorem theorem1_brownian (hd : 3 ≤ d) (hB : IsBrownianMotion B P) (h : IsBallConfiguration c r)
    (hsep : IsSeparated c) (hM : ∃ M, ∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ M)
    (hav : 0 < P {ω | ∀ t, B t ω ∉ ballUnion c r}) :
    Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2) :=
  theorem1 hd h hsep hM ((avoidableFrom_iff_brownian hd h (h.locallyFinite hsep) hB).2 hav)

/-- **Theorem 2** for Brownian motion. -/
theorem theorem2_brownian (hd : 3 ≤ d) (hB : IsBrownianMotion B P) (h : IsBallConfiguration c r)
    {φ : ℝ → ℝ} (hreg : IsRegularlyLocated c r φ) :
    0 < P {ω | ∀ t, B t ω ∉ ballUnion c r} ↔
      IntegrableOn (fun t ↦ t * φ t ^ (d - 2)) (Ioi 1) :=
  (avoidableFrom_iff_brownian hd h (h.locallyFinite hreg.separated) hB).symm.trans
    (theorem2 hd h hreg)

end UB
