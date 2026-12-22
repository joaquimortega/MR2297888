/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Summable
public import UnavoidableBalls.Annuli

/-!
# Regularly located balls: Theorem 2, Lemma 2 and the Remark on p. 231

The general case of `ψ`-regularly located balls is proved first, from Proposition 1 and the
criterion of `UnavoidableBalls.Annuli`. Theorem 2 is the case `ψ = 1`, and Lemma 2 is a consequence
of Theorem 2; in the paper Theorem 2 is deduced from Theorem 1 and Lemma 2.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r : ι → ℝ} {φ ψ : ℝ → ℝ}

theorem IsPsiRegularlyLocated.locallyFinite (h : IsBallConfiguration c r)
    (hreg : IsPsiRegularlyLocated c r φ ψ) :
    LocallyFinite fun n ↦ closedBall (c n) (r n) := by
  sorry

/-- The dyadic form of the integral `∫^∞ x φ(x)^(d-2) ψ(x)^(-d) dx`. -/
theorem integrableOn_iff_summable_dyadic (hd : 3 ≤ d) (hψm : Measurable ψ)
    (hψ : ∀ t, 0 < t → 0 < ψ t)
    (hψC : ∃ C, ∀ y x, 0 < y → y < x → x < 2 * y → ψ y ≤ C * ψ x ∧ ψ x ≤ C * ψ y)
    (hφ : ∀ t, 0 < t → 0 < φ t) (hanti : AntitoneOn φ (Ioi 0)) :
    IntegrableOn (fun t ↦ t * φ t ^ (d - 2) / ψ t ^ d) (Ioi 1) ↔
      Summable fun k : ℕ ↦ φ (2 ^ (k + 1)) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d := by
  sorry

/-- **Remark on p. 231.** `ψ`-regularly located disjoint closed balls are avoidable if and only if
`∫^∞ x φ(x)^(d-2) ψ(x)^(-d) dx < ∞`. -/
theorem avoidableFrom_iff_integrableOn_psi (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hreg : IsPsiRegularlyLocated c r φ ψ) :
    AvoidableFrom (ballUnion c r) 0 ↔
      IntegrableOn (fun t ↦ t * φ t ^ (d - 2) / ψ t ^ d) (Ioi 1) := by
  sorry

/-- **Theorem 2.** Let `d ≥ 3` and let the balls be regularly located. The collection of balls is
avoidable if and only if `∫^∞ r φ(r)^(d-2) dr < ∞`. -/
theorem theorem2 (hd : 3 ≤ d) (h : IsBallConfiguration c r) (hreg : IsRegularlyLocated c r φ) :
    AvoidableFrom (ballUnion c r) 0 ↔ IntegrableOn (fun t ↦ t * φ t ^ (d - 2)) (Ioi 1) := by
  sorry

/-- **Lemma 2.** If the balls are regularly located and `r² φ(r)^(d-2)` is an unbounded function of
`r`, then the collection of balls is unavoidable. -/
theorem lemma2 (hd : 3 ≤ d) (h : IsBallConfiguration c r) (hreg : IsRegularlyLocated c r φ)
    (hunb : ¬ BddAbove ((fun t ↦ t ^ 2 * φ t ^ (d - 2)) '' Ici 0)) :
    ¬ AvoidableFrom (ballUnion c r) 0 := by
  sorry

/-- In the proof of Theorem 2 (p. 229): for regularly located balls the sum `∑ (rₙ / |cₙ|)^(d-2)`
and the integral `∫^∞ r φ(r)^(d-2) dr` converge or diverge together. -/
theorem summable_iff_integrableOn (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hreg : IsRegularlyLocated c r φ) :
    (Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)) ↔
      IntegrableOn (fun t ↦ t * φ t ^ (d - 2)) (Ioi 1) := by
  sorry

end UB
