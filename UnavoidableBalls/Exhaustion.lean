/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Kernel
public import UnavoidableBalls.Geometry
import TauCeti.Analysis.PDE.Perron.Barrier
import TauCeti.Analysis.PDE.Harnack.Convergence

/-!
# The harmonic measure of a family of balls

For a locally finite family of disjoint closed balls, `x ↦ ω(x, ∂A; ℝᵈ \ A)` is harmonic outside
the balls and tends to `1` at the balls, and it is the limit of the solutions of Dirichlet
problems in bounded domains. This shows that `UB.harmonicMeasure` is the harmonic measure of the
paper, and it is used in the comparison with Brownian motion.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r : ι → ℝ}

/-- For finitely many disjoint closed balls in `B(0, R)` there is a continuous function that is `1`
on the balls, `0` outside `B(0, R)` and harmonic in between. -/
theorem exists_dirichlet_solution (hd : 3 ≤ d) (I : Finset ι) (hr : ∀ n ∈ I, 0 < r n)
    (hdisj : ∀ n ∈ I, ∀ m ∈ I, n ≠ m → Disjoint (closedBall (c n) (r n)) (closedBall (c m) (r m)))
    {R : ℝ} (hR : 0 < R) (hI : ∀ n ∈ I, closedBall (c n) (r n) ⊆ ball 0 R) :
    ∃ s : Space d → ℝ, Continuous s ∧ (∀ x, 0 ≤ s x) ∧ (∀ x, s x ≤ 1) ∧
      (∀ n ∈ I, ∀ x ∈ closedBall (c n) (r n), s x = 1) ∧ (∀ x ∉ ball 0 R, s x = 0) ∧
      HarmonicOnNhd s (ball 0 R \ ⋃ n ∈ I, closedBall (c n) (r n)) := by
  sorry

/-- **Exhaustion.** The harmonic measure of the balls is the limit of the harmonic measures of
finitely many of them in large balls. -/
theorem exists_exhaustion (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hdisj : ∀ n m, n ≠ m → Disjoint (closedBall (c n) (r n)) (closedBall (c m) (r m)))
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    ∃ (F : ℕ → Set (Space d)) (R : ℕ → ℝ) (s : ℕ → Space d → ℝ),
      (∀ j, IsClosed (F j) ∧ F j ⊆ ballUnion c r ∧ F j ⊆ ball 0 (R j) ∧ 0 < R j) ∧
      (∀ j, Continuous (s j) ∧ (∀ x, 0 ≤ s j x) ∧ (∀ x, s j x ≤ 1) ∧ (∀ x ∈ F j, s j x = 1) ∧
        (∀ x ∉ ball 0 (R j), s j x = 0) ∧ HarmonicOnNhd (s j) (ball 0 (R j) \ F j)) ∧
      ∀ x, Tendsto (fun j ↦ s j x) atTop (𝓝 (harmonicMeasure univ (ballUnion c r) x)) := by
  sorry

/-- The harmonic measure of the balls is a harmonic function outside the balls. -/
theorem harmonicOnNhd_harmonicMeasure (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hdisj : ∀ n m, n ≠ m → Disjoint (closedBall (c n) (r n)) (closedBall (c m) (r m)))
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    HarmonicOnNhd (harmonicMeasure univ (ballUnion c r)) (ballUnion c r)ᶜ := by
  sorry

/-- The harmonic measure of the balls is a continuous function on `ℝᵈ`: it has boundary values `1`
at the balls. -/
theorem continuous_harmonicMeasure (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hdisj : ∀ n m, n ≠ m → Disjoint (closedBall (c n) (r n)) (closedBall (c m) (r m)))
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    Continuous (harmonicMeasure univ (ballUnion c r)) := by
  sorry

/-- The balls are avoidable from `p` if and only if infinity has positive harmonic measure (p. 223):
there is a harmonic function `u` with values in `[0, 1]` outside the balls that vanishes at the
balls and is positive at `p`. -/
theorem avoidableFrom_iff_exists_harmonic (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hdisj : ∀ n m, n ≠ m → Disjoint (closedBall (c n) (r n)) (closedBall (c m) (r m)))
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) {p : Space d}
    (hp : p ∉ ballUnion c r) :
    AvoidableFrom (ballUnion c r) p ↔
      ∃ u : Space d → ℝ, Continuous u ∧ HarmonicOnNhd u (ballUnion c r)ᶜ ∧ (∀ x, 0 ≤ u x) ∧
        (∀ x, u x ≤ 1) ∧ (∀ x ∈ ballUnion c r, u x = 0) ∧ 0 < u p := by
  sorry

end UB
