/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

T. Carroll, J. Ortega-Cerdà, *Configurations of balls in Euclidean space that Brownian motion
cannot avoid*, Ann. Acad. Sci. Fenn. Math. **32** (2007), 223–234 (MR2297888).

This file imports only `Mathlib` and contains every definition that appears in the statements of
the main theorems. It is copied verbatim into `UBChallenge.lean`, so it must stay free of project
imports.

## Conventions

* The space is `Space d = ℝᵈ`, with `3 ≤ d` in the main theorems.
* A family of balls is given by its centres `c : ι → Space d` and its radii `r : ι → ℝ`, for an
  arbitrary index type `ι`; the paper has `ι = ℕ`.
* `harmonicMeasure D A x` is the paper's `ω(x, ∂A; D \ A)`, by the method of Perron, Wiener and
  Brelot: the infimum at `x` of the nonnegative continuous superharmonic functions on `D \ A`
  whose lower limits on `A` are at least `1`. The case `D = univ` is the harmonic measure of the
  finite boundary of `ℝᵈ \ A`. For `d ≥ 3` it is the probability that Brownian motion started at
  `x` hits `A` (`UB.brownian_hitting_probability`, for the families of balls of the paper).
* A set `A` is avoidable from `p` if this harmonic measure at `p` is less than `1`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace UB

variable {d : ℕ} {ι : Type*}

/-- The Euclidean space `ℝᵈ`. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-! ## Harmonic measure and avoidable sets -/

/-- `v` is a (continuous) superharmonic function on `U`: it is continuous on `U`, and its value at
each point of `U` is at least its average on every small ball centred there. -/
structure SuperharmonicOn (v : Space d → ℝ) (U : Set (Space d)) : Prop where
  /-- `v` is continuous on `U`. -/
  continuousOn : ContinuousOn v U
  /-- The local super-mean-value property. -/
  setAverage_le : ∀ x ∈ U, ∀ᶠ s in 𝓝[>] (0 : ℝ), ⨍ y in ball x s, v y ≤ v x

/-- `v` is an upper function for the harmonic measure of `A` in `D`: it is superharmonic and
nonnegative on `D \ A`, and its lower limits at the points of `A` are at least `1`. -/
structure IsSupersolution (D A : Set (Space d)) (v : Space d → ℝ) : Prop where
  /-- `v` is superharmonic on `D \ A`. -/
  superharmonicOn : SuperharmonicOn v (D \ A)
  /-- `v` is nonnegative on `D \ A`. -/
  nonneg : ∀ x ∈ D \ A, 0 ≤ v x
  /-- The lower limits of `v` on `A` are at least `1`. -/
  boundary : ∀ ξ ∈ A, ∀ δ > 0, ∀ᶠ x in 𝓝[D \ A] ξ, 1 - δ ≤ v x

open Classical in
/-- The harmonic measure `ω(x, ∂A; D \ A)` of the part of the boundary of `D \ A` that lies in the
closed set `A`, at `x ∈ D \ A`: the infimum of the upper functions. It is `1` for `x ∈ A`, and it
has no meaning for `x ∉ D ∪ A`. -/
def harmonicMeasure (D A : Set (Space d)) (x : Space d) : ℝ :=
  if x ∈ A then 1 else sInf {t : ℝ | ∃ v, IsSupersolution D A v ∧ v x = t}

/-- The closed set `A` is avoidable from `p`: it does not have full harmonic measure at `p` in
`ℝᵈ \ A`. For the families of balls of the paper this means that Brownian motion started at `p`
has a positive probability of never hitting `A` (`UB.avoidableFrom_iff_brownian`). -/
def AvoidableFrom (A : Set (Space d)) (p : Space d) : Prop :=
  harmonicMeasure univ A p < 1

/-! ## Families of balls -/

/-- The union of the closed balls with centres `c n` and radii `r n`. -/
def ballUnion (c : ι → Space d) (r : ι → ℝ) : Set (Space d) :=
  ⋃ n, closedBall (c n) (r n)

/-- The closed balls with centres `c n` and radii `r n > 0` are pairwise disjoint and do not
contain the origin. -/
structure IsBallConfiguration (c : ι → Space d) (r : ι → ℝ) : Prop where
  /-- The radii are positive. -/
  pos : ∀ n, 0 < r n
  /-- The closed balls are pairwise disjoint. -/
  disjoint : ∀ n m, n ≠ m → Disjoint (closedBall (c n) (r n)) (closedBall (c m) (r m))
  /-- The origin lies in none of the balls. -/
  zero_notMem : ∀ n, (0 : Space d) ∉ closedBall (c n) (r n)

/-- The separation condition (S): `|cₙ - cₘ| ≥ 2ε` for `n ≠ m`, for some `ε > 0`. -/
def IsSeparated (c : ι → Space d) : Prop :=
  ∃ ε > 0, ∀ n m, n ≠ m → 2 * ε ≤ dist (c n) (c m)

/-- The balls are regularly located (p. 224): the centres are separated and uniformly dense, and
the radii are `rₙ = φ(|cₙ|)` for a positive decreasing (that is, nonincreasing) function `φ`. -/
structure IsRegularlyLocated (c : ι → Space d) (r : ι → ℝ) (φ : ℝ → ℝ) : Prop where
  /-- The separation condition (S). -/
  separated : IsSeparated c
  /-- Every ball of some fixed radius contains a centre. -/
  dense : ∃ R > 0, ∀ x, ∃ n, c n ∈ ball x R
  /-- The radius is a function of the distance of the centre to the origin. -/
  radius : ∀ n, r n = φ ‖c n‖
  /-- `φ` is positive. -/
  pos : ∀ t, 0 ≤ t → 0 < φ t
  /-- `φ` is nonincreasing. -/
  antitoneOn : AntitoneOn φ (Ici 0)

/-- The balls are `ψ`-regularly located (Remark on p. 231): the balls `B(cₙ, δψ(|cₙ|))` are
pairwise disjoint for some `δ > 0`, every ball `B(x, Rψ(|x|))` with `x ≠ 0` contains a centre, for
some `R`, and `rₙ = φ(|cₙ|)` with `φ` positive and nonincreasing. The positive function `ψ` has
comparable values at `y < x < 2y`. -/
structure IsPsiRegularlyLocated (c : ι → Space d) (r : ι → ℝ) (φ ψ : ℝ → ℝ) : Prop where
  /-- `ψ` is measurable. -/
  measurable_psi : Measurable ψ
  /-- `ψ` is positive. -/
  psi_pos : ∀ t, 0 < t → 0 < ψ t
  /-- `ψ(y) ≃ ψ(x)` for `y < x < 2y`. -/
  psi_comparable : ∃ C, ∀ y x, 0 < y → y < x → x < 2 * y → ψ y ≤ C * ψ x ∧ ψ x ≤ C * ψ y
  /-- The balls `B(cₙ, δψ(|cₙ|))` are pairwise disjoint. -/
  separated : ∃ δ > 0, ∀ n m, n ≠ m →
    Disjoint (ball (c n) (δ * ψ ‖c n‖)) (ball (c m) (δ * ψ ‖c m‖))
  /-- Every ball `B(x, Rψ(|x|))` contains a centre. -/
  dense : ∃ R > 0, ∀ x, x ≠ 0 → ∃ n, c n ∈ ball x (R * ψ ‖x‖)
  /-- The radius is a function of the distance of the centre to the origin. -/
  radius : ∀ n, r n = φ ‖c n‖
  /-- `φ` is positive. -/
  pos : ∀ t, 0 < t → 0 < φ t
  /-- `φ` is nonincreasing. -/
  antitoneOn : AntitoneOn φ (Ioi 0)

/-! ## Brownian motion -/

/-- `B` is a Brownian motion in `ℝᵈ` started at the origin: its coordinates are independent real
Brownian motions (in particular, almost all paths are continuous). -/
structure IsBrownianMotion {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → Space d)
    (P : Measure Ω) : Prop where
  /-- The coordinates are real Brownian motions. -/
  isBrownianReal : ∀ i, IsBrownianReal (fun t ω ↦ B t ω i) P
  /-- The coordinates are independent. -/
  iIndepFun : iIndepFun (fun i ω (t : ℝ≥0) ↦ B t ω i) P

end UB
