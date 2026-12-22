# M09 Addendum — Lemma 3 and Proposition 3 (Rosay)

File `UnavoidableBalls/Addendum.lean`. Depends on: M01; Tau Ceti `PDE.Harnack.Basic`, `PDE.PoissonIntegral.Ball`, `Harmonic.MeanValue.Basic`. `σ = volume.toSphere`, the surface measure of the unit sphere, `|σ| = σ(univ) ∈ (0,∞)`. `ω = harmonicMeasure univ A`.
The paper's `u_E ≡ 1` q.e. on `∂E` is replaced by upper functions, so no capacity is needed.

```lean
theorem lemma3 (hd : 3 ≤ d) (hA : IsClosed A) (hp : p ∉ A) (hav : AvoidableFrom A p) :
    ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀,
      3 / 4 * (volume : Measure (Space d)).toSphere.real univ <
        (volume : Measure (Space d)).toSphere.real
          {θ | R • (θ : Space d) ∉ A ∧ harmonicMeasure univ A (R • (θ : Space d)) ≤ 1 / 4}
```

1. By `exists_harmonicMeasure_lt` there is `q ∉ A` with `ω q < 1/32`, and by `exists_isSupersolution_lt` an upper function `v` with `v q < 1/32`.
2. For `R > 0` let `G_R = {θ | R•θ ∈ A ∨ v(R•θ) > 1/4}` ⊆ unit sphere. It is open: if `R•θ ∉ A` and `v(R•θ) > 1/4`, continuity of `v` on the open set `Aᶜ`; if `R•θ ∈ A`, then near `R•θ` a point is in `A` or satisfies `v ≥ 1 - 1/2 > 1/4`. The complement of `G_R` is contained in the set of the statement, because `ω ≤ v` on `Aᶜ`.
   So it is enough that `σ(G_R) < |σ|/4` for large `R`.
3. Let `R > |q|`, and let `k ⊆ G_R` be compact (`IsOpen.measure_eq_iSup_isCompact`, inner regularity). Urysohn (`exists_continuous_zero_one_of_isClosed` in `Space d`, for the disjoint closed sets `sphere 0 R \ R•G_R` and `R•k`): `g : Space d → [0, 1/4]` continuous, `g = 1/4` on `R•k`, `g = 0` on `sphere 0 R \ R•G_R`. Let `H` be harmonic on `ball 0 R`, continuous on the closed ball, `H = g` on the sphere (`TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere`).
   `0 ≤ H ≤ 1/4` (comparison with constants).
4. `H ≤ v` on `U = ball 0 R \ A`: at `z ∈ frontier U`: if `z ∈ A`, `v ≥ 1 - δ` near `z` and `H ≤ 1/4`. If `z ∉ A`, then `‖z‖ = R`, `z = R•θ`; if `θ ∉ G_R`, `H z = 0 ≤ v`; if `θ ∈ G_R`, `H z ≤ 1/4 < v z`; `H` is continuous on the closed ball and `v` at `z`. So `H q ≤ v q < 1/32`.
5. Harnack: for `|q| < t < R`, `InnerProductSpace.HarmonicOnNhd.le_div_pow_mul_of_nonneg` with `x = 0`, `y = q`: if `closedBall q s ⊆ ball 0 R`, that is `s < R - |q|`, and `r₁ + |q| ≤ s`: `H 0 ≤ (s/r₁)^d H q`. With `s = R - |q| - 1`, `r₁ = s - |q|`: `(s/r₁)^d → 1` as `R → ∞`, so it is `< 2` for `R ≥ R₀`. Hence `H 0 < 1/16`.
6. Mean value property (`InnerProductSpace.HarmonicOnNhd.integral_toSphere_eq_of_continuousOn`): `∫ H(R•θ) dσ = |σ| H 0 < |σ|/16`, and `∫ g(R•θ) dσ ≥ σ(k)/4`. So `σ(k) ≤ 4 (s/r₁)^d |σ|/32 = (s/r₁)^d|σ|/8`. Taking the supremum over `k`: `σ(G_R) ≤ (s/r₁)^d|σ|/8 < |σ|/4`.

```lean
theorem proposition3 (hd : 3 ≤ d) (hA : IsClosed A) (hB : IsClosed B)
    (hconn : IsPreconnected (A ∪ B)ᶜ) (hp : p ∉ A) (hAp : AvoidableFrom A p) (hq : q ∉ B)
    (hBq : AvoidableFrom B q) (hx : x ∉ A ∪ B) : AvoidableFrom (A ∪ B) x
```

`R` larger than both `R₀`. The two sets of Lemma 3 have measure `> 3/4|σ|`, so they meet: there is `p' = R•θ ∉ A ∪ B` with `ω_A p' ≤ 1/4`, `ω_B p' ≤ 1/4` (if disjoint, `σ(X)+σ(Y) ≤ |σ|`; `X` is measurable enough: use `measure_union_add_inter`-type inequalities for outer measure: `σ(Xᶜ) < |σ|/4`… note that `X` may not be known to be measurable;
in step 2 the closed, hence measurable, set `G_Rᶜ ⊆ X` has measure `> 3/4|σ|`: prove Lemma 3 through a private lemma giving a closed subset `Z ⊆ X`, and use the closed subsets here). Take upper functions `v_A`, `v_B` with values `< 3/8` at `p'`. `v_A + v_B` is an upper function for `A ∪ B` (`add_union`), so `harmonicMeasure univ (A∪B) p' < 3/4 < 1`; then
`harmonicMeasure_lt_one_of_isPreconnected`.

## Implementation notes

* Lemma 3 is proved through the private lemma `lemma3_aux`, which gives a closed set `Z` of directions, the complement of `G_R`; Proposition 3 uses the closed sets. The measurability of the set in the statement of Lemma 3 is neither proved nor needed.
* Steps 3–6 for one compact set are the private lemma `measureReal_le_of_isCompact`; the limit of the constant of Harnack's inequality is `tendsto_harnack_ratio`, and the openness of `G_R` follows from `isOpen_setOf_mem_or_lt`. The comparison in step 4 is `IsSupersolution.le_of_frontier` (M01).
