# M11 Brownian — harmonic measure and Brownian motion

File `UnavoidableBalls/Brownian.lean` (and `Main.lean`). Depends on: M10; Mathlib `Probability.BrownianMotion.Basic`. `E` is the expectation, `P` a probability measure. Coordinates: `B t ω i`.

```lean
theorem IsBrownianMotion.isProbabilityMeasure (hd : d ≠ 0) (hB : IsBrownianMotion B P) :
    IsProbabilityMeasure P

theorem IsBrownianMotion.aemeasurable (hB : IsBrownianMotion B P) (t : ℝ≥0) :
    AEMeasurable (B t) P

theorem IsBrownianMotion.ae_continuous (hB : IsBrownianMotion B P) :
    ∀ᵐ ω ∂P, Continuous (B · ω) ∧ B 0 ω = 0
```

From one coordinate (`IsGaussianProcess.isProbabilityMeasure`), `d ≠ 0`. `B t` is a.e. measurable because its coordinates are (`aemeasurable_pi_iff`, the measurable equivalence `EuclideanSpace.measurableEquiv`/`WithLp.ofLp`). Continuity and `B 0 = 0`: finite intersection over the coordinates of `cont` and `eval_zero_ae_eq_zero`; continuity in
`EuclideanSpace` is coordinatewise (`PiLp.continuous_ofLp`, `continuous_pi_iff`).

```lean
theorem IsBrownianMotion.indepFun_increment (hB : IsBrownianMotion B P) (s δ : ℝ≥0)
    (T : Finset ℝ≥0) (hT : ∀ t ∈ T, t ≤ s) :
    IndepFun (fun ω ↦ B (s + δ) ω - B s ω) (fun ω (t : T) ↦ B t ω) P
```

Only finite sets of times `T` are used, so every map is a.e. measurable. For each `i`, `IsPreBrownianReal.indepFun_shift`, composed with evaluations: `X_i = B^i(s+δ) - B^i(s)` is independent of `Y_i = (B^i t)_{t∈T}`. The pairs `(X_i, Y_i)`, `i < d`, are independent (`iIndepFun.comp` for the processes). Hence `(X_i)_i` is independent of `(Y_i)_i`:
the law of `((X_i, Y_i))_i` is the product of the laws of the pairs (`iIndepFun_iff_map_fun_eq_pi_map`), and each of these is a product (`indepFun_iff_map_prod_eq_prod_map_map`); rearrange the product measure (`MeasurableEquiv.arrowProdEquivProdArrow`, `measurePreserving_arrowProdEquivProdArrow`). Other way: all `d(1+#T)` real variables are jointly Gaussian and the covariances vanish
(`IsGaussianProcess.indepFun_of_covariance_eq_zero`).

```lean
theorem exists_abs_integral_increment_sub_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space d},
      d ≠ 0 → IsBrownianMotion B P → ∀ {f : Space d → ℝ} {M η : ℝ} {y : Space d}, Continuous f →
      (∀ x, |f x| ≤ M) → 0 < η → HarmonicOnNhd f (ball y η) → ∀ s δ : ℝ≥0,
      |∫ ω, f (y + (B (s + δ) ω - B s ω)) ∂P - f y| ≤ C * M * δ ^ 2 / η ^ 4
```

Let `Z = B(s+δ) - B(s)`. If `δ = 0`, `Z = 0` and both sides vanish. Its coordinates are independent with law `N(0,δ)` (`IsPreBrownianReal.shift`, `hasLaw_eval`), so the law `μ` of `Z` has the density `γ(z) = (2πδ)^(-d/2) exp(-|z|²/(2δ))` with respect to Lebesgue measure: product of `gaussianPDF`, transported by the volume preserving equivalence
`EuclideanSpace.volume_preserving_measurableEquiv`. A radial density.
1. *Mean value*: `∫_{|z|<η} f(y+z)γ(z) dz = f(y) ∫_{|z|<η} γ(z)dz`. By layer cake: `γ(z) = ∫_0^∞ 1_{γ(z) > t}dt` and `{z : γ(z) > t}` is a ball `ball 0 s(t)` (or empty), so for each `t`, `∫_{ball 0 (min s(t) η)} f(y+z)dz = f(y)|ball|` by the mean value property on balls (for radii `< η`: `HarmonicOnNhd.setAverage_ball_eq`; for radius `η` pass to the limit, or work with `η' < η`),
   and Fubini. Alternatively polar coordinates (`Measure.integral_…toSphere`, `HarmonicOnNhd.integral_toSphere_eq`).
2. *Tail*: `|E f(y+Z) - f(y)| ≤ 2M P(|Z| ≥ η) ≤ 2M E|Z|⁴/η⁴`, and `E|Z|⁴ ≤ d² max_i E Z_i⁴·… = C_d δ²`; the fourth moment of `N(0,δ)` is `3δ²` (`Z_i = √δ·N(0,1)`; the constant can be `∫|z|⁴ dγ₁` for the standard Gaussian, no explicit value is needed: scaling suffices).

```lean
theorem exists_stopping (hd : d ≠ 0) (hB : IsBrownianMotion B P) {f : Space d → ℝ}
    (hf : Continuous f) (hfb : ∃ M, ∀ x, |f x| ≤ M) {K : Set (Space d)} (hK : IsClosed K)
    (hfK : HarmonicOnNhd f Kᶜ) (x : Space d) (t : ℝ≥0) :
    ∃ S : Ω → ℝ≥0, AEMeasurable S P ∧ AEMeasurable (fun ω ↦ B (S ω) ω) P ∧ (∀ ω, S ω ≤ t) ∧
      (∀ᵐ ω ∂P, (∀ s < S ω, x + B s ω ∉ K) ∧ (x + B (S ω) ω ∈ K ∨ S ω = t)) ∧
      ∫ ω, f (x + B (S ω) ω) ∂P = f x
```

Let `X_s = x + B_s`. We may modify `B` on a null set so that all paths are continuous with `B 0 = 0`, each `B s` is measurable? (Use `aemeasurable` versions at the countably many dyadic times only.) Fix `|f| ≤ M`.
1. *Grid*. `t_{m,k} = k t/2^m`, `0 ≤ k ≤ 2^m`. For `η > 0` let `K_η = Metric.cthickening η K` (closed; empty if `K = ∅`; if `z ∉ K_η`, then `ball z η ⊆ Kᶜ`; `⋂_η K_η = K` as `K` is closed). `T_{m,η}` = the first `t_{m,k}` with `X_{t_{m,k}} ∈ K_η`, or `t` if there is none.
2. *`|E f(X_{T_{m,η}}) - f(x)| ≤ 2^m · C M (t/2^m)²/η⁴`*. Telescoping: `f(X_{T}) - f(X_0) = ∑_{k<2^m} 1_{T > t_{m,k}} (f(X_{t_{m,k+1}}) - f(X_{t_{m,k}}))` (on `{T > t_{m,k}}` the points `X_{t_{m,0}}, …, X_{t_{m,k}}` are outside `K_η`). The event `{X_{t_{m,l}} ∉ K_η, l ≤ k}` and `X_{t_{m,k}}` depend on the path up to `t_{m,k}`, the increment is independent of it; by Fubini
   (`IndepFun`, law of the pair is the product law) the expectation of the `k`-th term is `E[1_{…} g(X_{t_{m,k}})]`, `g(y) = E f(y + increment) - f(y)`, and `|g(y)| ≤ CM(t/2^m)²/η⁴` for `y ∉ K_η`, since then `ball y η ⊆ Kᶜ`.
3. *`m → ∞`*. The grids are nested, so `T_{m,η}` is nonincreasing in `m`; let `T_η = inf_m T_{m,η}`. By continuity of the path `f(X_{T_{m,η}}) → f(X_{T_η})`, and by dominated convergence `E f(X_{T_η}) = f(x)`.
4. *`η = 1/j → 0`*. `K_η` decreases, so `T_{1/j}` is nondecreasing in `j`; `S = sup_j T_{1/j} ≤ t`, `E f(X_S) = f(x)`.
5. *Paths* (`X` continuous). (a) If `S < t`, then `T_{1/j} < t` for all `j`, `X_{T_{1/j}} ∈ K_{1/j}` (limit of the points `X_{T_{m,1/j}} ∈ K_{1/j}`, closed), so `X_S ∈ K_η` for every `η > 0` (closed sets, decreasing), `X_S ∈ K`. (b) If `X_s ∈ K` with `s ≤ t`, then `S ≤ s`: for each `j`, `X` is in `K_{1/j}` for all times near `s`, so for large `m` some grid point close to `s` has `X ∈ K_{1/j}`, whence `T_{1/j} ≤ s + ε`.
   So `X_s ∉ K` for `s < S`.
6. *Measurability*: `T_{m,η}` is a measurable function of finitely many `B t_{m,k}`; `T_η`, `S` are countable infima and suprema; `ω ↦ B (S ω) ω` is an a.e. limit of `B (T_{m,η} ω) ω`, which takes finitely many forms.

```lean
theorem IsBrownianMotion.tendsto_measure_ball (hd : d ≠ 0) (hB : IsBrownianMotion B P)
    (x : Space d) (R : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ P {ω | x + B t ω ∈ ball 0 R}) atTop (𝓝 0)
```

`{|x+B_t| < R} ⊆ {|x_0 + B_t^0| < R}`, and `B_t^0` has law `N(0,t)`: probability at most `2R·(2πt)^(-1/2) → 0` (bound of the density), or by scaling and dominated convergence.

```lean
theorem brownian_hitting_probability (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hdisj : ∀ n m, n ≠ m → Disjoint (closedBall (c n) (r n)) (closedBall (c m) (r m)))
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) (hB : IsBrownianMotion B P)
    (x : Space d) :
    P {ω | ∃ t, x + B t ω ∈ ballUnion c r} =
      ENNReal.ofReal (harmonicMeasure univ (ballUnion c r) x)
```

Let `A`, `ω` as in M10, `h = P(∃ s, x + B_s ∈ A)`, `h_t = P(∃ s ≤ t, x+B_s ∈ A)`, `h_t ↑ h` (`measure_iUnion_eq_iSup` for the monotone countable family `t ∈ ℕ`; outer measure is enough). By `exists_stopping` the event `{∃ s ≤ t, X_s ∈ A}` is a.s. equal to `{X_S ∈ A}`.
* *`h ≤ ω x`*: `f = ω` (continuous, `0 ≤ ω ≤ 1`, harmonic off `K = A`; `ω = 1` on `A`): `ω x = E ω(X_S) ≥ P(X_S ∈ A) = h_t`. Let `t → ∞`.
* *`h ≥ ω x`*: with `F_j, R_j, s_j` of `exists_exhaustion`, `K = F_j ∪ (ball 0 R_j)ᶜ` (closed), `f = s_j`. `s_j(x) = E s_j(X_S)`. On `{X_S ∈ F_j}`: `s_j = 1` and the path hits `A`. On `{X_S ∉ ball 0 R_j}`: `s_j = 0`. Otherwise `X_S ∉ K`, `S = t` and `X_t ∈ ball 0 R_j`. So `s_j(x) ≤ h + P(X_t ∈ ball 0 R_j)`; let `t → ∞` (`tendsto_measure_ball`), then `j → ∞`.

```lean
theorem avoidableFrom_iff_brownian (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) (hB : IsBrownianMotion B P) :
    AvoidableFrom (ballUnion c r) 0 ↔ 0 < P {ω | ∀ t, B t ω ∉ ballUnion c r}
```

With `x = 0`: `P(∃ t, B_t ∈ A) = ofReal(ω 0)`. The event is null measurable (`{∃ s ≤ t, X_s ∈ A} =ᵐ {X_S ∈ A}`; union over `t ∈ ℕ`), so `P(∀ t, B_t ∉ A) = 1 - ofReal(ω 0)`, positive iff `ω 0 < 1`.

## `Main.lean`
`proposition1_brownian`, `theorem1_brownian`, `theorem2_brownian`: combine `proposition1`, `theorem1`, `theorem2` with `avoidableFrom_iff_brownian` (local finiteness from `IsBallConfiguration.locallyFinite`).
