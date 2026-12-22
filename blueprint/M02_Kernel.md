# M02 Kernel — the functions `∑ (rₙ/|x - cₙ|)^(d-2)`

File `UnavoidableBalls/Kernel.lean`. Depends on: M01; Tau Ceti `NormPow` (`TauCeti.harmonicOnNhd_norm_sub_rpow_two_sub_finrank`), `Harmonic.Convergence`, `Harmonic.LogNorm`.
`κ = d - 2` (natural subtraction; `d ≥ 2`).

```lean
def potential (I : Finset ι) (c : ι → Space d) (ρ : ι → ℝ) (x : Space d) : ℝ :=
  ∑ n ∈ I, (ρ n / ‖x - c n‖) ^ (d - 2)

theorem harmonicOnNhd_div_norm_sub_pow (hd : 2 ≤ d) (a : Space d) (s : ℝ) :
    HarmonicOnNhd (fun x : Space d ↦ (s / ‖x - a‖) ^ (d - 2)) {a}ᶜ

theorem harmonicOnNhd_potential (hd : 2 ≤ d) (I : Finset ι) (hU : ∀ n ∈ I, c n ∉ U) :
    HarmonicOnNhd (potential I c ρ) U
```

For `x ≠ a`: `(s/‖x-a‖)^(d-2) = s^(d-2) * ‖x-a‖^(2 - d : ℝ)` (`Real.rpow_neg`, `Real.rpow_natCast`, `finrank_euclideanSpace_fin`). Use `HarmonicOnNhd.const_smul` and `harmonicAt_congr_nhds`.
Finite sums: induction on `I` with `HarmonicOnNhd.add` (or the sum lemma of Tau Ceti `Harmonic.Basic`).

```lean
theorem summable_div_norm_sub_pow (hU : IsOpen U) (hc : ∀ n, c n ∉ U) (hb : ∀ n, 0 ≤ b n)
    (hp : ∀ n, p ≠ c n) (hs : Summable fun n ↦ b n / ‖p - c n‖ ^ (d - 2)) (hx : x ∈ U) :
    Summable fun n ↦ b n / ‖x - c n‖ ^ (d - 2)
```

Let `ball x η ⊆ U`, `η > 0`. Then `‖x - cₙ‖ ≥ η` for all `n`, and `‖p - cₙ‖ ≤ ‖p - x‖ + ‖x - cₙ‖ ≤ (1 + ‖p-x‖/η) ‖x - cₙ‖ =: L ‖x - cₙ‖`. As `p ≠ cₙ`, `bₙ/‖x-cₙ‖^κ ≤ L^κ bₙ/‖p-cₙ‖^κ`. `Summable.of_nonneg_of_le`.

```lean
theorem harmonicOnNhd_tsum_div_norm_sub_pow (hd : 2 ≤ d) (hU : IsOpen U) (hc : ∀ n, c n ∉ U)
    (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, p ≠ c n)
    (hs : Summable fun n ↦ b n / ‖p - c n‖ ^ (d - 2)) :
    HarmonicOnNhd (fun x ↦ ∑' n, b n / ‖x - c n‖ ^ (d - 2)) U
```

`TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn` for the finite partial sums over `Finset ι`, `p = atTop` (which is `NeBot`). Local uniformity: near `x₀ ∈ U` with `ball x₀ (2η) ⊆ U`, for `x ∈ ball x₀ η`
one has `ball x η ⊆ U` and `‖p - x‖ ≤ ‖p - x₀‖ + η`, so the bound of the previous lemma holds with one constant `L`: `bₙ/‖x-cₙ‖^κ ≤ L^κ bₙ/‖p-cₙ‖^κ =: uₙ`, summable; `tendstoUniformlyOn_tsum`, then
`tendstoLocallyUniformlyOn_iff_forall_isCompact` or directly the definition of local uniform convergence (`U` open).

```lean
theorem harmonicMeasure_closedBall (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (hx : x ∉ closedBall a s) :
    harmonicMeasure univ (closedBall a s) x = (s / ‖x - a‖) ^ (d - 2)
```

Let `A = closedBall a s`, `u x = (s/‖x-a‖)^κ`, `κ ≥ 1`. *Upper bound*: `u` is an upper function: harmonic on `Aᶜ` (`a ∈ A`), nonnegative, continuous at each `ξ ∈ A` with `ξ ≠ a`, and `u ξ ≥ 1` since
`‖ξ-a‖ ≤ s`; for `ξ = a` the filter `𝓝[univ \ A] a` is `⊥`. *Lower bound*: let `v` be an upper function and `T > ‖x-a‖`. On `U = ball a T \ A` compare `h = u - (s/T)^κ` with `v`:
at `z ∈ frontier U`, either `z ∈ A`, where `v ≥ 1 - δ` near `z` and `h ≤ u ≤ 1` on `Aᶜ`; or `‖z-a‖ = T`, where `h` is continuous with `h z = 0`, and `v ≥ 0`. So `u x - (s/T)^κ ≤ v x`; let `T → ∞`
(`(s/T)^κ → 0` because `κ ≠ 0`). Then `le_harmonicMeasure`.

```lean
theorem harmonicMeasure_closedBall_two {a x : Space 2} {s : ℝ} (hs : 0 < s) :
    harmonicMeasure univ (closedBall a s) x = 1
```

If `x ∈ A`, trivial. Otherwise `≤ 1` is general, and for an upper function `v` and `T > ‖x-a‖` compare `h y = 1 - log(‖y-a‖/s)/log(T/s)` with `v` on `ball a T \ A`: `h` is harmonic
(`TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm`, in dimension 2), `h ≤ 1` on `Aᶜ`, `h = 0` on `‖y-a‖ = T`. So `v x ≥ 1 - log(‖x-a‖/s)/log(T/s) → 1` as `T → ∞`.

## Implementation notes

* `isSupersolution_tsum_div_norm_sub_pow` was added: a sum `∑ bₙ |x - cₙ|^(2-d)` with nonnegative weights is an upper function of `A` if the centres are interior to `A` and at every other point of `A` some finite partial sum is at least `1`.
  It gives the upper bound in `harmonicMeasure_closedBall` (one centre), `isSupersolution_tsum` (M04) and `harmonicMeasure_clusters_le` (M08).
* The two lower bounds (`d ≥ 3` and `d = 2`) use one private comparison in the annulus, `le_of_annulus`, which is a case of `IsSupersolution.le_of_frontier` (M01).
* `summable_div_norm_sub_pow` and the local uniform convergence use one private termwise estimate, `div_norm_sub_pow_le`; the uniform convergence is checked on the balls `ball x₀ η`, directly from the definition.
