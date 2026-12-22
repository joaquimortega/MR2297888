# M04 Summable — Proposition 1

File `UnavoidableBalls/Summable.lean`. Depends on: M01, M02 (`harmonicOnNhd_tsum_div_norm_sub_pow`, `summable_div_norm_sub_pow`), M03 (`isPreconnected_compl_ballUnion`). `A = ballUnion c r`, `Ω = Aᶜ`, `κ = d-2 ≥ 1`.

```lean
theorem isSupersolution_tsum (hd : 3 ≤ d) (hr : ∀ n, 0 < r n) (hcl : IsClosed (ballUnion c r))
    {p : Space d} (hp : p ∉ ballUnion c r)
    (hs : Summable fun n ↦ (r n / ‖p - c n‖) ^ (d - 2)) :
    IsSupersolution univ (ballUnion c r) (fun x ↦ ∑' n, (r n / ‖x - c n‖) ^ (d - 2))
```

`(rₙ/‖x-cₙ‖)^κ = rₙ^κ/‖x-cₙ‖^κ` (`div_pow`). Take `bₙ = rₙ^κ`, `U = univ \ A = Ω` (open; `cₙ ∈ A`). *Superharmonic*: the sum is harmonic. *Nonnegative*: `tsum_nonneg`. *Boundary*: let `ξ ∈ A`, `ξ ∈ closedBall cₙ rₙ`. If `ξ = cₙ`
the filter `𝓝[Ω] ξ` is `⊥`. Otherwise the term `n` is continuous at `ξ` with value `≥ 1`, so it is `≥ 1 - δ` near `ξ`; and on `Ω` the sum is at least its `n`-th term (summable there by `summable_div_norm_sub_pow`, `Summable.le_tsum`).

```lean
theorem avoidableFrom_of_summable (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hcl : IsClosed (ballUnion c r)) (hconn : IsPreconnected (ballUnion c r)ᶜ)
    (h0 : (0 : Space d) ∉ ballUnion c r) (hs : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)) :
    AvoidableFrom (ballUnion c r) 0
```

Only finitely many indices are needed to be separated from a tail:
1. *Tail*. `aₙ = (rₙ/‖cₙ‖)^κ` is summable, so there is a finite set `F` with `∑_{n ∉ F} aₙ < 1/2` (`Summable.tsum_vanishing` or `tendsto_tsum_compl_atTop_zero`). Let `w x = ∑'_{n ∉ F} (rₙ/‖x-cₙ‖)^κ`, `w 0 < 1/2`.
2. *A far point*. Claim: for every `T' > 0` there is `x₀` with `‖x₀‖ = T'`, in no `closedBall cₙ rₙ` with `n ∉ F`, and `w x₀ ≤ σ := ∑_{n∉F} aₙ < 1/2`. (The paper applies the maximum principle to the harmonic measure of the tail; we do it with finite sums of truncated kernels, so that nothing has to be known about the tail.)
   For `s > 0` let `k_{a,s} y = (s / max s ‖y-a‖)^κ`, that is `min(1, (s/‖y-a‖)^κ)`, continuous on `ℝᵈ` and `≤ 1`. It is superharmonic on `ℝᵈ`: this is a local property (the condition is `∀ᶠ s → 0`); it is the constant `1` on `ball a s`, and on `{a}ᶜ` it is the minimum of a constant and a harmonic function (`SuperharmonicOn.min`); glue with `SuperharmonicOn.union`.
   For a finite set `G ⊆ ι \ F` let `w_G = ∑_{n∈G} k_{cₙ,rₙ}`, superharmonic on `ℝᵈ` (`SuperharmonicOn.sum`); `w_G 0 = ∑_{n∈G} aₙ ≤ σ` because `0 ∉ closedBall cₙ rₙ`. Let `μ` be its minimum on `sphere 0 T'` (compact, nonempty). Comparison of the constant `μ` with `w_G` on `ball 0 T'` gives `μ ≤ w_G 0 ≤ σ`. So `Z_G = {x ∈ sphere 0 T' | w_G x ≤ σ}` is compact and nonempty; `Z_G` decreases when `G` increases, so there is
   `x₀ ∈ ⋂_G Z_G` (`IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`, for the family `G ↦ Z_{G \ F}` indexed by all `G : Finset ι`). With `G = {n}`: `k_{cₙ,rₙ} x₀ ≤ σ < 1`, so `‖x₀-cₙ‖ > rₙ` and `k_{cₙ,rₙ} x₀ = (rₙ/‖x₀-cₙ‖)^κ`. All finite partial sums of `w x₀` are `≤ σ`, so `w x₀ ≤ σ`.
3. *The finitely many balls*. Take `T₁ > 0` with `closedBall cₙ rₙ ⊆ ball 0 T₁` for `n ∈ F`. For `‖x‖ = T' > T₁`: `g x ≤ ∑_{n∈F} (rₙ/(T'-‖cₙ‖))^κ → 0` as `T' → ∞`. Choose `T'` with `g < 1/2 - σ` on the sphere, and `x₀` as in 2. Then `x₀ ∈ Ω` (it is in no ball `n ∈ F`, since `T' > T₁`), and
   the whole sum `W x₀ = w x₀ + g x₀ < σ + (1/2 - σ) = 1/2`.
4. *Conclusion*. `W` is an upper function (`isSupersolution_tsum` with `p = 0`), so `harmonicMeasure univ A x₀ ≤ W x₀ < 1`, and by `harmonicMeasure_lt_one_of_isPreconnected` the same holds at `0`.

```lean
theorem proposition1 (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n))
    (hs : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)) : AvoidableFrom (ballUnion c r) 0
```

`isClosed_ballUnion`, `isPreconnected_compl_ballUnion`, `zero_notMem_ballUnion`, then the general form.

## Implementation notes

* `isSupersolution_tsum` is a case of `isSupersolution_tsum_div_norm_sub_pow` (M02), with one ball as the finite partial sum.
* Step 2 is split into two general lemmas: `superharmonicOn_div_max_norm_sub_pow` (the truncated kernel is superharmonic on `ℝᵈ`) and `exists_mem_sphere_forall_sum_le` (M01; the compactness argument). They are applied to the kernels with index in the complement of `F`, a subtype.
* Steps 2 and 3 are interchanged: the radius `T'` is chosen first, then `x₀` on that sphere.
