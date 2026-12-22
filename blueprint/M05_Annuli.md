# M05 Annuli — the comparison in one annulus and the iteration

File `UnavoidableBalls/Annuli.lean`. Depends on: M01, M02. `κ = d-2 ≥ 1`. This replaces `P_j`, `Q_j` (suprema of probabilities) of the paper by a recursion for `1 - v`, `v` any upper function; no Markov property is needed.

```lean
theorem le_harmonicMeasure_ball (hd : 3 ≤ d) (hA : IsClosed A) (I : Finset ι) (hR : 0 < R)
    (hρ : ∀ n ∈ I, 0 < ρ n) (hsub : ∀ n ∈ I, closedBall (c n) (ρ n) ⊆ A)
    (hc : ∀ n ∈ I, ‖c n‖ ≤ 2 * R) (hK : 0 < K)
    (hu : ∀ ξ ∈ frontier A, ‖ξ‖ ≤ 16 * R → potential I c ρ ξ ≤ K)
    (hx : x ∈ ball 0 (16 * R) \ A) :
    (potential I c ρ x - ∑ n ∈ I, (ρ n / (14 * R)) ^ (d - 2)) / K ≤
      harmonicMeasure (ball 0 (16 * R)) A x
```

Let `D = ball 0 (16R)`, `U = D \ A` (open, bounded), `u = potential I c ρ`, `b = ∑_{n∈I} (ρₙ/(14R))^κ`, `h = (u - b)/K`. For `n ∈ I`, `cₙ` is an interior point of `A`, so `u` is harmonic on `Aᶜ` and continuous at every point of `(interior A)ᶜ`.
Let `v` be an upper function for `(D, A)`; we show `h ≤ v` on `U` with `SuperharmonicOn.le_of_frontier`. Let `z ∈ frontier U`; then `z ∉ interior A`, `‖z‖ ≤ 16R`.
* `z ∈ A`: then `z ∈ frontier A`, `u z ≤ K`, `b ≥ 0`; by continuity `h ≤ 1 + δ/2` near `z`, and `v ≥ 1 - δ/2` near `z` in `U`.
* `z ∉ A`: then `‖z‖ = 16R` (otherwise `z` would be in the open set `U`, disjoint from its frontier), `‖z - cₙ‖ ≥ 14R`, so `u z ≤ b`, `h z ≤ 0`, and `h ≤ δ` near `z`; `v ≥ 0` on `U`.
Then `le_harmonicMeasure`.

```lean
theorem one_sub_le_of_annulus (hA : IsClosed A) {v : Space d → ℝ}
    (hv : IsSupersolution univ A v) (hR : 0 < R) {m δ : ℝ} (hm : 0 ≤ m)
    (hvm : ∀ x ∈ closedBall 0 (16 * R) \ A, 1 - v x ≤ m)
    (hδ : ∀ x ∈ closedBall 0 R \ A, δ ≤ harmonicMeasure (ball 0 (16 * R)) A x) :
    ∀ x ∈ closedBall 0 R \ A, 1 - v x ≤ m * (1 - δ)
```

If `m = 0`: `x ∈ closedBall 0 (16R) \ A`, so `1 - v x ≤ 0`. If `m > 0`: `v' = (v - (1-m))/m` is an upper function for `(ball 0 (16R), A)`: superharmonic (`add_const`, `const_mul`, `mono`), nonnegative because `1 - v ≤ m`, and near `ξ ∈ A`, `v ≥ 1 - mδ'` gives
`v' ≥ 1 - δ'` (the filter `𝓝[D \ A] ξ` is finer than `𝓝[Aᶜ] ξ`). So for `x ∈ closedBall 0 R \ A` (contained in `D`): `δ ≤ harmonicMeasure D A x ≤ v' x`, that is `1 - v x ≤ m (1 - δ)`.

```lean
theorem not_avoidableFrom_of_not_summable (hd : 3 ≤ d) (hA : IsClosed A)
    (h0 : (0 : Space d) ∉ A) {lam : ℝ} (hlam : 0 < lam) (I : ℕ → Finset ι) (ρ : ℕ → ι → ℝ)
    (K : ℕ → ℝ) (hρ : ∀ k, ∀ n ∈ I k, 0 < ρ k n)
    (hsub : ∀ k, ∀ n ∈ I k, closedBall (c n) (ρ k n) ⊆ A)
    (hlo : ∀ k, ∀ n ∈ I k, lam * 2 ^ k ≤ ‖c n‖)
    (hhi : ∀ k, ∀ n ∈ I k, ‖c n‖ ≤ lam * 2 ^ (k + 1)) (hK : ∀ k, 0 < K k)
    (hu : ∀ k, ∀ ξ ∈ frontier A, ‖ξ‖ ≤ 16 * (lam * 2 ^ k) → potential (I k) c (ρ k) ξ ≤ K k)
    (hdiv : ¬ Summable fun k ↦ (∑ n ∈ I k, (ρ k n / ‖c n‖) ^ (d - 2)) / K k) :
    ¬ AvoidableFrom A 0
```

Let `R_k = lam 2^k`, `S_k = ∑_{n∈I k} (ρ k n/‖cₙ‖)^κ ≥ 0`, `δ_k = 2^(-κ-1) S_k/K_k`, `D_k = ball 0 (16 R_k)`.
1. *`δ_k ≤ harmonicMeasure D_k A x` for `x ∈ closedBall 0 R_k \ A`*. For `n ∈ I k`, `R_k ≤ ‖cₙ‖ ≤ 2R_k`, so `‖x - cₙ‖ ≤ 2‖cₙ‖` and `u x ≥ 2^(-κ) S_k` (`x ≠ cₙ` since `cₙ ∈ A`); and `14 R_k ≥ 7‖cₙ‖ ≥ 4‖cₙ‖`, so `b ≤ 4^(-κ) S_k ≤ 2^(-κ-1) S_k` because `κ ≥ 1`.
   So `(u x - b)/K_k ≥ δ_k`. If `I k = ∅` both sides are clear (`δ_k = 0`).
2. *`0 ≤ δ_k ≤ 1`*: at `x = 0 ∉ A`, `δ_k ≤ harmonicMeasure D_k A 0 ≤ 1`.
3. *Residue*. `∑ δ_k = ∞`, so for some `i ∈ {0,1,2,3}`, `∑_j δ_{i+4j} = ∞`. Proof that `∃ i : Fin 4, ¬ Summable fun j : ℕ ↦ δ (i + 4 * j)` from `h0 : ∀ k, 0 ≤ δ k`, `h : ¬ Summable δ` (checked by the referee):
   ```lean
   by_contra! hc
   refine h ((((Equiv.prodComm (Fin 4) ℕ).trans (Nat.divModEquiv 4).symm).summable_iff).1 ?_)
   refine (summable_prod_of_nonneg fun _ ↦ h0 _).2
     ⟨fun i ↦ (hc i).congr fun j ↦ ?_, Summable.of_finite⟩
   simp [Nat.divModEquiv, add_comm, mul_comm]
   ```
4. *Iteration*. Let `v` be an upper function, and suppose `A` avoidable; choose `v` with `v 0 < 1` (`exists_isSupersolution_lt`). For fixed `J`, descending induction (or induction on `N` with `J = j+N`) shows, for `x ∈ closedBall 0 R_{i+4j} \ A`: `1 - v x ≤ ∏_{l=j}^{J-1} (1 - δ_{i+4l})`. For `j = J` the product is `1` and `v ≥ 0`. Step: `R_{i+4(j+1)} = 16 R_{i+4j}` and `one_sub_le_of_annulus` with `m` the product for `j+1`.
   So `1 - v 0 ≤ ∏_{l<J} (1 - δ_{i+4l}) ≤ exp(-∑_{l<J} δ_{i+4l}) → 0` (`Real.one_sub_le_exp_neg`; `not_summable_iff_tendsto_nat_atTop_of_nonneg`). Hence `v 0 ≥ 1`, a contradiction.

## Implementation notes

* The bound in step 1 is a separate public lemma, `half_pow_mul_sum_le_potential_sub`, used also in the proof of Lemma 1 (M06).
* `le_harmonicMeasure_ball` uses `IsSupersolution.le_of_frontier` (M01) for the comparison.
* Step 4 is an induction on the number `N` of factors, for all `j` at the same time.
