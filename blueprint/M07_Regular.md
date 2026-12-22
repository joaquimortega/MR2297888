# M07 Regular — Theorem 2, Lemma 2 and the Remark on p. 231

File `UnavoidableBalls/Regular.lean`. Depends on: M03, M04, M05. `κ = d-2`, `R_k = 2^k`, `ψ_k = ψ(2^k)`, `C ≥ 1` the comparability constant (it can be increased to be `≥ 1`: `ψ y ≤ C ψ x` with positive values gives `C > 0`, and `max C 1` works).

**(ψ0)** For `t ∈ [2^k, 2^(k+1)]`: `ψ_k/C² ≤ ψ t ≤ C² ψ_k`. For `t < 2^(k+1)` one step is enough; for `t = 2^(k+1)` go through `1.5·2^k`.

```lean
theorem IsPsiRegularlyLocated.locallyFinite (h : IsBallConfiguration c r)
    (hreg : IsPsiRegularlyLocated c r φ ψ) :
    LocallyFinite fun n ↦ closedBall (c n) (r n)
```

For every `T ≥ 1`, `{n | ‖cₙ‖ ≤ T}` is finite: for these `n`, `‖cₙ‖ > rₙ = φ(‖cₙ‖) ≥ φ(T) =: t₀ > 0` (`IsBallConfiguration.lt_norm`), so the `‖cₙ‖` lie in the compact interval `[t₀, T]`, where `ψ ≥ q > 0` (for `n ∈ ℕ` and `T/(3/2)^n ≤ t ≤ T`, `ψ t ≥ ψ T/C^n`: induction with `t' = min (3t/2) T`); disjoint open balls of radii `≥ δq` have centres at distance `≥ 2δq`; `card_le_of_separated`.
Moreover `rₙ ≤ φ(1)` if `‖cₙ‖ ≥ 1`. So the balls that meet `closedBall 0 T` have `‖cₙ‖ ≤ max 1 (T + φ 1)`, finitely many.

```lean
theorem integrableOn_iff_summable_dyadic (hψm : Measurable ψ) (hψ : ∀ t, 0 < t → 0 < ψ t)
    (hψC : ∃ C, ∀ y x, 0 < y → y < x → x < 2 * y → ψ y ≤ C * ψ x ∧ ψ x ≤ C * ψ y)
    (hφ : ∀ t, 0 < t → 0 < φ t) (hanti : AntitoneOn φ (Ioi 0)) :
    IntegrableOn (fun t ↦ t * φ t ^ (d - 2) / ψ t ^ d) (Ioi 1) ↔
      Summable fun k : ℕ ↦ φ (2 ^ (k + 1)) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d
```

`g t = t φ(t)^κ/ψ(t)^d ≥ 0` is a.e. strongly measurable on `Ioi 1` (`φ` antitone there: `aemeasurable_restrict_of_antitoneOn`; `ψ` measurable) and bounded on each `(2^k, 2^(k+1)]`. Let `J_k = ∫_{(2^k, 2^(k+1)]} g` and `σ_k = φ(2^(k+1))^κ 4^k/ψ_k^d`.
* `J_k ≥ C^(-2d) σ_k`: on the interval `t ≥ 2^k`, `φ t ≥ φ(2^(k+1))`, `ψ t ≤ C²ψ_k`; the length is `2^k`.
* `J_{k+1} ≤ 2·4^{k+1}·φ(2^(k+1))^κ·C^{2d}/ψ_{k+1}^d ≤ 8 C^{4d} σ_k`, using `ψ_{k+1} ≥ ψ_k/C²`.
`g` is integrable on `Ioi 1 = ⋃_k (2^k, 2^(k+1)]` iff `∑ J_k < ∞` (`integrableOn_iUnion_of_summable_integral_norm` and `HasSum` of integrals over a disjoint union, `hasSum_integral_iUnion`), iff `∑ σ_k < ∞`.

```lean
theorem avoidableFrom_iff_integrableOn_psi (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hreg : IsPsiRegularlyLocated c r φ ψ) :
    AvoidableFrom (ballUnion c r) 0 ↔
      IntegrableOn (fun t ↦ t * φ t ^ (d - 2) / ψ t ^ d) (Ioi 1)
```

By the previous lemma the right side is `∑ σ_k < ∞`. `I k = {n | 2^k ≤ ‖cₙ‖ < 2^(k+1)}` is finite. For `n ≠ m` in `I k`: `|cₙ - cₘ| ≥ δ(ψ‖cₙ‖ + ψ‖cₘ‖) ≥ 2 s_k`, `s_k = δψ_k/C²`.

(⇐) `#I k ≤ (1 + 2^(k+1)/s_k)^d ≤ C₁(1 + (2^k/ψ_k)^d)` (`card_le_of_separated`, `x = 0`, `(a+b)^d ≤ 2^d(a^d+b^d)`). `rₙ ≤ φ(2^k)` for `n ∈ I k`. So `S_k := ∑_{n∈I k} (rₙ/‖cₙ‖)^κ ≤ C₁ φ(2^k)^κ 2^(-kκ) + C₁ φ(2^k)^κ 2^(2k)/ψ_k^d`. The first term is at most
`C₁ φ(1)^κ 2^(-k)` (`κ ≥ 1`), summable; for `k ≥ 1` the second is `≤ 4C^{2d}C₁ σ_{k-1}` (`ψ_k ≥ ψ_{k-1}/C²`). The indices with `‖cₙ‖ < 1` are finitely many. So `∑ₙ (rₙ/‖cₙ‖)^κ < ∞`: Proposition 1.

(⇒) Suppose `∑ σ_k = ∞`; we show that the balls are unavoidable. We may assume `δ ≤ 1` (smaller balls are still disjoint). Let `η = min 1 (1/(8RC²))`, and call `k` *good* if `ψ_k ≤ η2^k`.
* *Bad `k`*: `σ_k ≤ φ(1)^κ 4^k η^(-d) 2^(-kd) = φ(1)^κ η^(-d) 2^(-kκ)`, summable. So `∑_{good} σ_k = ∞`.
* *Good `k`, lower count*: let `|p| = (3/2)2^k`. A point `x ∈ ball p (2^k/8)` has `2^k < ‖x‖ < 2^(k+1)`, so there is a centre with `|x - cₙ| < Rψ(‖x‖) ≤ RC²ψ_k =: t_k ≤ 2^k/8`. Then `cₙ ∈ ball p (2^k/4)`, so `n ∈ I k`. Hence the balls `ball cₙ t_k`, `n ∈ I k`, cover `ball p (2^k/8)` and
  `#I k ≥ (2^k/(8t_k))^d = c₂(2^k/ψ_k)^d` (`le_card_of_cover`).
* Take in `not_avoidableFrom_of_not_summable`: `lam = 1`; `I k` for good `k` and `∅` for bad `k`; `ρ k n = φ(2^(k+1)) =: φ_k ≤ rₙ`. For `ξ ∈ frontier A`, `‖ξ‖ ≤ 16·2^k`: `‖ξ-cₙ‖ ≥ rₙ ≥ φ_k`, and `sum_div_norm_sub_pow_le` with `τ = φ_k^κ`, `s = s_k`, `V = ⊤`, and `m` the least natural number with `18·2^k < 2^m s_k` (so
  `2^m s_k ≤ 36·2^k`; `m ≥ 1` as `s_k ≤ 2^k` for good `k`) gives `u ξ ≤ 1 + φ_k^κ 4^d s_k^(-κ) 4^m ≤ 1 + φ_k^κ 4^d s_k^(-d) (36·2^k)² = 1 + C₃σ_k =: K_k`.
* `S_k = ∑_{n∈I k} (φ_k/‖cₙ‖)^κ ≥ #I k · φ_k^κ 2^(-(k+1)κ) ≥ c₄ σ_k` for good `k`. So `S_k/K_k ≥ c₄σ_k/(1+C₃σ_k)`. If `∑ S_k/K_k < ∞`, then `σ_k/(1+C₃σ_k) → 0` along the good `k`, so `σ_k ≤ 1/C₃` for all but finitely many of them, there `σ_k ≤ 2·σ_k/(1+C₃σ_k)`, and `∑_{good} σ_k < ∞`, a contradiction.

```lean
theorem theorem2 (hd : 3 ≤ d) (h : IsBallConfiguration c r) (hreg : IsRegularlyLocated c r φ) :
    AvoidableFrom (ballUnion c r) 0 ↔ IntegrableOn (fun t ↦ t * φ t ^ (d - 2)) (Ioi 1)
```

The case `ψ = 1`: `ball cₙ δ` and `ball cₘ δ` are disjoint if `|cₙ - cₘ| ≥ 2δ`; `C = 1`; `R` the density constant; `φ` positive and nonincreasing on `(0,∞)`. `t φ^κ/1^d = t φ^κ`.

```lean
theorem lemma2 (hd : 3 ≤ d) (h : IsBallConfiguration c r) (hreg : IsRegularlyLocated c r φ)
    (hunb : ¬ BddAbove ((fun t ↦ t ^ 2 * φ t ^ (d - 2)) '' Ici 0)) :
    ¬ AvoidableFrom (ballUnion c r) 0
```

By Theorem 2 it is enough that `∫^∞ tφ^κ = ∞`. If the integral `Q` were finite: for `t ≥ 2`, `φ ≥ φ(t)` on `(t/2, t)`, so `Q ≥ ∫_{t/2}^t sφ(s)^κ ds ≥ φ(t)^κ (3/8)t²`; and `t²φ(t)^κ ≤ 4φ(0)^κ` for `t ≤ 2`. So `t²φ^κ` would be bounded.

```lean
theorem summable_iff_integrableOn (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hreg : IsRegularlyLocated c r φ) :
    (Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)) ↔
      IntegrableOn (fun t ↦ t * φ t ^ (d - 2)) (Ioi 1)
```

(⇒) If the sum converges, the balls are avoidable by Proposition 1 (local finiteness from the separation) and the integral converges by Theorem 2. (⇐) The proof of (⇐) above shows directly that the integral bounds the sum: extract it as a private lemma.

## Implementation notes

* (ψ0) is the private lemma `exists_psi_le_mul`: one constant `C ≥ 1` with `ψ x ≤ C ψ t` and `ψ t ≤ C ψ x` for `x ≤ t ≤ 2x`. It is the square of the constant of this document, so the factors `C²` above are `C` in the code.
* `integrableOn_iff_summable_dyadic` compares lower integrals (values in `[0, ∞]`) over the dyadic intervals, instead of using `integrableOn_iUnion_of_summable_integral_norm`: private lemmas `integrableOn_Ioi_one_iff`, `lintegral_dyadic_bounds`. The passage between `φ(2ᵏ)` and `φ(2^(k+1))` is `summable_dyadic_of_succ`, used also in (⇐).
* (⇐) is `sum_shell_le` for one shell and `summable_of_summable_dyadic` for the series. (⇒) is split into `potential_shell_le`, `le_card_shell`, `le_sum_shell` and `dyadic_term_le`; `δ` is replaced by `min δ 1` and `η = min 1 (1/(8RC))`.
* The last step of (⇒) is the general lemma `summable_of_summable_div_one_add_mul`: if `∑ tₖ/(1 + C tₖ)` converges, so does `∑ tₖ`.
