# M06 TheoremOne — Lemma 1, Theorem 1, the remarks on p. 228

File `UnavoidableBalls/TheoremOne.lean`. Depends on: M03, M04, M05. `κ = d-2`.

```lean
theorem lemma1 (hd : 3 ≤ d) (h : IsBallConfiguration c r) {ε M : ℝ} (hε : 0 < ε)
    (hsep : ∀ n m, n ≠ m → 2 * ε ≤ dist (c n) (c m)) (hM : ∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ M)
    (m : ℕ) (I : Finset ι) (hI : ∀ n, n ∈ I ↔ ε * 2 ^ m / 2 < ‖c n‖ ∧ ‖c n‖ ≤ ε * 2 ^ m)
    {x : Space d} (hx : ‖x‖ = ε * 2 ^ m / 2) (hxA : ∀ n ∈ I, x ∉ closedBall (c n) (r n)) :
    1 / (2 ^ (d - 1) * (1 + 4 ^ (d + 3) * M / ε ^ d)) * ∑ n ∈ I, (r n / ‖c n‖) ^ (d - 2) ≤
      harmonicMeasure (ball 0 (16 * (ε * 2 ^ m / 2))) (⋃ n ∈ I, closedBall (c n) (r n)) x
```

Let `R = ε2^m/2`, `A = ⋃_{n∈I} closedBall cₙ rₙ` (closed, finite union), `K = 1 + 4^(d+3) M/ε^d`, `S = ∑_{n∈I} (rₙ/‖cₙ‖)^κ`. If `I = ∅`, the left side is `0`. Otherwise `M ≥ 0`, so `K ≥ 1`. Apply `le_harmonicMeasure_ball` with `ρ = r`.
* *Bound of `u` on `frontier A`*. A point `ξ ∈ frontier A` lies on some `closedBall c_{m₀} r_{m₀}`, `m₀ ∈ I`, and is not interior to `A`, so `‖ξ - cₙ‖ ≥ rₙ` for all `n ∈ I`. As `0 ∉ closedBall c_{m₀} r_{m₀}`, `r_{m₀} < ‖c_{m₀}‖ ≤ ε2^m`, so `‖ξ‖ < 2ε2^m` and
  `‖ξ - cₙ‖ < 3ε2^m < 2^(m+2) ε`. For `n ∈ I`, `rₙ^κ ≤ M/‖cₙ‖² ≤ M/R² = 4M/(ε²4^m)=:τ`. `sum_div_norm_sub_pow_le` with `V = ⊤`, `k = d`, `s = ε`, `m+2` in place of `m`:
  `u ξ ≤ 1 + τ 4^d ε^(-κ) ∑_{i<m+2} 4^i`, since `2^(id)/2^(iκ) = 4^i`. `∑_{i<m+2} 4^i ≤ 4^(m+2)/3`, so the bound is `1 + (4/3) 4^2 4^d M/ε^d ≤ 1 + 4^(d+3) M/ε^d = K`.
* *Values*. For `‖x‖ = R` and `n ∈ I`: `‖x - cₙ‖ ≤ R + ‖cₙ‖ ≤ 2‖cₙ‖`, `u x ≥ 2^(-κ) S`. And `14R ≥ 7‖cₙ‖ ≥ 4‖cₙ‖` (as `‖cₙ‖ ≤ 2R`), so `b ≤ 4^(-κ) S ≤ 2^(-(d-1)) S`, as `2κ ≥ d-1` for `d ≥ 3`. `2^(-κ) - 2^(-(d-1)) = 2^(-(d-1))`. So `(u x - b)/K ≥ S/(2^(d-1) K)`.

```lean
theorem theorem1 (hd : 3 ≤ d) (h : IsBallConfiguration c r) (hsep : IsSeparated c)
    (hM : ∃ M, ∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ M) (hav : AvoidableFrom (ballUnion c r) 0) :
    Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)
```

Suppose the series diverges. `ε` from (S), `M` from (1.2); there is an index, so `M ≥ 0`. `A = ballUnion c r` is closed (`IsBallConfiguration.locallyFinite`). For `k ∈ ℕ` let `I k = {n | ε2^k ≤ ‖cₙ‖ < ε2^(k+1)}`, finite by `finite_norm_le`. The indices in no `I k` are those with `‖cₙ‖ < ε`, a finite
set, so `∑_k ∑_{n∈I k} (rₙ/‖cₙ‖)^κ = ∞` (if it converged, then so would the series over `{‖cₙ‖ ≥ ε}`: `summable_sigma_of_nonneg` through `Equiv.sigmaFiberEquiv` for `n ↦ ⌊log₂(‖cₙ‖/ε)⌋₊`, or bound the finite partial sums).
`K_k = K₀` independent of `k`: for `ξ ∈ frontier A`, `‖ξ‖ ≤ 16ε2^k`, `n ∈ I k`: `‖ξ-cₙ‖ ≥ rₙ` and `‖ξ-cₙ‖ ≤ 18ε2^k < 2^(k+5) ε`; `rₙ^κ ≤ M/(ε²4^k)`; as in Lemma 1, `u ξ ≤ 1 + (M/(ε²4^k)) 4^d ε^(-κ) 4^(k+5)/3 ≤ 1 + 4^(d+5) M/ε^d =: K₀`. Now `not_avoidableFrom_of_not_summable` (`lam = ε`, `ρ k = r`).

**General form** (private, for the three theorems): if there are `K₀` and `k₀` with `potential (I k) c r ξ ≤ K₀` for `k ≥ k₀`, `ξ ∈ frontier A`, `‖ξ‖ ≤ 16ε2^k`, and the balls are avoidable, then the series converges. (Use `lam = ε2^(k₀)`; the indices with `‖cₙ‖ < lam` are finitely many.) Prove this first.

```lean
theorem theorem1_hyperplane (hd : 3 ≤ d) (h : IsBallConfiguration c r) (hsep : IsSeparated c)
    (V : AffineSubspace ℝ (Space d)) (hV : Module.finrank ℝ V.direction ≤ d - 1)
    (hcV : ∀ n, c n ∈ V) (hM : ∃ M, ∀ n, r n ^ (d - 2) * ‖c n‖ ≤ M)
    (hav : AvoidableFrom (ballUnion c r) 0) : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)
```

`k = d-1` in `sum_div_norm_sub_pow_le`: `2^(i(d-1))/2^(iκ) = 2^i`, `∑_{i<k+5} 2^i ≤ 2^(k+5)`; `rₙ^κ ≤ M/‖cₙ‖ ≤ M/(ε2^k)`. The product `(M/(ε2^k)) 4^(d-1) ε^(-κ) 2^(k+5)` does not depend on `k`.

```lean
theorem theorem1_codim_two (hd : 3 ≤ d) (h : IsBallConfiguration c r) (hsep : IsSeparated c)
    (V : AffineSubspace ℝ (Space d)) (hV : Module.finrank ℝ V.direction ≤ d - 2)
    (hcV : ∀ n, c n ∈ V) (hM : ∃ M, ∀ n, r n ^ (d - 2) * Real.log ‖c n‖ ≤ M)
    (hav : AvoidableFrom (ballUnion c r) 0) : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)
```

`2^(i(d-2))/2^(iκ) = 1`, the sum is `k+5`. For `ε2^k ≥ max(e, ε^{-2}…)`: we need `log‖cₙ‖ ≥ log(ε2^k) = k log 2 + log ε ≥ (k log 2)/2` for `k ≥ k₀`, `k₀` with `k₀ log 2 ≥ 2|log ε| + 1`. Then `rₙ^κ ≤ 2M'/(k log 2)` with `M' = max(M,0)`, and `(2M'/(k log 2)) 4^(d-2) ε^(-κ) (k+5)` is bounded for `k ≥ max(k₀,1)` (`k+5 ≤ 6k`).

```lean
theorem avoidableFrom_codim_three (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hsep : IsSeparated c) (V : AffineSubspace ℝ (Space d))
    (hV : Module.finrank ℝ V.direction ≤ d - 3) (hcV : ∀ n, c n ∈ V) (hM : ∃ M, ∀ n, r n ≤ M) :
    AvoidableFrom (ballUnion c r) 0
```

By Proposition 1 it is enough that `∑ (rₙ/‖cₙ‖)^κ < ∞`; `rₙ ≤ M` (`M > 0`), so `∑ ‖cₙ‖^(-κ) < ∞` suffices, and the finitely many `n` with `‖cₙ‖ < ε` do not matter (`cₙ ≠ 0`). For a finite set `J` of indices with `‖cₙ‖ ≥ ε`, apply `sum_inv_norm_sub_pow_le` with `x = 0`, `k = d-3`, `s = ε`:
`∑_J ‖cₙ‖^(-κ) ≤ 4^(d-3) ε^(-κ) ∑_i 2^(-i) ≤ 2·4^(d-3) ε^(-κ)`, since `2^(i(d-3))/2^(i(d-2)) = 2^(-i)`. Bounded partial sums: `summable_of_sum_le`. Local finiteness from the separation.

```lean
theorem beads_avoidableFrom_iff {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hdisj : ∀ n m : ℕ, n ≠ m →
      Disjoint (closedBall (EuclideanSpace.single (0 : Fin 3) (n + 2 : ℝ)) (r n))
        (closedBall (EuclideanSpace.single (0 : Fin 3) (m + 2 : ℝ)) (r m)))
    (hM : ∃ M, ∀ n : ℕ, r n ≤ M / Real.log (n + 2)) :
    AvoidableFrom (ballUnion (fun n : ℕ ↦ EuclideanSpace.single (0 : Fin 3) (n + 2 : ℝ)) r) 0 ↔
      Summable fun n : ℕ ↦ r n / (n + 2)
```

`d = 3`, `κ = 1`, `cₙ = (n+2) e₀`, `‖cₙ‖ = n+2`, `|cₙ - cₘ| = |n-m| ≥ 1`: `ε = 1/2`. `V` is the line spanned by `e₀` (`(ℝ ∙ e₀).toAffineSubspace`), of dimension `1 = d-2` (`finrank_span_singleton`). `rₙ log(n+2) ≤ M` (`log(n+2) > 0`). The origin is not in the balls: `rₙ < n+2` for all `n`,
because the balls are disjoint: `rₙ + r_{n+1} ≤ 1` (`disjoint_closedBall_closedBall_iff`), so `rₙ < 1`. (⇒) `theorem1_codim_two`; (⇐) `proposition1` with `IsBallConfiguration.locallyFinite`. `(rₙ/‖cₙ‖)^(3-2) = rₙ/(n+2)`.

## Implementation notes

* The general form is the private theorem `summable_of_shell_bound`. Its hypothesis is a bound `τ j` for `rₙ^(d-2)` on the shell `j` (for `j ≥ k₀`) together with a bound for `τ j` times the geometric sum of `sum_div_norm_sub_pow_le_geom`; the bound of the potentials on the frontier is proved inside,
  once for the three theorems. The shells and the passage from their sums to the series are `shell` and `summable_of_summable_shell` (M03).
* `M` is replaced by `max M 0`, so that an empty family needs no separate treatment.
