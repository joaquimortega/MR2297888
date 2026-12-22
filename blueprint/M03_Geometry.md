# M03 Geometry — separated points and disjoint balls

File `UnavoidableBalls/Geometry.lean`. Depends on: `Defs` only.

## 1. Counting
```lean
theorem card_le_of_separated (I : Finset ι) (V : AffineSubspace ℝ (Space d)) {k : ℕ}
    (hk : Module.finrank ℝ V.direction ≤ k) (hV : ∀ n ∈ I, c n ∈ V) {s T : ℝ} (hs : 0 < s)
    (hT : 0 ≤ T) (hsep : ∀ n ∈ I, ∀ m ∈ I, n ≠ m → 2 * s ≤ dist (c n) (c m))
    (hI : ∀ n ∈ I, dist x (c n) ≤ T) : (I.card : ℝ) ≤ (1 + T / s) ^ k
```

If `I = ∅`, the right side is `≥ 0`. Otherwise `V` is nonempty. Let `p` be the orthogonal projection of `x` on `V` (`EuclideanGeometry.orthogonalProjection V x`); `dist p q ≤ dist x q` for `q ∈ V`. The vectors
`wₙ = cₙ - p ∈ V.direction` satisfy `‖wₙ‖ ≤ T` and `‖wₙ - wₘ‖ ≥ 2s`. In `W = V.direction`, a finite-dimensional inner product space of dimension `k' ≤ k` with its volume `μ`, the balls `ball wₙ s`
are disjoint and contained in `ball 0 (T+s)`. So `#I · s^k' μ(B) ≤ (T+s)^k' μ(B)`, `B` the unit ball (`Measure.addHaar_ball_of_pos`, which holds also for `k' = 0`), and `0 < μ(B) < ∞`. Hence `#I ≤ (1+T/s)^k' ≤ (1+T/s)^k`.
(The map `n ↦ cₙ` is injective on `I`, because `2s > 0`.)

```lean
theorem le_card_of_cover (I : Finset ι) {s T : ℝ} (hs : 0 < s) (hT : 0 < T)
    (hI : ball x T ⊆ ⋃ n ∈ I, ball (c n) s) : (T / s) ^ d ≤ I.card
```

Volumes: `T^d μ(B) = μ(ball x T) ≤ ∑_{n∈I} μ(ball cₙ s) = #I s^d μ(B)`. For `d = 0` the ball `ball x T` is nonempty since `T > 0`; `Measure.addHaar_ball_of_pos` covers all `d`.

```lean
theorem sum_inv_norm_sub_pow_le (I : Finset ι) (V : AffineSubspace ℝ (Space d)) {k m : ℕ}
    (hk : Module.finrank ℝ V.direction ≤ k) (hV : ∀ n ∈ I, c n ∈ V) {s : ℝ} (hs : 0 < s)
    (hsep : ∀ n ∈ I, ∀ m ∈ I, n ≠ m → 2 * s ≤ dist (c n) (c m))
    (hlo : ∀ n ∈ I, s ≤ ‖x - c n‖) (hhi : ∀ n ∈ I, ‖x - c n‖ < 2 ^ m * s) :
    ∑ n ∈ I, 1 / ‖x - c n‖ ^ (d - 2) ≤ 4 ^ k / s ^ (d - 2) *
      ∑ i ∈ Finset.range m, (2 : ℝ) ^ (i * k) / 2 ^ (i * (d - 2))
```

For `i < m` let `I_i = {n ∈ I | 2^i s ≤ ‖x - cₙ‖ < 2^(i+1) s}`; by `hlo`, `hhi` every `n ∈ I` is in some `I_i`: `i = Nat.log 2 ⌊‖x-cₙ‖/s⌋₊`, or induction on `m`:
split off the points with `‖x-cₙ‖ < 2^m s`. By `card_le_of_separated` with `T = 2^(i+1) s`, `#I_i ≤ (1 + 2^(i+1))^k ≤ (2^(i+2))^k = 4^k 2^(ik)`, and each term is at most `1/(2^i s)^(d-2)`.
Sum over `i`.

```lean
theorem sum_div_norm_sub_pow_le (I : Finset ι) (V : AffineSubspace ℝ (Space d)) {k m : ℕ}
    (hk : Module.finrank ℝ V.direction ≤ k) (hV : ∀ n ∈ I, c n ∈ V) {s τ : ℝ} (hs : 0 < s)
    (hsep : ∀ n ∈ I, ∀ m ∈ I, n ≠ m → 2 * s ≤ dist (c n) (c m))
    (hr : ∀ n ∈ I, 0 ≤ r n) (hx : ∀ n ∈ I, r n ≤ ‖x - c n‖) (hτ0 : 0 ≤ τ)
    (hτ : ∀ n ∈ I, r n ^ (d - 2) ≤ τ)
    (hhi : ∀ n ∈ I, ‖x - c n‖ < 2 ^ m * s) :
    ∑ n ∈ I, (r n / ‖x - c n‖) ^ (d - 2) ≤
      1 + τ * (4 ^ k / s ^ (d - 2) *
        ∑ i ∈ Finset.range m, (2 : ℝ) ^ (i * k) / 2 ^ (i * (d - 2)))
```

If `I = ∅` the left side is `0` and the right side is `≥ 1`. Otherwise let `n₀ ∈ I` minimise `‖x - cₙ‖`. Its term is at most `1` by `hx` (if `‖x - c_{n₀}‖ = 0`, then `r_{n₀} = 0`, and `(0/0)^(d-2) ≤ 1`). For `n ≠ n₀`:
`2s ≤ |cₙ - c_{n₀}| ≤ ‖x-cₙ‖ + ‖x-c_{n₀}‖ ≤ 2‖x-cₙ‖`, so `‖x-cₙ‖ ≥ s`, and `(rₙ/‖x-cₙ‖)^κ ≤ τ/‖x-cₙ‖^κ`. Apply the previous lemma to `I.erase n₀`.

## 2. Local finiteness
```lean
theorem IsSeparated.finite_norm_le (hc : IsSeparated c) (T : ℝ) : {n | ‖c n‖ ≤ T}.Finite
```

With `ε` from the hypothesis, every finite subset of the set has at most `(1+T/ε)^d` elements (`card_le_of_separated`, `V = ⊤`, `x = 0`; if `T < 0` the set is empty). `Set.not_infinite.1` with
`Set.Infinite.exists_subset_card_eq`.

```lean
theorem IsBallConfiguration.locallyFinite (h : IsBallConfiguration c r)
    (hc : IsSeparated c) : LocallyFinite fun n ↦ closedBall (c n) (r n)
```

It is enough that for every `T > 0` only finitely many balls meet `closedBall 0 T`. Those with `‖cₙ‖ ≤ T+1` are finitely many. Suppose `‖cₙ‖ > T+1` and the ball meets `closedBall 0 T`; then `rₙ ≥ ‖cₙ‖ - T > 1`. Put
`qₙ = t cₙ` with `t = (T+1)/‖cₙ‖ < 1`; `‖qₙ‖ = T+1` and `‖cₙ - qₙ‖ = ‖cₙ‖ - T - 1 ≤ rₙ - 1`, so `closedBall qₙ 1 ⊆ closedBall cₙ rₙ`. These unit balls are disjoint, so `|qₙ - qₘ| ≥ 2`
(the midpoint would be in both), and `IsSeparated.finite_norm_le` for the family of the `qₙ` (indexed by a subtype) gives finiteness.

```lean
theorem isClosed_ballUnion (h : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    IsClosed (ballUnion c r)

theorem IsBallConfiguration.zero_notMem_ballUnion (h : IsBallConfiguration c r) :
    (0 : Space d) ∉ ballUnion c r

theorem IsBallConfiguration.lt_norm (h : IsBallConfiguration c r) (n : ι) : r n < ‖c n‖
```

`LocallyFinite.isClosed_iUnion`; the definitions.

## 3. The complement is connected
```lean
theorem isPreconnected_compl_ballUnion (hd : 2 ≤ d) (hr : ∀ n, 0 < r n)
    (hdisj : ∀ n m, n ≠ m → Disjoint (closedBall (c n) (r n)) (closedBall (c m) (r m)))
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    IsPreconnected (ballUnion c r)ᶜ
```

Let `Ω` be the complement. It is enough that any `x, y ∈ Ω` lie in a preconnected subset of `Ω` (`isPreconnected_of_forall_pair`). Fix `x, y`.
1. *Larger balls*. `Cₙ = ⋃_{m ≠ n} closedBall cₘ rₘ ∪ {x, y}` is closed (local finiteness) and disjoint from the compact ball `Bₙ = closedBall cₙ rₙ`. So there is `eₙ ∈ (0, 1]` with
   `dist b q ≥ 3 eₙ` for `b ∈ Bₙ`, `q ∈ Cₙ` (`Disjoint.exists_cthickenings` gives `δ`; take `eₙ = min 1 (δ/3)`). Let `r'ₙ = rₙ + eₙ`. The closed balls `B'ₙ = closedBall cₙ r'ₙ` do not contain `x, y`, and they are pairwise disjoint:
   a common point of `B'ₙ`, `B'ₘ` is within `eₙ` of a point of `Bₙ` and within `eₘ` of a point of `Bₘ`, so `3 max(eₙ,eₘ) ≤ eₙ + eₘ`, impossible. They are a locally finite family, since `eₙ ≤ 1`: if `B'ₙ` meets `ball z 1`, then
   `Bₙ` meets `ball z 2`, and by compactness of `closedBall z 2` only finitely many `Bₙ` meet it.
2. *Radial push*. Let `N = {cₙ : n}`, a countable set (a locally finite family of nonempty sets in a σ-compact space has a countable index set, `LocallyFinite.countable_univ`). `Nᶜ` is preconnected:
   `Set.Countable.isPathConnected_compl_of_one_lt_rank`, `d ≥ 2`. Define `Φ : Nᶜ → ℝᵈ` by
   `Φ z = z + ∑ᶠ n, (max (r'ₙ/‖z-cₙ‖) 1 - 1) • (z - cₙ)`. Each term is continuous on `Nᶜ` and its support is contained in `B'ₙ`, a locally finite family, so `Φ` is continuous (`continuous_finsum`). As the `B'ₙ` are disjoint, at most one term is not zero (`finsum_eq_single`):
   `Φ z = cₙ + (r'ₙ/‖z-cₙ‖)(z - cₙ)` if `z ∈ B'ₙ`, and `Φ z = z` if `z` is in no `B'ₙ`.
3. The image `Φ(Nᶜ)` is preconnected, it contains `x = Φ x` and `y = Φ y`, and it is contained in `Ω`: if `z ∈ B'ₙ`, then `‖Φ z - cₙ‖ = r'ₙ`, so `Φ z ∈ B'ₙ \ Bₙ`, and it is in no `Bₘ`, `m ≠ n`, by disjointness;
   if `z` is in no `B'ₙ`, clear.

## Implementation notes

* `card_le_of_separated`: the vectors `cₙ - x` are projected orthogonally on the direction of `V`, so that neither a base point of `V` nor the case `I = ∅` is needed. The volume of a ball is Tau Ceti's `Measure.addHaar_real_ball_of_pos`.
* Section 3 is split into two private lemmas: `exists_larger_radii` (step 1, for a finite set of points instead of `{x, y}`) and `exists_radial_push` (step 2). The connectedness of the complement of the centres is `Set.Countable.isConnected_compl_of_one_lt_rank`.
* Added in the quality pass, because M06 and M07 had their own versions: the dyadic shells `shell` with `mem_shell` and `summable_of_summable_shell`, `sum_div_norm_sub_pow_le_geom` (the bound with a geometric progression of ratio `q = 2ᵏ/2^(d-2)`), `le_norm_sub_of_mem_frontier`,
  `closedBall_subset_ballUnion`, `center_mem_interior_ballUnion` and `finrank_direction_top_le`.
