# M08 Examples — Akeroyd's question, Proposition 2, Theorem 3

Files `UnavoidableBalls/ExamplesLattice.lean`, `Examples.lean`. Depends on: M02, M03, M04, M06 (`theorem1`). `κ = d-2`.

```lean
theorem exists_unavoidable_small_solid_angle (hd : 3 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ (c : ℕ → Space d) (r : ℕ → ℝ), IsBallConfiguration c r ∧ IsSeparated c ∧
      (∃ M, ∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ M) ∧ ¬ AvoidableFrom (ballUnion c r) 0 ∧
      (Summable fun n ↦ (r n / ‖c n‖) ^ (d - 1)) ∧ ∑' n, (r n / ‖c n‖) ^ (d - 1) < η
```

The paper puts `~m^(d-1)` balls of radius `ρ_m = m^(-2/κ)` on each sphere `S(0,m)`, `m ≥ m₀`. We use the points of the lattice `ℤᵈ` with `|c| ≥ m₀`, which has the same number of points at distance about `m` and avoids the construction of evenly distributed points on spheres. Index set `{z : Fin d → ℤ | ‖z‖ ≥ m₀}` (Euclidean norm; infinite countable, so `≃ ℕ`), radii
`r_z = (1/4)‖z‖^(-2/κ)` (real power). Then `r_z^κ ‖z‖² = 4^(-κ)` (1.2); `|z - z'| ≥ 1` and `r_z ≤ 1/4`: disjoint, separated with `ε = 1/2`; `0` is in no ball for `m₀ ≥ 1`.
*Divergence*: `(r_z/‖z‖)^κ = 4^(-κ)‖z‖^(-d)`. In the dyadic shell `2^k ≤ ‖z‖ < 2^(k+1)` there are at least `c2^(kd)` lattice points (`le_card_of_cover`: balls of radius `√d` around them cover `ball p (2^k/8)`, `|p| = 1.5·2^k`, for large `k`; or: the `z` with `2^k ≤ z₀ < 2^k + ⌊2^k/√d…⌋`, `0 ≤ z_i < …`, counted directly). So each large shell contributes at least a positive constant.
By Theorem 1 the balls are unavoidable. *Convergence*: `(r_z/‖z‖)^(d-1) ≤ ‖z‖^(-(d-1)(1+2/κ)) = ‖z‖^(-d-e)`, `e = (d-1)d/(d-2) - d = d/(d-2) > 0`. The shell `k` has at most `(1+4·2^k)^d` points (`card_le_of_separated`), so contributes `≤ 5^d2^(-ke)`. Hence the series converges, and its tail `{‖z‖ ≥ m₀}` tends to `0`: choose `m₀`.
(Mathlib may have summability of `‖z‖^(-s)`, `s > d`, over a lattice: `ZLattice.summable_norm_rpow`, exponent `< -finrank`.) The tail is an infinite subset, reindex by `ℕ` (`nonempty_equiv_of_countable`), `Equiv.tsum_eq`, `Equiv.summable_iff`.

```lean
theorem harmonicMeasure_clusters_le (hd : 3 ≤ d) {κ : ℕ → Type*} [∀ j, Fintype (κ j)]
    {c : (Σ j, κ j) → Space d} {r : (Σ j, κ j) → ℝ} (hr : ∀ n, 0 < r n)
    (hcl : IsClosed (ballUnion c r)) (h0 : (0 : Space d) ∉ ballUnion c r) {a L : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (hac : ∀ j i, a j ≤ ‖c ⟨j, i⟩‖) (hL : ∀ j, 0 < L j)
    (hcL : ∀ j i, ∀ x ∈ closedBall (c ⟨j, i⟩) (r ⟨j, i⟩), (∀ i', x ≠ c ⟨j, i'⟩) →
      L j ≤ ∑ i', 1 / ‖x - c ⟨j, i'⟩‖ ^ (d - 2))
    (hs : Summable fun j ↦ Fintype.card (κ j) / (a j ^ (d - 2) * L j)) :
    harmonicMeasure univ (ballUnion c r) 0 ≤
      ∑' j, Fintype.card (κ j) / (a j ^ (d - 2) * L j)
```

`v x = ∑'_{(j,i)} L_j⁻¹ ‖x - c_{ji}‖^(-κ)`. With `b_{(j,i)} = 1/L_j`, `p = 0`: `∑_{(j,i)} b/‖c_{ji}‖^κ ≤ ∑_j #κ_j/(L_j a_j^κ) < ∞` (`summable_sigma_of_nonneg`). So `v` is harmonic off `A` (`harmonicOnNhd_tsum_div_norm_sub_pow`), nonnegative. Boundary: `ξ ∈ closedBall c_{ji} r_{ji}`. If `ξ` is a centre, it is interior to `A` and the filter is `⊥`. Otherwise
the finite partial sum over the cluster `j`, `v_j x = L_j⁻¹ ∑_{i'} ‖x - c_{ji'}‖^(-κ)`, is continuous at `ξ` and `v_j ξ ≥ 1` by `hcL`; and `v ≥ v_j` off `A`. So `v` is an upper function and `harmonicMeasure ≤ v 0 ≤ ∑_j #κ_j/(a_j^κ L_j)`.

```lean
theorem theorem3 (hd : 3 ≤ d) {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0))
    (hunb : ¬ BddAbove (f '' Ici 0)) :
    ∃ (c : ℕ → Space d) (r : ℕ → ℝ), IsBallConfiguration c r ∧ IsSeparated c ∧
      AvoidableFrom (ballUnion c r) 0 ∧ (∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ f ‖c n‖) ∧
      ¬ Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)
```

The paper takes clusters of `k_n^d` balls "evenly distributed in a ball"; we take cubes in the lattice, and use only that all distances in the cluster are at most the diameter (NOTEBOOK N-08, N-09).
*Parameters*. `q_j = q 2^j` with an integer `q` to be chosen. Choose natural numbers `N_j ≥ 1`, nondecreasing in `j`, with `N_j² ≥ 8^κ q_j^κ` and `f(q_jN_j) ≥ 4·2^κ q_j^d` (possible: `f` is increasing and unbounded; choose `N_j` recursively as a maximum). Put `m_j = q_jN_j`. Cluster `j`: `κ_j = Fin d → Fin N_j`, centres `c_{jz} = m_j e₀ + z ∈ ℤᵈ`. Radii:
`r_j = min(1/4, (f(m_j)/(4m_j²))^(1/κ))`.
*Geometry*. First coordinates of the cluster `j` are in `[m_j, m_j + N_j)`, and `m_{j+1} = q_{j+1}N_{j+1} ≥ (q_j+1)N_j`: clusters are disjoint sets of lattice points. So all centres are distinct points of `ℤᵈ`: separated by `1`, radii `≤ 1/4`: configuration, `ε = 1/2`; `0`: `‖c‖ ≥ m_j ≥ 1`. `m_j ≤ ‖c_{jz}‖ ≤ m_j + √d N_j ≤ 2m_j` if `q ≥ √d` (take `q ≥ d`).
*Growth*. `r_j^κ‖c‖² ≤ (f(m_j)/(4m_j²))·4m_j² = f(m_j) ≤ f(‖c‖)`.
*Lower bound*. For `x` in a ball of the cluster `j`: `‖x - c_{jz'}‖ ≤ dN_j + 1/4 ≤ 2dN_j`, so `∑_{z'} ‖x-c_{jz'}‖^(-κ) ≥ N_j^d (2dN_j)^(-κ) = (2d)^(-κ)N_j² =: L_j`.
*Avoidable*. `∑_j N_j^d/(m_j^κ L_j) = (2d)^κ ∑_j (N_j/m_j)^κ = (2d)^κ ∑_j q_j^(-κ) ≤ (2d)^κ·2/q < 1` for `q > 2(2d)^κ` (`q_j^κ ≥ q_j`). So `harmonicMeasure … 0 < 1`.
*Divergence*. The cluster `j` contributes at least `N_j^d r_j^κ/(2m_j)^κ`. If `r_j^κ = f(m_j)/(4m_j²)`: `= (N_j/m_j)^d f(m_j)/(4·2^κ) ≥ 1`. If `r_j = 1/4`: `N_j^d(8m_j)^(-κ) = N_j² 8^(-κ) q_j^(-κ) ≥ 1`. Infinitely many disjoint finite sums `≥ 1`: divergent.
The index type `Σ j, κ_j` is countable and infinite: reindex by `ℕ`; `AvoidableFrom` depends only on the set `ballUnion c r`, which does not change (`Function.Surjective.iUnion_comp`).

```lean
theorem proposition2 :
    ∃ (c : ℕ → Space 3) (r : ℕ → ℝ), IsBallConfiguration c r ∧ IsSeparated c ∧
      (∀ n, r n = 1 / 4) ∧ (∀ n, ∃ t : ℝ, c n = EuclideanSpace.single 0 t) ∧
      AvoidableFrom (ballUnion c r) 0 ∧ ¬ Summable fun n ↦ r n / ‖c n‖
```

`d = 3`, `κ = 1`. String `j ≥ 0`, with `n = j + n₀`: `κ_j = Fin (2k_n)`, `k_n = 2^(n²)`, `m_n = n k_n`, centres `(m_n + i + 1)e₀`, `0 ≤ i < 2k_n`, radii `1/4`. (The paper takes `m = n²`, `k = ⌊n/log n⌋`; powers of `2` avoid the integer parts.)
*Disjoint strings*: `m_{n+1} = (n+1)2^((n+1)²) ≥ (n+2)2^(n²) = m_n + 2k_n`. So all centres are different positive integers on the axis; separated with `ε = 1/2`.
*Lower bound*. `x` in the ball `i`: for `i' ≠ i`, `‖x - c_{i'}‖ ≤ |i-i'| + 1/4 ≤ 2|i-i'|`. On one side of `i` there are at least `k_n` balls (`2k_n - 1` others), so the sum is `≥ ½∑_{l=1}^{k_n} 1/l ≥ ½ log k_n = ½ n² log 2 =: L_j` (`log_add_one_le_harmonic`), positive for `n ≥ 1`.
*Avoidable*. `∑ 2k_n/(m_nL_j) = ∑_{n≥n₀} 4/(n³ log 2) < 1` for `n₀ = 5`: `1/n³ ≤ (1/n₀)(1/(n-1) - 1/n)` for `n ≥ n₀`, so the sum is at most `4/(log 2 · n₀(n₀-1)) = 1/(5 log 2) < 0.29`.
*Divergence*. The string `n` contributes `≥ 2k_n (1/4)/(m_n + 2k_n) = 1/(2(n+2))`, not summable.

## Implementation notes

All four statements are proved. No statement problem found; every hypothesis is used.

* Files: the auxiliary results on lattice points, sigma-type clusters and cubes are in `UnavoidableBalls/ExamplesLattice.lean` (public, since they are used from
  `Examples.lean`): `latticePoint`, `isBallConfiguration_latticePoint`, `isSeparated_latticePoint`, `summable_norm_latticePoint_rpow`, `not_summable_sigma`, `exists_cluster_sizes`, `cubePoint`, `le_sum_one_div_norm_sub_cubePoint`,
  `not_summable_one_div_norm_farLattice_pow`, `infinite_farLattice`. That the clusters are disjoint is `eq_of_add_eq_add_of_lt`, for Proposition 2 and Theorem 3.
* `harmonicMeasure_clusters_le` is a case of `isSupersolution_tsum_div_norm_sub_pow` (M02), with one cluster as the finite partial sum.
* Akeroyd: convergence comes from `ZLattice.summable_norm_rpow` on the span of the standard basis, and the small tail from `tendsto_tsum_compl_atTop_zero`; no dyadic shells.
  Divergence uses, instead of shells, the disjoint cubes `2^(k+K) ≤ z_i < 2^(k+K) + 2^k`, `K = ⌈m₀⌉`: each contributes at least `(d 2^(K+1))^(-d)` to `∑ ‖z‖^(-d)`.
  So `le_card_of_cover` and `card_le_of_separated` are not needed.
* Theorem 3: `N_j = ∑_{i ≤ j} (M_i + 1)` where `M_i` is a threshold beyond which both conditions on `N_i` hold (no recursive maximum); `q = 2(2d)^κ + d + 1`.
* Proposition 2: the strings are indexed by `j = n - 5 ≥ 0`; the balls used for the lower bound are those at distance `1, …, k` on one side of the given ball.
