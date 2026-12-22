/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Defs
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Separated points and disjoint balls

Packing estimates for separated points in a ball, and the sum of `|x - cₙ|^(2-d)` over separated
points of an affine subspace of dimension `k`; local finiteness of separated balls; the dyadic
shells `ε 2ᵏ ≤ |cₙ| < ε 2^(k+1)` of centres (`UB.shell`); the complement of a locally finite family
of disjoint closed balls is connected.

## Implementation notes

`card_le_of_separated` projects the vectors `cₙ - x` orthogonally on the direction of the subspace,
so no base point of the subspace is chosen. `isPreconnected_compl_ballUnion` has two steps: the
balls are enlarged a little (`exists_larger_radii`), and the space without the centres is pushed
radially out of the larger balls (`exists_radial_push`), by the finitary sum
`z + ∑ᶠ n, (max (ρₙ / |z - cₙ|) 1 - 1) • (z - cₙ)`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r : ι → ℝ} {x : Space d}

/-! ### Balls and their union -/

/-- Each ball lies in the union of the balls. -/
theorem closedBall_subset_ballUnion (c : ι → Space d) (r : ι → ℝ) (n : ι) :
    closedBall (c n) (r n) ⊆ ballUnion c r :=
  subset_iUnion (fun n ↦ closedBall (c n) (r n)) n

/-- The centres of the balls are interior points of the union of the balls. -/
theorem center_mem_interior_ballUnion (hr : ∀ n, 0 < r n) (n : ι) :
    c n ∈ interior (ballUnion c r) :=
  interior_mono (closedBall_subset_ballUnion c r n)
    (ball_subset_interior_closedBall (mem_ball_self (hr n)))

/-- A point of the boundary of `A` lies in no open ball contained in `A`. -/
theorem le_norm_sub_of_mem_frontier {A : Set (Space d)} {a ξ : Space d} {s : ℝ}
    (hA : closedBall a s ⊆ A) (hξ : ξ ∈ frontier A) : s ≤ ‖ξ - a‖ :=
  not_lt.1 fun hlt ↦ hξ.2 (interior_mono hA (ball_subset_interior_closedBall
    (mem_ball_iff_norm.2 hlt)))

/-! ### Counting -/

/-- The dimension of the whole space, as an affine subspace. -/
theorem finrank_direction_top_le :
    Module.finrank ℝ (⊤ : AffineSubspace ℝ (Space d)).direction ≤ d := by
  rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]

/-- At most `(1 + T / s)ᵏ` points of an affine subspace of dimension `k`, with mutual distances at
least `2s`, lie at distance at most `T` from a given point `x` of the space. -/
theorem card_le_of_separated (I : Finset ι) (V : AffineSubspace ℝ (Space d)) {k : ℕ}
    (hk : Module.finrank ℝ V.direction ≤ k) (hV : ∀ n ∈ I, c n ∈ V) {s T : ℝ} (hs : 0 < s)
    (hT : 0 ≤ T) (hsep : ∀ n ∈ I, ∀ m ∈ I, n ≠ m → 2 * s ≤ dist (c n) (c m))
    (hI : ∀ n ∈ I, dist x (c n) ≤ T) : (I.card : ℝ) ≤ (1 + T / s) ^ k := by
  set W := V.direction
  have hmem : ∀ n ∈ I, ∀ m ∈ I, c n - c m ∈ W := fun n hn m hm ↦
    V.vsub_mem_direction (hV n hn) (hV m hm)
  set w : ι → W := fun n ↦ W.orthogonalProjectionOnto (c n - x) with hw
  have hdist : ∀ n ∈ I, ∀ m ∈ I, dist (w n) (w m) = dist (c n) (c m) := by
    intro n hn m hm
    have h1 : w n - w m = ⟨c n - c m, hmem n hn m hm⟩ := by
      simp only [hw]
      rw [← map_sub, sub_sub_sub_cancel_right]
      exact W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨c n - c m, hmem n hn m hm⟩
    rw [dist_eq_norm, dist_eq_norm, h1]
    rfl
  have hnorm : ∀ n ∈ I, ‖w n‖ ≤ T := by
    intro n hn
    refine (W.norm_orthogonalProjectionOnto_apply_le _).trans ?_
    rw [← dist_eq_norm, dist_comm]
    exact hI n hn
  have hdisj : (I : Set ι).PairwiseDisjoint fun n ↦ ball (w n) s := by
    intro n hn m hm hnm
    refine ball_disjoint_ball ?_
    rw [hdist n hn m hm, ← two_mul]
    exact hsep n hn m hm hnm
  have hsub : (⋃ n ∈ I, ball (w n) s) ⊆ ball 0 (T + s) := by
    refine iUnion₂_subset fun n hn ↦ ball_subset_ball' ?_
    rw [dist_zero_right, add_comm]
    exact add_le_add_left (hnorm n hn) s
  set k' := Module.finrank ℝ W
  have hB : 0 < volume.real (ball (0 : W) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hle : volume.real (⋃ n ∈ I, ball (w n) s) ≤ volume.real (ball (0 : W) (T + s)) :=
    measureReal_mono hsub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)
      (fun _ _ ↦ measure_ball_lt_top.ne),
    Finset.sum_congr rfl (fun n _ ↦ Measure.addHaar_real_ball_of_pos _ (w n) hs),
    Finset.sum_const, nsmul_eq_mul,
    Measure.addHaar_real_ball_of_pos _ 0 (show 0 < T + s by positivity), ← mul_assoc] at hle
  have h2 := le_of_mul_le_mul_right hle hB
  have h3 : (I.card : ℝ) ≤ (1 + T / s) ^ k' := by
    have : (1 + T / s) ^ k' = (T + s) ^ k' / s ^ k' := by
      rw [← div_pow]; congr 1; field_simp; ring
    rw [this, le_div_iff₀ (by positivity)]
    exact h2
  refine h3.trans (pow_le_pow_right₀ ?_ hk)
  have : 0 ≤ T / s := by positivity
  linarith

/-- If balls of radius `s` around the `cₙ`, `n ∈ I`, cover a ball of radius `T`, there are at least
`(T / s)ᵈ` of them. -/
theorem le_card_of_cover (I : Finset ι) {s T : ℝ} (hs : 0 < s) (hT : 0 < T)
    (hI : ball x T ⊆ ⋃ n ∈ I, ball (c n) s) : (T / s) ^ d ≤ I.card := by
  have hB : 0 < volume.real (ball (0 : Space d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hle : volume.real (ball x T) ≤ ∑ n ∈ I, volume.real (ball (c n) s) :=
    (measureReal_mono hI ((measure_biUnion_lt_top I.finite_toSet
      fun _ _ ↦ measure_ball_lt_top).ne)).trans (measureReal_biUnion_finset_le _ _)
  rw [Finset.sum_congr rfl (fun n _ ↦ Measure.addHaar_real_ball_of_pos _ (c n) hs),
    Finset.sum_const, nsmul_eq_mul, Measure.addHaar_real_ball_of_pos _ x hT, ← mul_assoc,
    finrank_euclideanSpace_fin] at hle
  have h2 := le_of_mul_le_mul_right hle hB
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact h2

/-- Dyadic summation: if the points `cₙ`, `n ∈ I`, lie in an affine subspace of dimension `k`, have
mutual distances at least `2s` and `s ≤ |x - cₙ| < 2ᵐ s`, then
`∑ |x - cₙ|^(2-d) ≤ 4ᵏ s^(2-d) ∑_{i < m} 2^(ik) / 2^(i(d-2))`. -/
theorem sum_inv_norm_sub_pow_le (I : Finset ι) (V : AffineSubspace ℝ (Space d)) {k m : ℕ}
    (hk : Module.finrank ℝ V.direction ≤ k) (hV : ∀ n ∈ I, c n ∈ V) {s : ℝ} (hs : 0 < s)
    (hsep : ∀ n ∈ I, ∀ m ∈ I, n ≠ m → 2 * s ≤ dist (c n) (c m))
    (hlo : ∀ n ∈ I, s ≤ ‖x - c n‖) (hhi : ∀ n ∈ I, ‖x - c n‖ < 2 ^ m * s) :
    ∑ n ∈ I, 1 / ‖x - c n‖ ^ (d - 2) ≤ 4 ^ k / s ^ (d - 2) *
      ∑ i ∈ Finset.range m, (2 : ℝ) ^ (i * k) / 2 ^ (i * (d - 2)) := by
  induction m generalizing I with
  | zero =>
    have : I = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun n hn ↦ ?_
      have h1 := hlo n hn
      have h2 := hhi n hn
      rw [pow_zero, one_mul] at h2
      exact absurd h2 (not_lt.2 h1)
    simp [this]
  | succ m ih =>
    rw [← Finset.sum_filter_add_sum_filter_not I (fun n ↦ ‖x - c n‖ < 2 ^ m * s),
      Finset.sum_range_succ, mul_add]
    refine add_le_add ?_ ?_
    · refine ih _ (fun n hn ↦ hV n (Finset.mem_filter.1 hn).1)
        (fun n hn p hp ↦ hsep n (Finset.mem_filter.1 hn).1 p (Finset.mem_filter.1 hp).1)
        (fun n hn ↦ hlo n (Finset.mem_filter.1 hn).1) (fun n hn ↦ (Finset.mem_filter.1 hn).2)
    · set J := I.filter fun n ↦ ¬‖x - c n‖ < 2 ^ m * s
      have hJI : ∀ n ∈ J, n ∈ I := fun n hn ↦ (Finset.mem_filter.1 hn).1
      have hcard : (J.card : ℝ) ≤ 4 ^ k * 2 ^ (m * k) := by
        refine (card_le_of_separated (x := x) (T := 2 ^ (m + 1) * s) J V hk
          (fun n hn ↦ hV n (hJI n hn)) hs (by positivity)
          (fun n hn p hp ↦ hsep n (hJI n hn) p (hJI p hp))
          (fun n hn ↦ by rw [dist_eq_norm]; exact (hhi n (hJI n hn)).le)).trans ?_
        rw [mul_div_cancel_right₀ _ hs.ne']
        have h1 : (1 : ℝ) + 2 ^ (m + 1) ≤ 4 * 2 ^ m := by
          have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
          rw [pow_succ]; linarith
        refine (pow_le_pow_left₀ (by positivity) h1 k).trans_eq ?_
        rw [mul_pow, ← pow_mul]
      have hterm : ∀ n ∈ J, 1 / ‖x - c n‖ ^ (d - 2) ≤ 1 / (2 ^ m * s) ^ (d - 2) := by
        intro n hn
        have : 2 ^ m * s ≤ ‖x - c n‖ := not_lt.1 (Finset.mem_filter.1 hn).2
        gcongr
      refine (Finset.sum_le_card_nsmul J _ _ hterm).trans ?_
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
      rw [mul_pow, ← pow_mul]
      field_simp

/-- The bound for `u = ∑ (rₙ/|x - cₙ|)^(d-2)` at a point `x` outside the open balls, if
`rₙ^(d-2) ≤ τ`: `u ≤ 1 + τ 4ᵏ s^(2-d) ∑_{i < m} 2^(ik) / 2^(i(d-2))`. At most one centre is at
distance less than `s` from `x`, and its term is at most `1`; `UB.sum_inv_norm_sub_pow_le` estimates
the others. -/
theorem sum_div_norm_sub_pow_le (I : Finset ι) (V : AffineSubspace ℝ (Space d)) {k m : ℕ}
    (hk : Module.finrank ℝ V.direction ≤ k) (hV : ∀ n ∈ I, c n ∈ V) {s τ : ℝ} (hs : 0 < s)
    (hsep : ∀ n ∈ I, ∀ m ∈ I, n ≠ m → 2 * s ≤ dist (c n) (c m))
    (hr : ∀ n ∈ I, 0 ≤ r n) (hx : ∀ n ∈ I, r n ≤ ‖x - c n‖) (hτ0 : 0 ≤ τ)
    (hτ : ∀ n ∈ I, r n ^ (d - 2) ≤ τ)
    (hhi : ∀ n ∈ I, ‖x - c n‖ < 2 ^ m * s) :
    ∑ n ∈ I, (r n / ‖x - c n‖) ^ (d - 2) ≤
      1 + τ * (4 ^ k / s ^ (d - 2) *
        ∑ i ∈ Finset.range m, (2 : ℝ) ^ (i * k) / 2 ^ (i * (d - 2))) := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]
    positivity
  obtain ⟨n₀, hn₀, hmin⟩ := I.exists_min_image (fun n ↦ ‖x - c n‖) hne
  rw [← Finset.add_sum_erase I _ hn₀]
  have hJI : ∀ n ∈ I.erase n₀, n ∈ I := fun n hn ↦ Finset.mem_of_mem_erase hn
  have hlo : ∀ n ∈ I.erase n₀, s ≤ ‖x - c n‖ := by
    intro n hn
    have h1 := hsep n (hJI n hn) n₀ hn₀ (Finset.ne_of_mem_erase hn)
    have h2 := dist_triangle_left (c n) (c n₀) x
    rw [dist_eq_norm x, dist_eq_norm x] at h2
    linarith [hmin n (hJI n hn)]
  refine add_le_add ?_ ?_
  · refine pow_le_one₀ (div_nonneg (hr n₀ hn₀) (norm_nonneg _)) ?_
    exact div_le_one_of_le₀ (hx n₀ hn₀) (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_inv_norm_sub_pow_le (c := c) (x := x) (m := m) (I.erase n₀) V hk
      (fun n hn ↦ hV n (hJI n hn)) hs (fun n hn p hp ↦ hsep n (hJI n hn) p (hJI p hp)) hlo
      (fun n hn ↦ hhi n (hJI n hn))) hτ0)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rw [div_pow, mul_one_div]
  exact div_le_div_of_nonneg_right (hτ n (hJI n hn)) (by positivity)

/-- `UB.sum_div_norm_sub_pow_le`, with the dyadic weights written as a geometric progression of
ratio `q = 2ᵏ / 2^(d-2)`. -/
theorem sum_div_norm_sub_pow_le_geom (I : Finset ι) (V : AffineSubspace ℝ (Space d)) {k m : ℕ}
    (hk : Module.finrank ℝ V.direction ≤ k) (hV : ∀ n ∈ I, c n ∈ V) {s τ q : ℝ} (hs : 0 < s)
    (hsep : ∀ n ∈ I, ∀ m ∈ I, n ≠ m → 2 * s ≤ dist (c n) (c m))
    (hr : ∀ n ∈ I, 0 ≤ r n) (hx : ∀ n ∈ I, r n ≤ ‖x - c n‖) (hτ0 : 0 ≤ τ)
    (hτ : ∀ n ∈ I, r n ^ (d - 2) ≤ τ) (hhi : ∀ n ∈ I, ‖x - c n‖ < 2 ^ m * s)
    (hq : (2 : ℝ) ^ k / 2 ^ (d - 2) = q) :
    ∑ n ∈ I, (r n / ‖x - c n‖) ^ (d - 2) ≤
      1 + τ * (4 ^ k / s ^ (d - 2) * ∑ i ∈ Finset.range m, q ^ i) := by
  refine (sum_div_norm_sub_pow_le I V hk hV hs hsep hr hx hτ0 hτ hhi).trans_eq ?_
  congr 3
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_mul', pow_mul', ← div_pow, hq]

/-- The ratio in `UB.sum_div_norm_sub_pow_le_geom` for `k = d`. -/
theorem two_pow_div_two_pow_sub_two (hd : 2 ≤ d) : (2 : ℝ) ^ d / 2 ^ (d - 2) = 4 := by
  obtain ⟨κ, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.add_sub_cancel, pow_add, mul_div_cancel_left₀ _ (by positivity)]
  norm_num

/-! ### Local finiteness -/

/-- Only finitely many separated points lie in a ball. -/
theorem IsSeparated.finite_norm_le (hc : IsSeparated c) (T : ℝ) : {n | ‖c n‖ ≤ T}.Finite := by
  obtain ⟨ε, hε, hsep⟩ := hc
  rcases lt_or_ge T 0 with hT | hT
  · refine finite_empty.subset fun n (hn : ‖c n‖ ≤ T) ↦ ?_
    exact ((norm_nonneg (c n)).not_gt (hn.trans_lt hT)).elim
  by_contra hinf
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + T / ε) ^ d)
  obtain ⟨I, hI, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have h := card_le_of_separated (c := c) (x := 0) (k := d) I ⊤
    finrank_direction_top_le (fun n _ ↦ AffineSubspace.mem_top ℝ _ _) hε hT (fun n _ m _ ↦ hsep n m)
    (fun n hn ↦ by rw [dist_zero_left]; exact hI hn)
  rw [hcard] at h
  exact h.not_gt hN

/-- Disjoint closed balls with separated centres are a locally finite family. -/
theorem IsBallConfiguration.locallyFinite (h : IsBallConfiguration c r)
    (hc : IsSeparated c) : LocallyFinite fun n ↦ closedBall (c n) (r n) := by
  intro z
  refine ⟨ball z 1, ball_mem_nhds _ one_pos, ?_⟩
  set T := ‖z‖ + 1
  have hT0 : 0 < T := by positivity
  set S : Set ι := {n | T + 1 < ‖c n‖ ∧ ∃ y ∈ closedBall (c n) (r n), ‖y‖ ≤ T}
  have hSfin : S.Finite := by
    set q : S → Space d := fun n ↦ ((T + 1) / ‖c n.val‖) • c n.val with hq
    have hcpos : ∀ n : S, 0 < ‖c n.val‖ := fun n ↦
      (by linarith : (0 : ℝ) < T + 1).trans n.property.1
    have hqnorm : ∀ n : S, ‖q n‖ = T + 1 := by
      intro n
      have := hcpos n
      rw [hq, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ this.ne']
    have hsub : ∀ n : S, closedBall (q n) 1 ⊆ closedBall (c n.val) (r n.val) := by
      intro n
      have hpos := hcpos n
      obtain ⟨y, hy, hyT⟩ := n.property.2
      have hr : ‖c n.val‖ - T ≤ r n.val := by
        have h1 := norm_sub_norm_le (c n.val) y
        rw [mem_closedBall, dist_comm, dist_eq_norm] at hy
        linarith
      have hdist : dist (q n) (c n.val) = ‖c n.val‖ - (T + 1) := by
        have h1 : (T + 1) / ‖c n.val‖ ≤ 1 := (div_le_one hpos).2 n.property.1.le
        have h2 : c n.val - q n = (1 - (T + 1) / ‖c n.val‖) • c n.val := by
          rw [sub_smul, one_smul]
        rw [dist_comm, dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg (by linarith),
          sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
      exact closedBall_subset_closedBall' (by rw [hdist]; linarith)
    have hsepq : IsSeparated q := by
      refine ⟨1, one_pos, fun n m hnm ↦ ?_⟩
      by_contra! hlt
      have hmid : ∀ a b : Space d, dist a b < 2 * 1 → midpoint ℝ a b ∈ closedBall a 1 := by
        intro a b hab
        rw [mem_closedBall, dist_midpoint_left, Real.norm_ofNat]
        linarith
      have h1 := hsub n (hmid _ _ hlt)
      have h2 : midpoint ℝ (q n) (q m) ∈ closedBall (c m.val) (r m.val) := by
        rw [midpoint_comm]
        exact hsub m (hmid _ _ (by rwa [dist_comm]))
      exact (h.disjoint n.val m.val (Subtype.coe_injective.ne hnm)).le_bot ⟨h1, h2⟩
    have := hsepq.finite_norm_le (T + 1)
    rw [eq_univ_of_forall (s := {n | ‖q n‖ ≤ T + 1}) fun n ↦ (hqnorm n).le] at this
    have : Finite S := finite_univ_iff.1 this
    exact toFinite S
  refine ((hc.finite_norm_le (T + 1)).union hSfin).subset ?_
  rintro n ⟨y, hy, hyz⟩
  rcases le_or_gt ‖c n‖ (T + 1) with h1 | h1
  · exact Or.inl h1
  refine Or.inr ⟨h1, y, hy, ?_⟩
  rw [mem_ball, dist_eq_norm] at hyz
  have := norm_sub_norm_le y z
  linarith

/-- The union of a locally finite family of closed balls is closed. -/
theorem isClosed_ballUnion (h : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    IsClosed (ballUnion c r) :=
  h.isClosed_iUnion fun _ ↦ isClosed_closedBall

/-- The origin lies in none of the balls of a configuration. -/
theorem IsBallConfiguration.zero_notMem_ballUnion (h : IsBallConfiguration c r) :
    (0 : Space d) ∉ ballUnion c r := by
  simpa only [ballUnion, mem_iUnion, not_exists] using h.zero_notMem

/-- The radius of each ball is less than the distance of its centre to the origin. -/
theorem IsBallConfiguration.lt_norm (h : IsBallConfiguration c r) (n : ι) : r n < ‖c n‖ := by
  simpa using h.zero_notMem n

/-! ### Dyadic shells -/

/-- The indices `n` with `ε 2ᵏ ≤ |cₙ| < ε 2^(k+1)`, for centres such that every ball contains
finitely many of them. -/
def shell (hfin : ∀ T : ℝ, {n | ‖c n‖ ≤ T}.Finite) (ε : ℝ) (k : ℕ) : Finset ι :=
  ((hfin (ε * 2 ^ (k + 1))).subset
    (t := {n | ε * 2 ^ k ≤ ‖c n‖ ∧ ‖c n‖ < ε * 2 ^ (k + 1)}) fun _ hn ↦ hn.2.le).toFinset

/-- The definition of `UB.shell`. -/
theorem mem_shell {hfin : ∀ T : ℝ, {n | ‖c n‖ ≤ T}.Finite} {ε : ℝ} {k : ℕ} {n : ι} :
    n ∈ shell hfin ε k ↔ ε * 2 ^ k ≤ ‖c n‖ ∧ ‖c n‖ < ε * 2 ^ (k + 1) :=
  Finite.mem_toFinset _

/-- A nonnegative series over the centres converges if the sums over the dyadic shells form a
convergent series. -/
theorem summable_of_summable_shell (hfin : ∀ T : ℝ, {n | ‖c n‖ ≤ T}.Finite) {ε : ℝ} (hε : 0 < ε)
    {f : ι → ℝ} (hf : ∀ n, 0 ≤ f n) (hs : Summable fun k ↦ ∑ n ∈ shell hfin ε k, f n) :
    Summable f := by
  -- every centre outside `B(0, ε)` lies in a shell
  have hex : ∀ n : {n // n ∉ (hfin ε).toFinset}, ∃ k, n.val ∈ shell hfin ε k := by
    intro n
    have hn : ε < ‖c n‖ := by simpa using n.property
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hε).2 hn.le) (one_lt_two (α := ℝ))
    exact ⟨k, mem_shell.2 ⟨(le_div_iff₀' hε).1 hk1, (div_lt_iff₀' hε).1 hk2⟩⟩
  choose κ hκ using hex
  refine (Finset.summable_compl_iff (hfin ε).toFinset).1
    (summable_of_sum_le (c := ∑' k, ∑ n ∈ shell hfin ε k, f n) (fun n ↦ hf _) fun u ↦ ?_)
  rw [← Finset.sum_fiberwise_of_maps_to (t := u.image κ) fun n ↦ Finset.mem_image_of_mem κ]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
    (hs.sum_le_tsum _ fun k _ ↦ Finset.sum_nonneg fun n _ ↦ hf n)
  change ∑ n ∈ u with κ n = k, f (Function.Embedding.subtype _ n) ≤ _
  rw [← Finset.sum_map]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun n _ _ ↦ hf n
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hn
  exact (Finset.mem_filter.1 hm).2 ▸ hκ m

/-! ### The complement is connected -/

/-- Disjoint closed balls of a locally finite family can be enlarged a little: the larger balls are
still disjoint and locally finite, and they avoid a given finite set of points outside the balls. -/
private lemma exists_larger_radii (hr : ∀ n, 0 < r n)
    (hdisj : ∀ n m, n ≠ m → Disjoint (closedBall (c n) (r n)) (closedBall (c m) (r m)))
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) {s : Set (Space d)} (hs : s.Finite)
    (hsr : ∀ q ∈ s, ∀ n, q ∉ closedBall (c n) (r n)) :
    ∃ ρ : ι → ℝ, (∀ n, r n < ρ n) ∧
      (∀ n m z, z ∈ closedBall (c n) (ρ n) → z ∈ closedBall (c m) (ρ m) → n = m) ∧
      (∀ q ∈ s, ∀ n, q ∉ closedBall (c n) (ρ n)) ∧
      LocallyFinite fun n ↦ closedBall (c n) (ρ n) := by
  have hex : ∀ n, ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ b ∈ closedBall (c n) (r n),
      ∀ q, q ∈ s ∨ (∃ m, m ≠ n ∧ q ∈ closedBall (c m) (r m)) → 3 * e ≤ dist b q := by
    intro n
    set C : Set (Space d) := (⋃ m : {m // m ≠ n}, closedBall (c m.val) (r m.val)) ∪ s
    have hCcl : IsClosed C :=
      ((hfin.comp_injective Subtype.val_injective).isClosed_iUnion fun _ ↦
        isClosed_closedBall).union hs.isClosed
    have hdis : Disjoint (closedBall (c n) (r n)) C :=
      Disjoint.union_right (disjoint_iUnion_right.2 fun m ↦ hdisj n m.val m.property.symm)
        (Set.disjoint_right.2 fun q hq ↦ hsr q hq n)
    obtain ⟨δ, hδ, hth⟩ := hdis.exists_cthickenings (isCompact_closedBall _ _) hCcl
    refine ⟨min 1 (δ / 3), lt_min one_pos (by positivity), min_le_left _ _,
      fun b hb q hq ↦ ?_⟩
    have hqC : q ∈ C := hq.elim Or.inr fun ⟨m, hm, hqm⟩ ↦ Or.inl (mem_iUnion.2 ⟨⟨m, hm⟩, hqm⟩)
    have h3 : 3 * min 1 (δ / 3) ≤ δ := by linarith [min_le_right (1 : ℝ) (δ / 3)]
    refine h3.trans (le_of_not_gt fun hlt ↦ ?_)
    exact hth.le_bot ⟨mem_cthickening_of_dist_le q b δ _ hb (by rw [dist_comm]; exact hlt.le),
      self_subset_cthickening _ hqC⟩
  choose e he0 he1 hsep using hex
  -- a point of the larger ball is close to a point of the smaller one
  have hclose : ∀ n z, z ∈ closedBall (c n) (r n + e n) →
      ∃ b ∈ closedBall (c n) (r n), dist z b ≤ e n := by
    intro n z hz
    rw [add_comm, ← cthickening_closedBall (he0 n).le (hr n).le,
      (isCompact_closedBall _ _).cthickening_eq_biUnion_closedBall (he0 n).le] at hz
    simpa only [mem_iUnion₂, exists_prop, mem_closedBall] using hz
  refine ⟨fun n ↦ r n + e n, fun n ↦ lt_add_of_pos_right _ (he0 n), fun n m z hn hm ↦ ?_,
    fun q hq n hqn ↦ ?_, fun z ↦ ⟨ball z 1, ball_mem_nhds _ one_pos, ?_⟩⟩
  · by_contra hnm
    obtain ⟨a, ha, haz⟩ := hclose n z hn
    obtain ⟨b, hb, hbz⟩ := hclose m z hm
    have h1 := hsep n a ha b (Or.inr ⟨m, Ne.symm hnm, hb⟩)
    have h2 := hsep m b hb a (Or.inr ⟨n, hnm, ha⟩)
    rw [dist_comm] at h2
    linarith [he0 n, he0 m, dist_triangle_left a b z]
  · obtain ⟨b, hb, hbq⟩ := hclose n q hqn
    have h1 := hsep n b hb q (Or.inl hq)
    rw [dist_comm] at h1
    linarith [he0 n]
  · refine (hfin.finite_nonempty_inter_compact (isCompact_closedBall z 2)).subset ?_
    rintro n ⟨w, hw, hwz⟩
    obtain ⟨b, hb, hbw⟩ := hclose n w hw
    refine ⟨b, hb, ?_⟩
    rw [mem_ball] at hwz
    rw [mem_closedBall]
    linarith [he1 n, dist_triangle_left b z w]

/-- The radial push out of the disjoint balls `B(cₙ, ρₙ)`: a continuous map on the complement of
the set of centres that sends each punctured ball into its boundary sphere and fixes the other
points. -/
private lemma exists_radial_push {ρ : ι → ℝ}
    (hdisj : ∀ n m z, z ∈ closedBall (c n) (ρ n) → z ∈ closedBall (c m) (ρ m) → n = m)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (ρ n)) :
    ∃ Φ : ((range c)ᶜ : Set (Space d)) → Space d, Continuous Φ ∧
      (∀ z, (∀ n, z.val ∉ closedBall (c n) (ρ n)) → Φ z = z.val) ∧
      ∀ z n, z.val ∈ closedBall (c n) (ρ n) → dist (Φ z) (c n) = ρ n := by
  set f : ι → ((range c)ᶜ : Set (Space d)) → Space d := fun n z ↦
    (max (ρ n / ‖z.val - c n‖) 1 - 1) • (z.val - c n) with hf
  have hne : ∀ (z : ((range c)ᶜ : Set (Space d))) n, ‖z.val - c n‖ ≠ 0 := fun z n h0 ↦
    z.property ⟨n, (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm⟩
  have hfcont : ∀ n, Continuous (f n) := fun n ↦ by
    have h1 : Continuous fun z : ((range c)ᶜ : Set (Space d)) ↦ z.val - c n :=
      continuous_subtypeVal.sub continuous_const
    exact (((continuous_const.div h1.norm fun z ↦ hne z n).max continuous_const).sub
      continuous_const).smul h1
  have hfzero : ∀ n z, z.val ∉ closedBall (c n) (ρ n) → f n z = 0 := by
    intro n z hz
    rw [mem_closedBall, dist_eq_norm, not_le] at hz
    have h1 : ρ n / ‖z.val - c n‖ ≤ 1 := div_le_one_of_le₀ hz.le (norm_nonneg _)
    simp only [hf, max_eq_right h1, sub_self, zero_smul]
  refine ⟨fun z ↦ z.val + ∑ᶠ n, f n z, continuous_subtypeVal.add (continuous_finsum hfcont ?_),
    fun z hz ↦ ?_, fun z n hz ↦ ?_⟩
  · refine (hfin.preimage_continuous continuous_subtypeVal).subset fun n z hz ↦ ?_
    by_contra h1
    exact hz (hfzero n z h1)
  · simp only [finsum_eq_zero_of_forall_eq_zero fun n ↦ hfzero n z (hz n), add_zero]
  · have h1 : ∑ᶠ m, f m z = f n z :=
      finsum_eq_single _ n fun m hm ↦ hfzero m z fun h2 ↦ hm (hdisj m n _ h2 hz)
    have hpos : 0 < ‖z.val - c n‖ := (norm_nonneg _).lt_of_ne' (hne z n)
    have h2 : 1 ≤ ρ n / ‖z.val - c n‖ := by
      rw [one_le_div hpos, ← dist_eq_norm]
      exact hz
    have h3 : z.val + f n z - c n = (ρ n / ‖z.val - c n‖) • (z.val - c n) := by
      simp only [hf, max_eq_left h2, sub_smul, one_smul]
      abel
    change dist (z.val + ∑ᶠ m, f m z) (c n) = ρ n
    rw [h1, dist_eq_norm, h3, norm_smul, Real.norm_of_nonneg (zero_le_one.trans h2),
      div_mul_cancel₀ _ hpos.ne']

/-- In dimension at least two, the complement of a locally finite family of disjoint closed balls
is connected. -/
theorem isPreconnected_compl_ballUnion (hd : 2 ≤ d) (hr : ∀ n, 0 < r n)
    (hdisj : ∀ n m, n ≠ m → Disjoint (closedBall (c n) (r n)) (closedBall (c m) (r m)))
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    IsPreconnected (ballUnion c r)ᶜ := by
  refine isPreconnected_of_forall_pair fun x hx y hy ↦ ?_
  simp only [ballUnion, mem_compl_iff, mem_iUnion, not_exists] at hx hy
  obtain ⟨ρ, hrρ, hdisj', hnot, hfin'⟩ := exists_larger_radii (s := {x, y}) hr hdisj hfin
    (toFinite _) (by rintro q (rfl | rfl) <;> assumption)
  obtain ⟨Φ, hΦ, hout, hin⟩ := exists_radial_push hdisj' hfin'
  -- the set of centres is countable, so its complement is connected
  have hN : (range c).Countable := by
    have hf : LocallyFinite fun n ↦ ({c n} : Set (Space d)) :=
      hfin.subset fun n ↦ singleton_subset_iff.2 (mem_closedBall_self (hr n).le)
    have : Countable ι := countable_univ_iff.1 (hf.countable_univ fun _ ↦ singleton_nonempty _)
    exact countable_range c
  have hrank : 1 < Module.rank ℝ (Space d) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hd
  have : PreconnectedSpace ((range c)ᶜ : Set (Space d)) :=
    isPreconnected_iff_preconnectedSpace.1
      (hN.isConnected_compl_of_one_lt_rank hrank).isPreconnected
  have hmem : ∀ q ∈ ({x, y} : Set (Space d)), q ∈ range Φ := by
    intro q hq
    have hqN : q ∈ (range c)ᶜ := by
      rintro ⟨n, rfl⟩
      exact hnot _ hq n (mem_closedBall_self ((hr n).trans (hrρ n)).le)
    exact ⟨⟨q, hqN⟩, hout _ (hnot q hq)⟩
  refine ⟨range Φ, ?_, hmem x (Or.inl rfl), hmem y (Or.inr rfl), isPreconnected_range hΦ⟩
  rintro _ ⟨z, rfl⟩
  simp only [ballUnion, mem_compl_iff, mem_iUnion, not_exists]
  intro m hm
  have hm' := closedBall_subset_closedBall (hrρ m).le hm
  by_cases hz : ∃ n, z.val ∈ closedBall (c n) (ρ n)
  · obtain ⟨n, hn⟩ := hz
    have h1 := hin z n hn
    obtain rfl := hdisj' n m (Φ z) (mem_closedBall.2 h1.le) hm'
    rw [mem_closedBall, h1] at hm
    exact (hrρ n).not_ge hm
  · push Not at hz
    rw [hout z hz] at hm'
    exact hz m hm'

end UB
