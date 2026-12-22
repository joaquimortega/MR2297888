/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Summable
public import UnavoidableBalls.Annuli

/-!
# Lemma 1, Theorem 1 and the remarks on hyperplanes

`UB.lemma1` is the estimate (3.2) with the constant of the paper. Theorem 1 follows from the
criterion of `UnavoidableBalls.Annuli`, and so do the variants for centres on an affine subspace
(Remark on p. 228).

## Implementation notes

Theorem 1 and its two variants on affine subspaces go through one private criterion,
`summable_of_potential_le`, for the shells `ε 2ᵏ ≤ |cₙ| < ε 2^(k+1)`. The bound `M` of the
hypotheses is replaced by `max M 0`, so that an empty family needs no separate treatment.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r : ι → ℝ}

/-- A point of the boundary of the union of the balls lies in none of the open balls. -/
private theorem le_norm_sub_of_mem_frontier {A : Set (Space d)} {J : Set ι}
    (hJ : ∀ n ∈ J, closedBall (c n) (r n) ⊆ A)
    {ξ : Space d} (hξ : ξ ∈ frontier A) : ∀ n ∈ J, r n ≤ ‖ξ - c n‖ := by
  intro n hn
  by_contra! hlt
  exact hξ.2 (interior_maximal (ball_subset_closedBall.trans (hJ n hn)) isOpen_ball
    (mem_ball_iff_norm.2 hlt))

/-- The bound for the potential at a point outside the open balls, when the dyadic weights in
`UB.sum_div_norm_sub_pow_le` form a geometric progression of ratio `q = 2ᵏ / 2^(d-2)`. -/
private theorem potential_le (I : Finset ι) (V : AffineSubspace ℝ (Space d)) {k m : ℕ}
    (hk : Module.finrank ℝ V.direction ≤ k) (hV : ∀ n ∈ I, c n ∈ V) {s τ q : ℝ} (hs : 0 < s)
    (hsep : ∀ n m, n ≠ m → 2 * s ≤ dist (c n) (c m)) (hr : ∀ n, 0 < r n) {ξ : Space d}
    (hξ : ∀ n ∈ I, r n ≤ ‖ξ - c n‖) (hτ0 : 0 ≤ τ) (hτ : ∀ n ∈ I, r n ^ (d - 2) ≤ τ)
    (hhi : ∀ n ∈ I, ‖ξ - c n‖ < 2 ^ m * s) (hq : (2 : ℝ) ^ k / 2 ^ (d - 2) = q) :
    potential I c r ξ ≤ 1 + τ * (4 ^ k / s ^ (d - 2) * ∑ i ∈ Finset.range m, q ^ i) := by
  refine (sum_div_norm_sub_pow_le I V hk hV hs (fun n _ m _ h ↦ hsep n m h)
    (fun n _ ↦ (hr n).le) hξ hτ0 hτ hhi).trans_eq ?_
  congr 3
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_mul', pow_mul', ← div_pow, hq]

/-- The criterion for shells of ratio `2`: if the potentials of the balls of the shells are
uniformly bounded on the boundary, from some shell on, and the balls are avoidable, then
`∑ (rₙ / |cₙ|)^(d-2) < ∞`. -/
private theorem summable_of_potential_le (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hsep : IsSeparated c) {ε K : ℝ} (hε : 0 < ε) (I : ℕ → Finset ι)
    (hI : ∀ k n, n ∈ I k ↔ ε * 2 ^ k ≤ ‖c n‖ ∧ ‖c n‖ < ε * 2 ^ (k + 1)) (k₀ : ℕ)
    (hu : ∀ k, k₀ ≤ k → ∀ ξ ∈ frontier (ballUnion c r), ‖ξ‖ ≤ 16 * (ε * 2 ^ k) →
      potential (I k) c r ξ ≤ K)
    (hav : AvoidableFrom (ballUnion c r) 0) : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2) := by
  set f : ι → ℝ := fun n ↦ (r n / ‖c n‖) ^ (d - 2)
  have hf0 : ∀ n, 0 ≤ f n := fun n ↦
    pow_nonneg (div_nonneg (h.pos n).le (norm_nonneg _)) _
  have hG : Summable fun k ↦ ∑ n ∈ I k, f n := by
    by_contra hns
    have hpow : ∀ k, ε * 2 ^ k₀ * 2 ^ k = ε * 2 ^ (k₀ + k) := fun k ↦ by
      rw [pow_add, mul_assoc]
    refine not_avoidableFrom_of_not_summable (c := c) hd
      (isClosed_ballUnion (h.locallyFinite hsep)) h.zero_notMem_ballUnion
      (lam := ε * 2 ^ k₀) (by positivity) (fun k ↦ I (k₀ + k)) (fun _ ↦ r) (fun _ ↦ max K 1)
      (fun _ n _ ↦ h.pos n) (fun _ n _ ↦ subset_iUnion (fun n ↦ closedBall (c n) (r n)) n)
      (fun k n hn ↦ ?_) (fun k n hn ↦ ?_) (fun _ ↦ lt_max_of_lt_right one_pos)
      (fun k ξ hξ hξn ↦ ?_) (fun hs ↦ hns ?_) hav
    · rw [hpow]
      exact ((hI _ _).1 hn).1
    · rw [pow_succ, ← mul_assoc, hpow, mul_assoc, ← pow_succ]
      exact ((hI _ _).1 hn).2.le
    · rw [hpow] at hξn
      exact (hu _ (Nat.le_add_right _ _) ξ hξ hξn).trans (le_max_left _ _)
    · refine (summable_nat_add_iff k₀).1 ((hs.mul_right (max K 1)).congr fun k ↦ ?_)
      rw [div_mul_cancel₀ _ (lt_max_of_lt_right one_pos).ne', add_comm k]
  have hfin : {n | ‖c n‖ ≤ ε}.Finite := hsep.finite_norm_le ε
  refine summable_of_sum_le (c := ∑ n ∈ hfin.toFinset, f n + ∑' k, ∑ n ∈ I k, f n) hf0
    fun u ↦ ?_
  have hshell : ∀ n, ε < ‖c n‖ → ∃ k, n ∈ I k := by
    intro n hn
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := ‖c n‖ / ε) (y := 2)
      ((one_le_div hε).2 hn.le) one_lt_two
    rw [le_div_iff₀' hε] at hk1
    rw [div_lt_iff₀' hε] at hk2
    exact ⟨k, (hI _ _).2 ⟨hk1, hk2⟩⟩
  choose! κ hκ using hshell
  classical
  rw [← Finset.sum_filter_add_sum_filter_not u (fun n ↦ ‖c n‖ ≤ ε)]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun n _ _ ↦ hf0 n
    exact hfin.mem_toFinset.2 (Finset.mem_filter.1 hn).2
  set w := u.filter fun n ↦ ¬‖c n‖ ≤ ε
  have hdisj : (↑(w.image κ) : Set ℕ).PairwiseDisjoint I := by
    intro k _ l _ hkl
    refine Finset.disjoint_left.2 fun n hk hl ↦ hkl ?_
    have key : ∀ a b, n ∈ I a → n ∈ I b → ¬a < b := by
      intro a b ha hb hab
      have h1 := ((hI _ _).1 ha).2
      have h2 := ((hI _ _).1 hb).1
      have h3 : ε * 2 ^ (a + 1) ≤ ε * 2 ^ b :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hab) hε.le
      linarith
    exact le_antisymm (not_lt.1 (key l k hl hk)) (not_lt.1 (key k l hk hl))
  have hsub : w ⊆ (w.image κ).biUnion I := fun n hn ↦
    Finset.mem_biUnion.2 ⟨κ n, Finset.mem_image_of_mem κ hn,
      hκ n (not_le.1 (Finset.mem_filter.1 hn).2)⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hf0 n).trans ?_
  rw [Finset.sum_biUnion hdisj]
  exact hG.sum_le_tsum _ fun k _ ↦ Finset.sum_nonneg fun n _ ↦ hf0 n

/-- The shell `ε 2ᵏ ≤ |cₙ| < ε 2^(k+1)` of separated centres is finite. -/
private theorem finite_shell (hsep : IsSeparated c) (ε : ℝ) (k : ℕ) :
    {n | ε * 2 ^ k ≤ ‖c n‖ ∧ ‖c n‖ < ε * 2 ^ (k + 1)}.Finite :=
  (hsep.finite_norm_le (ε * 2 ^ (k + 1))).subset fun _ hn ↦ hn.2.le

/-- **Lemma 1**, in the form (3.2). Let the centres satisfy `|cₙ - cₘ| ≥ 2ε` and
`rₙ^(d-2) |cₙ|² ≤ M`, let `I` consist of the `n` with `ε 2^(m-1) < |cₙ| ≤ ε 2ᵐ`, and let
`R = ε 2^(m-1)`. For `x` on the sphere `S(0, R)`, outside the balls with index in `I`, the harmonic
measure of these balls in `B(0, 16R)` is at least `(2^(d-1) C)⁻¹ ∑_{n ∈ I} (rₙ / |cₙ|)^(d-2)`, where
`C = 1 + 4^(d+3) M ε^(-d)`. -/
theorem lemma1 (hd : 3 ≤ d) (h : IsBallConfiguration c r) {ε M : ℝ} (hε : 0 < ε)
    (hsep : ∀ n m, n ≠ m → 2 * ε ≤ dist (c n) (c m)) (hM : ∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ M)
    (m : ℕ) (I : Finset ι) (hI : ∀ n, n ∈ I ↔ ε * 2 ^ m / 2 < ‖c n‖ ∧ ‖c n‖ ≤ ε * 2 ^ m)
    {x : Space d} (hx : ‖x‖ = ε * 2 ^ m / 2) (hxA : ∀ n ∈ I, x ∉ closedBall (c n) (r n)) :
    1 / (2 ^ (d - 1) * (1 + 4 ^ (d + 3) * M / ε ^ d)) * ∑ n ∈ I, (r n / ‖c n‖) ^ (d - 2) ≤
      harmonicMeasure (ball 0 (16 * (ε * 2 ^ m / 2))) (⋃ n ∈ I, closedBall (c n) (r n)) x := by
  set R := ε * 2 ^ m / 2 with hRdef
  set A := ⋃ n ∈ I, closedBall (c n) (r n) with hAdef
  have hR : 0 < R := by positivity
  have h2R : ε * 2 ^ m = 2 * R := by
    rw [hRdef]
    ring
  have hsub : ∀ n ∈ I, closedBall (c n) (r n) ⊆ A := fun n hn ↦
    subset_biUnion_of_mem (u := fun n ↦ closedBall (c n) (r n)) hn
  have hA : IsClosed A := isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall
  have hxD : x ∈ ball (0 : Space d) (16 * R) \ A := by
    refine ⟨mem_ball_zero_iff.2 (by linarith), fun hmem ↦ ?_⟩
    obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 hmem
    exact hxA n hn hxn
  rcases I.eq_empty_or_nonempty with hIe | ⟨n₀, -⟩
  · rw [hIe, Finset.sum_empty, mul_zero]
    exact harmonicMeasure_nonneg (Or.inl hxD.1)
  have hlo : ∀ n ∈ I, R ≤ ‖c n‖ := fun n hn ↦ ((hI n).1 hn).1.le
  have hhi : ∀ n ∈ I, ‖c n‖ ≤ 2 * R := fun n hn ↦ ((hI n).1 hn).2.trans_eq h2R
  have hM0 : 0 ≤ M := le_trans (mul_nonneg (pow_nonneg (h.pos n₀).le _) (sq_nonneg _)) (hM n₀)
  set K := 1 + 4 ^ (d + 3) * M / ε ^ d with hKdef
  have hK : 0 < K := by positivity
  have hu : ∀ ξ ∈ frontier A, ‖ξ‖ ≤ 16 * R → potential I c r ξ ≤ K := by
    intro ξ hξ _
    have hξA : ξ ∈ A := hA.frontier_subset hξ
    obtain ⟨m₀, hm₀, hξm⟩ := mem_iUnion₂.1 hξA
    have hξn : ‖ξ‖ < 4 * R := by
      have h1 := norm_le_norm_add_norm_sub' ξ (c m₀)
      have h2 := mem_closedBall_iff_norm.1 hξm
      linarith [h.lt_norm m₀, hhi m₀ hm₀]
    have hτ : ∀ n ∈ I, r n ^ (d - 2) ≤ M / R ^ 2 := by
      intro n hn
      rw [le_div_iff₀ (by positivity)]
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le (hlo n hn) 2)
        (pow_nonneg (h.pos n).le _)) (hM n)
    have hfar : ∀ n ∈ I, ‖ξ - c n‖ < 2 ^ (m + 2) * ε := by
      intro n hn
      have h1 := norm_sub_le ξ (c n)
      have h2 : (2 : ℝ) ^ (m + 2) * ε = 8 * R := by
        rw [hRdef, pow_add]
        ring
      linarith [hhi n hn]
    refine (potential_le I ⊤ (k := d) (m := m + 2) (q := 4) (τ := M / R ^ 2)
      (by rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin])
      (fun _ _ ↦ AffineSubspace.mem_top _ _ _) hε hsep h.pos
      (fun n hn ↦ le_norm_sub_of_mem_frontier (J := (I : Set ι)) hsub hξ n hn)
      (by positivity) hτ hfar ?_).trans ?_
    · obtain ⟨κ, rfl⟩ : ∃ κ, d = κ + 2 := ⟨d - 2, by omega⟩
      rw [Nat.add_sub_cancel, pow_add, mul_div_cancel_left₀ _ (by positivity)]
      norm_num
    obtain ⟨κ, rfl⟩ : ∃ κ, d = κ + 2 := ⟨d - 2, by omega⟩
    have hsum : ∑ i ∈ Finset.range (m + 2), (4 : ℝ) ^ i ≤ 4 ^ (m + 2) / 3 := by
      rw [geom_sum_eq (by norm_num)]
      norm_num
      linarith
    refine (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum
      (by positivity)) (by positivity)) 1).trans ?_
    have h4 : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have heq : M / R ^ 2 * (4 ^ (κ + 2) / ε ^ (κ + 2 - 2) * (4 ^ (m + 2) / 3)) =
        (64 / 3) * (4 ^ (κ + 2) * M / ε ^ (κ + 2)) := by
      rw [Nat.add_sub_cancel, hRdef, pow_add (4 : ℝ) m, h4]
      field_simp
      ring
    have h64 : 4 ^ (κ + 2 + 3) * M / ε ^ (κ + 2) = 64 * (4 ^ (κ + 2) * M / ε ^ (κ + 2)) := by
      rw [pow_add]
      ring
    have h0 : 0 ≤ 4 ^ (κ + 2) * M / ε ^ (κ + 2) := by positivity
    rw [hKdef, heq, h64]
    linarith
  refine le_trans ?_ (le_harmonicMeasure_ball hd hA I hR (fun n _ ↦ h.pos n) hsub hhi hK hu hxD)
  rw [one_div_mul_eq_div, ← div_div]
  refine div_le_div_of_nonneg_right ?_ hK.le
  rw [div_eq_inv_mul, ← inv_pow, ← one_div]
  exact half_pow_mul_sum_le_potential_sub hd I hR (fun n _ ↦ h.pos n) hlo hhi hx.le
    fun n hn he ↦ hxA n hn (he ▸ mem_closedBall_self (h.pos n).le)

/-- **Theorem 1.** Let `d ≥ 3`, and suppose that the balls satisfy the separation condition (S) and
`rₙ^(d-2) |cₙ|² ≤ M`. If the collection of balls is avoidable, then `∑ (rₙ / |cₙ|)^(d-2) < ∞`. -/
theorem theorem1 (hd : 3 ≤ d) (h : IsBallConfiguration c r) (hsep : IsSeparated c)
    (hM : ∃ M, ∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ M) (hav : AvoidableFrom (ballUnion c r) 0) :
    Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2) := by
  obtain ⟨ε, hε, hs⟩ := id hsep
  obtain ⟨M₀, hM₀⟩ := hM
  set M := max M₀ 0
  have hM : ∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ M := fun n ↦ (hM₀ n).trans (le_max_left _ _)
  set I : ℕ → Finset ι := fun k ↦ (finite_shell hsep ε k).toFinset
  have hI : ∀ k n, n ∈ I k ↔ ε * 2 ^ k ≤ ‖c n‖ ∧ ‖c n‖ < ε * 2 ^ (k + 1) := fun k n ↦
    (finite_shell hsep ε k).mem_toFinset
  refine summable_of_potential_le hd h hsep hε I hI 0 (K := 1 + 4 ^ (d + 5) * M / ε ^ d)
    (fun k _ ξ hξ hξn ↦ ?_) hav
  have hτ : ∀ n ∈ I k, r n ^ (d - 2) ≤ M / (ε * 2 ^ k) ^ 2 := by
    intro n hn
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ((hI k n).1 hn).1 2) (pow_nonneg (h.pos n).le _)) (hM n)
  have hfar : ∀ n ∈ I k, ‖ξ - c n‖ < 2 ^ (k + 5) * ε := by
    intro n hn
    have h1 := norm_sub_le ξ (c n)
    have h2 : (2 : ℝ) ^ (k + 5) * ε = 32 * (ε * 2 ^ k) := by
      rw [pow_add]
      ring
    have h3 : ε * 2 ^ (k + 1) = 2 * (ε * 2 ^ k) := by
      rw [pow_succ]
      ring
    have h4 : 0 < ε * 2 ^ k := by positivity
    linarith [((hI k n).1 hn).2]
  refine (potential_le (I k) ⊤ (k := d) (m := k + 5) (q := 4) (τ := M / (ε * 2 ^ k) ^ 2)
    (by rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin])
    (fun _ _ ↦ AffineSubspace.mem_top _ _ _) hε hs h.pos
    (fun n _ ↦ le_norm_sub_of_mem_frontier (J := univ)
      (fun n _ ↦ subset_iUnion (fun n ↦ closedBall (c n) (r n)) n) hξ n (mem_univ _))
    (by positivity) hτ hfar ?_).trans ?_
  · obtain ⟨κ, rfl⟩ : ∃ κ, d = κ + 2 := ⟨d - 2, by omega⟩
    rw [Nat.add_sub_cancel, pow_add, mul_div_cancel_left₀ _ (by positivity)]
    norm_num
  obtain ⟨κ, rfl⟩ : ∃ κ, d = κ + 2 := ⟨d - 2, by omega⟩
  have hsum : ∑ i ∈ Finset.range (k + 5), (4 : ℝ) ^ i ≤ 4 ^ (k + 5) := by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) ≤ 4 ^ (k + 5) := by positivity
    norm_num
    linarith
  refine add_le_add_right ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum
    (by positivity)) (by positivity)).trans_eq ?_) 1
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [Nat.add_sub_cancel, pow_add (4 : ℝ) k, h4, pow_add (4 : ℝ) (κ + 2) 5]
  field_simp
  ring

/-- **Remark on p. 228**, first part: if the centres lie on a hyperplane, (1.2) may be replaced in
Theorem 1 by the weaker condition `rₙ^(d-2) |cₙ| ≤ M`. -/
theorem theorem1_hyperplane (hd : 3 ≤ d) (h : IsBallConfiguration c r) (hsep : IsSeparated c)
    (V : AffineSubspace ℝ (Space d)) (hV : Module.finrank ℝ V.direction ≤ d - 1)
    (hcV : ∀ n, c n ∈ V) (hM : ∃ M, ∀ n, r n ^ (d - 2) * ‖c n‖ ≤ M)
    (hav : AvoidableFrom (ballUnion c r) 0) : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2) := by
  obtain ⟨ε, hε, hs⟩ := id hsep
  obtain ⟨M₀, hM₀⟩ := hM
  set M := max M₀ 0
  have hM : ∀ n, r n ^ (d - 2) * ‖c n‖ ≤ M := fun n ↦ (hM₀ n).trans (le_max_left _ _)
  set I : ℕ → Finset ι := fun k ↦ (finite_shell hsep ε k).toFinset
  have hI : ∀ k n, n ∈ I k ↔ ε * 2 ^ k ≤ ‖c n‖ ∧ ‖c n‖ < ε * 2 ^ (k + 1) := fun k n ↦
    (finite_shell hsep ε k).mem_toFinset
  refine summable_of_potential_le hd h hsep hε I hI 0
    (K := 1 + M * 4 ^ (d - 1) * 32 / ε ^ (d - 1)) (fun k _ ξ hξ hξn ↦ ?_) hav
  have hτ : ∀ n ∈ I k, r n ^ (d - 2) ≤ M / (ε * 2 ^ k) := by
    intro n hn
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left ((hI k n).1 hn).1 (pow_nonneg (h.pos n).le _)) (hM n)
  have hfar : ∀ n ∈ I k, ‖ξ - c n‖ < 2 ^ (k + 5) * ε := by
    intro n hn
    have h1 := norm_sub_le ξ (c n)
    have h2 : (2 : ℝ) ^ (k + 5) * ε = 32 * (ε * 2 ^ k) := by
      rw [pow_add]
      ring
    have h3 : ε * 2 ^ (k + 1) = 2 * (ε * 2 ^ k) := by
      rw [pow_succ]
      ring
    have h4 : 0 < ε * 2 ^ k := by positivity
    linarith [((hI k n).1 hn).2]
  refine (potential_le (I k) V (k := d - 1) (m := k + 5) (q := 2) (τ := M / (ε * 2 ^ k)) hV
    (fun n _ ↦ hcV n) hε hs h.pos (fun n _ ↦ le_norm_sub_of_mem_frontier (J := univ)
      (fun n _ ↦ subset_iUnion (fun n ↦ closedBall (c n) (r n)) n) hξ n (mem_univ _))
    (by positivity) hτ hfar ?_).trans ?_
  · obtain ⟨κ, rfl⟩ : ∃ κ, d = κ + 2 := ⟨d - 2, by omega⟩
    rw [show κ + 2 - 1 = κ + 1 by omega, Nat.add_sub_cancel, pow_succ,
      mul_div_cancel_left₀ _ (by positivity)]
  obtain ⟨κ, rfl⟩ : ∃ κ, d = κ + 2 := ⟨d - 2, by omega⟩
  have hsum : ∑ i ∈ Finset.range (k + 5), (2 : ℝ) ^ i ≤ 2 ^ (k + 5) := by
    rw [geom_sum_eq (by norm_num)]
    norm_num
  refine add_le_add_right ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum
    (by positivity)) (by positivity)).trans_eq ?_) 1
  rw [show κ + 2 - 1 = κ + 1 by omega, Nat.add_sub_cancel, pow_add (2 : ℝ) k, pow_succ ε]
  field_simp
  ring

/-- **Remark on p. 228**, second part: if the centres lie on an affine subspace of dimension
`d - 2`, (1.2) may be replaced in Theorem 1 by `rₙ^(d-2) log |cₙ| ≤ M`. -/
theorem theorem1_codim_two (hd : 3 ≤ d) (h : IsBallConfiguration c r) (hsep : IsSeparated c)
    (V : AffineSubspace ℝ (Space d)) (hV : Module.finrank ℝ V.direction ≤ d - 2)
    (hcV : ∀ n, c n ∈ V) (hM : ∃ M, ∀ n, r n ^ (d - 2) * Real.log ‖c n‖ ≤ M)
    (hav : AvoidableFrom (ballUnion c r) 0) : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2) := by
  obtain ⟨ε, hε, hs⟩ := id hsep
  obtain ⟨M₀, hM₀⟩ := hM
  set M := max M₀ 0
  have hM : ∀ n, r n ^ (d - 2) * Real.log ‖c n‖ ≤ M := fun n ↦ (hM₀ n).trans (le_max_left _ _)
  set I : ℕ → Finset ι := fun k ↦ (finite_shell hsep ε k).toFinset
  have hI : ∀ k n, n ∈ I k ↔ ε * 2 ^ k ≤ ‖c n‖ ∧ ‖c n‖ < ε * 2 ^ (k + 1) := fun k n ↦
    (finite_shell hsep ε k).mem_toFinset
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge ((2 * |Real.log ε| + 1) / Real.log 2)
  rw [div_le_iff₀ hlog2] at hk₀
  refine summable_of_potential_le hd h hsep hε I hI k₀
    (K := 1 + 12 * M * 4 ^ (d - 2) / (Real.log 2 * ε ^ (d - 2))) (fun k hk ξ hξ hξn ↦ ?_) hav
  have hkk : 2 * |Real.log ε| + 1 ≤ k * Real.log 2 :=
    hk₀.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hlog2.le)
  have hk1 : (1 : ℝ) ≤ k := by
    refine Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 ?_)
    rintro rfl
    rw [Nat.cast_zero, zero_mul] at hkk
    linarith [abs_nonneg (Real.log ε)]
  have hτ : ∀ n ∈ I k, r n ^ (d - 2) ≤ 2 * M / (k * Real.log 2) := by
    intro n hn
    have hlog : k * Real.log 2 / 2 ≤ Real.log ‖c n‖ := by
      have h1 := Real.log_le_log (by positivity) ((hI k n).1 hn).1
      rw [Real.log_mul hε.ne' (by positivity), Real.log_pow] at h1
      linarith [neg_abs_le (Real.log ε)]
    rw [le_div_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left hlog (pow_nonneg (h.pos n).le (d - 2))
    linarith [hM n]
  have hfar : ∀ n ∈ I k, ‖ξ - c n‖ < 2 ^ (k + 5) * ε := by
    intro n hn
    have h1 := norm_sub_le ξ (c n)
    have h2 : (2 : ℝ) ^ (k + 5) * ε = 32 * (ε * 2 ^ k) := by
      rw [pow_add]
      ring
    have h3 : ε * 2 ^ (k + 1) = 2 * (ε * 2 ^ k) := by
      rw [pow_succ]
      ring
    have h4 : 0 < ε * 2 ^ k := by positivity
    linarith [((hI k n).1 hn).2]
  refine (potential_le (I k) V (k := d - 2) (m := k + 5) (q := 1)
    (τ := 2 * M / (k * Real.log 2)) hV (fun n _ ↦ hcV n) hε hs h.pos
    (fun n _ ↦ le_norm_sub_of_mem_frontier (J := univ)
      (fun n _ ↦ subset_iUnion (fun n ↦ closedBall (c n) (r n)) n) hξ n (mem_univ _))
    (by positivity) hτ hfar (div_self (by positivity))).trans ?_
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_ofNat]
  refine add_le_add_right ?_ 1
  calc 2 * M / (k * Real.log 2) * (4 ^ (d - 2) / ε ^ (d - 2) * (k + 5))
      ≤ 2 * M / (k * Real.log 2) * (4 ^ (d - 2) / ε ^ (d - 2) * (6 * k)) := by
        gcongr
        linarith
    _ = 12 * M * 4 ^ (d - 2) / (Real.log 2 * ε ^ (d - 2)) := by
        field_simp
        ring

/-- **Remark on p. 228**, third part: balls of uniformly bounded radii whose centres are separated
and lie on an affine subspace of dimension `d - 3` are always avoidable. -/
theorem avoidableFrom_codim_three (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hsep : IsSeparated c) (V : AffineSubspace ℝ (Space d))
    (hV : Module.finrank ℝ V.direction ≤ d - 3) (hcV : ∀ n, c n ∈ V) (hM : ∃ M, ∀ n, r n ≤ M) :
    AvoidableFrom (ballUnion c r) 0 := by
  refine proposition1 hd h (h.locallyFinite hsep) ?_
  obtain ⟨ε, hε, hs⟩ := id hsep
  obtain ⟨M₀, hM₀⟩ := hM
  set M := max M₀ 0
  have hM : ∀ n, r n ≤ M := fun n ↦ (hM₀ n).trans (le_max_left _ _)
  have hinv : Summable fun n ↦ 1 / ‖c n‖ ^ (d - 2) := by
    have h0 : ∀ n, 0 ≤ 1 / ‖c n‖ ^ (d - 2) := fun n ↦ by positivity
    have hfin : {n | ‖c n‖ ≤ ε}.Finite := hsep.finite_norm_le ε
    refine summable_of_sum_le (c := ∑ n ∈ hfin.toFinset, 1 / ‖c n‖ ^ (d - 2) +
      4 ^ (d - 3) / ε ^ (d - 2) * 2) h0 fun u ↦ ?_
    classical
    rw [← Finset.sum_filter_add_sum_filter_not u (fun n ↦ ‖c n‖ ≤ ε)]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun n _ _ ↦ h0 n
      exact hfin.mem_toFinset.2 (Finset.mem_filter.1 hn).2
    set w := u.filter fun n ↦ ¬‖c n‖ ≤ ε
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((∑ n ∈ w, ‖c n‖) / ε) (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ hε] at hm
    have key := sum_inv_norm_sub_pow_le (d := d) (x := 0) (c := c) (m := m) w V hV
      (fun n _ ↦ hcV n) hε (fun n _ m _ h ↦ hs n m h)
      (fun n hn ↦ by
        rw [zero_sub, norm_neg]
        exact (not_le.1 (Finset.mem_filter.1 hn).2).le)
      (fun n hn ↦ by
        rw [zero_sub, norm_neg]
        exact (Finset.single_le_sum (f := fun n ↦ ‖c n‖) (fun _ _ ↦ norm_nonneg _) hn).trans_lt hm)
    simp only [zero_sub, norm_neg] at key
    refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) (sum_geometric_two_le m)
    rw [pow_mul', pow_mul', ← div_pow, show d - 2 = d - 3 + 1 by omega, pow_succ,
      div_mul_cancel_left₀ (by positivity), one_div]
  refine (hinv.mul_left (M ^ (d - 2))).of_nonneg_of_le
    (fun n ↦ pow_nonneg (div_nonneg (h.pos n).le (norm_nonneg _)) _) fun n ↦ ?_
  rw [div_pow, mul_one_div]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (h.pos n).le (hM n) _) (by positivity)

/-- **The string of beads** (p. 228): put a closed ball of radius `rₙ ≤ M / log n` at the point
`(n, 0, 0)` of `ℝ³`, for `n ≥ 2` (here `n + 2`, `n ≥ 0`), the balls being disjoint. The balls are
avoidable if and only if `∑ rₙ / n < ∞`. -/
theorem beads_avoidableFrom_iff {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hdisj : ∀ n m : ℕ, n ≠ m →
      Disjoint (closedBall (EuclideanSpace.single (0 : Fin 3) (n + 2 : ℝ)) (r n))
        (closedBall (EuclideanSpace.single (0 : Fin 3) (m + 2 : ℝ)) (r m)))
    (hM : ∃ M, ∀ n : ℕ, r n ≤ M / Real.log (n + 2)) :
    AvoidableFrom (ballUnion (fun n : ℕ ↦ EuclideanSpace.single (0 : Fin 3) (n + 2 : ℝ)) r) 0 ↔
      Summable fun n : ℕ ↦ r n / (n + 2) := by
  set c : ℕ → Space 3 := fun n ↦ EuclideanSpace.single (0 : Fin 3) (n + 2 : ℝ) with hcdef
  have hnorm : ∀ n, ‖c n‖ = n + 2 := fun n ↦ by
    rw [hcdef, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hdist : ∀ n m, dist (c n) (c m) = |(n : ℝ) - m| := fun n m ↦ by
    rw [hcdef, PiLp.dist_single_same, Real.dist_eq, add_sub_add_right_eq_sub]
  have hsep : IsSeparated c := by
    refine ⟨1 / 2, by norm_num, fun n m hnm ↦ ?_⟩
    have : (1 : ℤ) ≤ |(n : ℤ) - m| := Int.one_le_abs (by omega)
    rw [hdist]
    calc (2 : ℝ) * (1 / 2) = ((1 : ℤ) : ℝ) := by norm_num
      _ ≤ ((|(n : ℤ) - m| : ℤ) : ℝ) := Int.cast_le.2 this
      _ = |(n : ℝ) - m| := by push_cast; rfl
  have hlt : ∀ n, r n < n + 2 := fun n ↦ by
    have h1 := hdisj n (n + 1) (by omega)
    rw [disjoint_closedBall_closedBall_iff (hr _).le (hr _).le] at h1
    have h2 : dist (c n) (c (n + 1)) = 1 := by
      rw [hdist]
      norm_num
    change r n + r (n + 1) < dist (c n) (c (n + 1)) at h1
    linarith [hr (n + 1), n.cast_nonneg (α := ℝ)]
  have h : IsBallConfiguration c r := by
    refine ⟨hr, hdisj, fun n hn ↦ ?_⟩
    rw [mem_closedBall, dist_zero_left, hnorm] at hn
    exact (hlt n).not_ge hn
  have hf : (fun n ↦ (r n / ‖c n‖) ^ (3 - 2)) = fun n : ℕ ↦ r n / (n + 2) := by
    funext n
    rw [hnorm, show 3 - 2 = 1 from rfl, pow_one]
  rw [← hf]
  refine ⟨fun hav ↦ ?_, proposition1 le_rfl h (h.locallyFinite hsep)⟩
  obtain ⟨M, hM⟩ := hM
  refine theorem1_codim_two le_rfl h hsep
    (ℝ ∙ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).toAffineSubspace ?_ (fun n ↦ ?_)
    ⟨M, fun n ↦ ?_⟩ hav
  · rw [Submodule.toAffineSubspace_direction, finrank_span_singleton]
    exact fun h ↦ by simpa using congrArg (fun v : Space 3 ↦ v 0) h
  · refine Submodule.mem_span_singleton.2 ⟨n + 2, ?_⟩
    ext i
    simp [hcdef, PiLp.single_apply]
  · have hlog : 0 < Real.log (n + 2) :=
      Real.log_pos (by linarith [n.cast_nonneg (α := ℝ)])
    rw [hnorm, show 3 - 2 = 1 from rfl, pow_one, ← le_div_iff₀ hlog]
    exact hM n

end UB
