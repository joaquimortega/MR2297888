/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Defs

/-!
# Balls at lattice points

Auxiliary results for `UnavoidableBalls.Examples`: configurations of small balls centred at points
of the lattice `ℤᵈ`, clusters indexed by a sigma type, and cubes of lattice points.
-/

@[expose] public noncomputable section

open Filter Metric Set
open scoped Topology

namespace UB

variable {d : ℕ}

/-! ### Lattice points -/

/-- The point of `ℝᵈ` with integer coordinates `z`. -/
def lat (z : Fin d → ℤ) : Space d := WithLp.toLp 2 fun i ↦ (z i : ℝ)

/-- The coordinates of a lattice point. -/
lemma lat_apply (z : Fin d → ℤ) (i : Fin d) : lat z i = z i := rfl

/-- The Euclidean norm is at most the sum of the absolute values of the coordinates. -/
lemma norm_le_sum_abs (x : Space d) : ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

/-- A coordinate of a lattice point is at most its norm. -/
lemma abs_le_norm_lat (z : Fin d → ℤ) (i : Fin d) : |(z i : ℝ)| ≤ ‖lat z‖ :=
  PiLp.norm_apply_le (lat z) i

/-- Distinct lattice points are at distance at least `1`. -/
lemma one_le_dist_lat {z w : Fin d → ℤ} (h : z ≠ w) : 1 ≤ dist (lat z) (lat w) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h1 : (1 : ℝ) ≤ |(z i : ℝ) - w i| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi)
  rw [dist_eq_norm]
  exact h1.trans (PiLp.norm_apply_le (lat z - lat w) i)

/-- Balls of radius at most `1/4` centred at distinct lattice points other than the origin. -/
lemma lattice_config {ι : Type*} {z : ι → Fin d → ℤ} (hz : Function.Injective z)
    {r : ι → ℝ} (hr : ∀ n, 0 < r n) (hr4 : ∀ n, r n ≤ 1 / 4) (h1 : ∀ n, 1 ≤ ‖lat (z n)‖) :
    IsBallConfiguration (fun n ↦ lat (z n)) r ∧ IsSeparated (fun n ↦ lat (z n)) := by
  refine ⟨⟨hr, fun n m hnm ↦ ?_, fun n h ↦ ?_⟩, 1 / 2, by norm_num, fun n m hnm ↦ ?_⟩
  · refine closedBall_disjoint_closedBall ?_
    linarith [hr4 n, hr4 m, one_le_dist_lat (hz.ne hnm)]
  · rw [mem_closedBall, dist_zero_left] at h
    linarith [hr4 n, h1 n]
  · linarith [one_le_dist_lat (hz.ne hnm)]

/-- `∑ |z|^(-s)` converges over the lattice `ℤᵈ` for `s > d`. -/
lemma summable_norm_lat_rpow {s : ℝ} (hs : (d : ℝ) < s) :
    Summable fun z : Fin d → ℤ ↦ ‖lat z‖ ^ (-s) := by
  set b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis with hb
  set Λ : Submodule ℤ (Space d) := Submodule.span ℤ (range b)
  have hmem : ∀ z : Fin d → ℤ, lat z ∈ Λ := fun z ↦ by
    have h : lat z = ∑ i, z i • b i := by
      conv_lhs => rw [← b.sum_repr (lat z)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hb, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, lat_apply,
        Int.cast_smul_eq_zsmul]
    rw [h]
    exact sum_mem fun i _ ↦ zsmul_mem (Submodule.subset_span (mem_range_self i)) _
  have hrank : Module.finrank ℤ Λ = d := by
    rw [ZLattice.rank ℝ Λ, finrank_euclideanSpace_fin]
  have h := ZLattice.summable_norm_rpow Λ (-s) (by rw [hrank]; exact neg_lt_neg hs)
  refine h.comp_injective (i := fun z ↦ (⟨lat z, hmem z⟩ : Λ)) fun z w hzw ↦ funext fun i ↦ ?_
  have := congrArg (fun x : Λ ↦ (x : Space d) i) hzw
  exact Int.cast_injective this

/-! ### Clusters -/

/-- If the cluster `j` contributes at least `u j` to the sum and `∑ u j` diverges, so does `∑ g`. -/
lemma not_summable_sigma {κ : ℕ → Type*} [∀ j, Fintype (κ j)] {g : (Σ j, κ j) → ℝ}
    (hg : ∀ n, 0 ≤ g n) {u : ℕ → ℝ} (hu0 : ∀ j, 0 ≤ u j) (hu : ¬ Summable u)
    (h : ∀ j, u j ≤ ∑ i, g ⟨j, i⟩) : ¬ Summable g := by
  intro hs
  have h2 := ((summable_sigma_of_nonneg hg).1 hs).2
  simp only [tsum_fintype] at h2
  exact hu (h2.of_nonneg_of_le hu0 h)

/-- Reindexing does not change the union of the balls. -/
lemma ballUnion_comp_equiv {ι ι' : Type*} (e : ι' ≃ ι) (c : ι → Space d) (r : ι → ℝ) :
    ballUnion (c ∘ e) (r ∘ e) = ballUnion c r :=
  e.surjective.iUnion_comp fun n ↦ closedBall (c n) (r n)

/-- A reindexed configuration of balls is a configuration of balls. -/
lemma IsBallConfiguration.comp_equiv {ι ι' : Type*} {c : ι → Space d} {r : ι → ℝ}
    (h : IsBallConfiguration c r) (e : ι' ≃ ι) : IsBallConfiguration (c ∘ e) (r ∘ e) :=
  ⟨fun _ ↦ h.pos _, fun _ _ hnm ↦ h.disjoint _ _ (e.injective.ne hnm), fun _ ↦ h.zero_notMem _⟩

/-- Reindexed separated centres are separated. -/
lemma IsSeparated.comp_equiv {ι ι' : Type*} {c : ι → Space d} (h : IsSeparated c)
    (e : ι' ≃ ι) : IsSeparated (c ∘ e) := by
  obtain ⟨ε, hε, hsep⟩ := h
  exact ⟨ε, hε, fun _ _ hnm ↦ hsep _ _ (e.injective.ne hnm)⟩

/-- A sequence of nonempty finite clusters can be indexed by `ℕ`. -/
lemma nonempty_nat_equiv_sigma {κ : ℕ → Type*} [∀ j, Finite (κ j)]
    (h : ∀ j, Nonempty (κ j)) : Nonempty (ℕ ≃ Σ j, κ j) := by
  have : Infinite (Σ j, κ j) :=
    Infinite.of_injective (fun j ↦ ⟨j, (h j).some⟩) fun _ _ h ↦ congrArg Sigma.fst h
  exact nonempty_equiv_of_countable

/-! ### The cube clusters -/

/-- The sizes of the clusters of Theorem 3: positive, nondecreasing, and large. -/
lemma exists_cluster_sizes {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0))
    (hunb : ¬ BddAbove (f '' Ici 0)) {Q : ℕ → ℕ} (hQ0 : ∀ j, 0 < Q j) :
    ∃ N : ℕ → ℕ, (∀ j, 0 < N j) ∧ Monotone N ∧ (∀ j, (8 * Q j) ^ (d - 2) ≤ N j) ∧
      ∀ j, 4 * 2 ^ (d - 2) * (Q j : ℝ) ^ d ≤ f (Q j * N j : ℕ) := by
  have hex : ∀ j, ∃ M : ℕ, ∀ n, M ≤ n → (8 * Q j) ^ (d - 2) ≤ n ∧
      4 * 2 ^ (d - 2) * (Q j : ℝ) ^ d ≤ f (Q j * n : ℕ) := by
    intro j
    obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := not_bddAbove_iff.1 hunb (4 * 2 ^ (d - 2) * (Q j : ℝ) ^ d)
    refine ⟨max ⌈t⌉₊ ((8 * Q j) ^ (d - 2)), fun n hn ↦
      ⟨(le_max_right _ _).trans hn, hlt.le.trans (hf ht (Nat.cast_nonneg (α := ℝ) _) ?_)⟩⟩
    exact (Nat.le_ceil t).trans (Nat.cast_le.2 (((le_max_left _ _).trans hn).trans
      (Nat.le_mul_of_pos_left _ (hQ0 j))))
  choose M hM using hex
  set N : ℕ → ℕ := fun j ↦ ∑ i ∈ Finset.range (j + 1), (M i + 1)
  have hNM : ∀ j, M j + 1 ≤ N j := fun j ↦
    Finset.single_le_sum (f := fun i ↦ M i + 1) (fun _ _ ↦ Nat.zero_le _)
      (Finset.self_mem_range_succ j)
  have hN0 : ∀ j, 0 < N j := fun j ↦ (Nat.succ_pos _).trans_le (hNM j)
  have hNmono : Monotone N := fun j j' h ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))
  have hN1 : ∀ j, (8 * Q j) ^ (d - 2) ≤ N j := fun j ↦ (hM j _ (Nat.le_of_succ_le (hNM j))).1
  have hN2 : ∀ j, 4 * 2 ^ (d - 2) * (Q j : ℝ) ^ d ≤ f (Q j * N j : ℕ) := fun j ↦
    (hM j _ (Nat.le_of_succ_le (hNM j))).2
  exact ⟨N, hN0, hNmono, hN1, hN2⟩

/-- The number of points of a cube of side `N`, in the form `N^(d-2) N²`. -/
lemma card_cube (hd : 2 ≤ d) (N : ℕ) :
    (Fintype.card (Fin d → Fin N) : ℝ) = (N : ℝ) ^ (d - 2) * N ^ 2 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, ← pow_add,
    Nat.sub_add_cancel hd]

/-- The lower bound for the potential of a cube of `Nᵈ` lattice points, near one of its points. -/
lemma cube_lower_bound (hd : 3 ≤ d) {N : ℕ} (hN : 0 < N) (a : Fin d → ℤ)
    (w : Fin d → Fin N) {x : Space d}
    (hx : dist x (lat fun i ↦ (w i : ℕ) + a i) ≤ 1 / 4)
    (hne : ∀ w' : Fin d → Fin N, x ≠ lat fun i ↦ (w' i : ℕ) + a i) :
    (N : ℝ) ^ 2 / (2 * d) ^ (d - 2) ≤
      ∑ w' : Fin d → Fin N, 1 / ‖x - lat fun i ↦ (w' i : ℕ) + a i‖ ^ (d - 2) := by
  set c : (Fin d → Fin N) → Space d := fun w ↦ lat fun i ↦ (w i : ℕ) + a i with hc
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hdist : ∀ w', ‖x - c w'‖ ≤ 2 * d * N := by
    intro w'
    have h2 : dist (c w) (c w') ≤ d * N := by
      rw [dist_eq_norm]
      refine (norm_le_sum_abs _).trans ((Finset.sum_le_card_nsmul _ _ (N : ℝ)
        fun i _ ↦ ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      have h3 : ((w i : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (w i).isLt.le
      have h4 : ((w' i : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (w' i).isLt.le
      simp only [hc, PiLp.sub_apply, lat_apply]
      push_cast
      rw [add_sub_add_right_eq_sub]
      exact abs_sub_le_of_nonneg_of_le (Nat.cast_nonneg _) h3 (Nat.cast_nonneg _) h4
    have h6 : (1 : ℝ) ≤ d * N :=
      one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (by omega)) hN1
    rw [← dist_eq_norm]
    linarith [dist_triangle x (c w) (c w')]
  have hterm : ∀ w', 1 / (2 * d * N : ℝ) ^ (d - 2) ≤ 1 / ‖x - c w'‖ ^ (d - 2) := by
    intro w'
    refine one_div_le_one_div_of_le (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hne w'))) _) ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (hdist w') _
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun w' _ ↦ hterm w')
  have : (N : ℝ) ≠ 0 := by positivity
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube (by omega),
    mul_pow (2 * (d : ℝ))]
  field_simp

/-! ### Balls at the lattice points far from the origin -/

/-- The lattice points at distance at least `m₀` from the origin. -/
abbrev Far (d : ℕ) (m₀ : ℝ) : Type := {z : Fin d → ℤ // m₀ ≤ ‖lat z‖}

/-- The lattice points contain disjoint cubes of side `2^k`, `k ≥ K`, far from the origin, and the
sum of `|z|^(-d)` over each of them is bounded below. -/
lemma exists_far_cubes (hd : 3 ≤ d) (m₀ : ℝ) :
    ∃ e : (Σ k : ℕ, Fin d → Fin (2 ^ k)) → Far d m₀, Function.Injective e ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ k, δ ≤ ∑ w, 1 / ‖lat (e ⟨k, w⟩).val‖ ^ d := by
  set i0 : Fin d := ⟨0, by omega⟩
  set K : ℕ := ⌈m₀⌉₊
  obtain ⟨z, hz⟩ : ∃ z : (Σ k : ℕ, Fin d → Fin (2 ^ k)) → Fin d → ℤ,
      ∀ n i, z n i = ((2 ^ (n.1 + K) + (n.2 i : ℕ) : ℕ) : ℤ) := ⟨_, fun _ _ ↦ rfl⟩
  have hlt : ∀ (n : Σ k : ℕ, Fin d → Fin (2 ^ k)) i,
      2 ^ (n.1 + K) + (n.2 i : ℕ) < 2 ^ (n.1 + K + 1) := by
    intro n i
    have h1 : (n.2 i : ℕ) < 2 ^ (n.1 + K) :=
      (n.2 i).isLt.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _))
    rw [pow_succ]
    omega
  have hlow : ∀ n, ((2 ^ (n.1 + K) : ℕ) : ℝ) ≤ ‖lat (z n)‖ := fun n ↦ by
    refine le_trans ?_ (abs_le_norm_lat (z n) i0)
    simp only [hz, Int.cast_natCast, Nat.abs_cast]
    exact Nat.cast_le.2 (Nat.le_add_right _ _)
  have hfar : ∀ n, m₀ ≤ ‖lat (z n)‖ := fun n ↦ by
    refine (Nat.le_ceil m₀).trans (le_trans (Nat.cast_le.2 ?_) (hlow n))
    exact (Nat.le_add_left K n.1).trans Nat.lt_two_pow_self.le
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  refine ⟨fun n ↦ ⟨z n, hfar n⟩, ?_, 1 / ((d : ℝ) * 2 ^ (K + 1)) ^ d,
    one_div_pos.2 (pow_pos (mul_pos hd0 (pow_pos two_pos _)) _), fun k ↦ ?_⟩
  · rintro ⟨k, w⟩ ⟨k', w'⟩ h
    have h' : ∀ i, 2 ^ (k + K) + (w i : ℕ) = 2 ^ (k' + K) + (w' i : ℕ) := fun i ↦ by
      have := congrFun (congrArg Subtype.val h) i
      simp only [hz] at this
      exact_mod_cast this
    have hkk : k = k' := by
      have hmono : ∀ a b : ℕ, a < b → 2 ^ (a + K + 1) ≤ 2 ^ (b + K) := fun a b hab ↦
        Nat.pow_le_pow_right two_pos (by omega)
      rcases lt_trichotomy k k' with hk | hk | hk
      · have := hlt ⟨k, w⟩ i0
        have := hmono k k' hk
        have := h' i0
        dsimp only at *
        omega
      · exact hk
      · have := hlt ⟨k', w'⟩ i0
        have := hmono k' k hk
        have := h' i0
        dsimp only at *
        omega
    subst hkk
    have : w = w' := funext fun i ↦ Fin.ext (Nat.add_left_cancel (h' i))
    rw [this]
  have hterm : ∀ w : Fin d → Fin (2 ^ k),
      1 / ((d : ℝ) * 2 ^ (k + K + 1)) ^ d ≤ 1 / ‖lat (z ⟨k, w⟩)‖ ^ d := by
    intro w
    have h0 : 0 < ‖lat (z ⟨k, w⟩)‖ :=
      lt_of_lt_of_le (Nat.cast_pos.2 (pow_pos two_pos _)) (hlow ⟨k, w⟩)
    refine one_div_le_one_div_of_le (pow_pos h0 _) (pow_le_pow_left₀ h0.le ?_ _)
    refine (norm_le_sum_abs _).trans ((Finset.sum_le_card_nsmul _ _ ((2 : ℝ) ^ (k + K + 1))
      fun i _ ↦ ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    rw [lat_apply]
    simp only [hz, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast (hlt ⟨k, w⟩ i).le
  refine le_trans ?_ (Finset.sum_le_sum fun w _ ↦ hterm w)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div, div_le_div_iff₀ (pow_pos (by positivity) _)
    (pow_pos (by positivity) _), one_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) (le_of_eq ?_) _
  rw [add_assoc, pow_add]
  ring

end UB
