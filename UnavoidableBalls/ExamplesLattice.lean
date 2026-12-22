/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Defs
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Balls at lattice points

Auxiliary results for `UnavoidableBalls.Examples`: configurations of small balls centred at points
of the lattice `ℤᵈ`, clusters indexed by a sigma type, and cubes of lattice points.

## Main definitions

* `UB.latticePoint z`: the point of `ℝᵈ` with integer coordinates `z`.
* `UB.cubePoint i₀ m w`: the coordinates of the point `w` of a cube of `Nᵈ` lattice points, whose
  corner is at distance `m` from the origin on the coordinate axis `i₀`.
* `UB.FarLattice d m₀`: the lattice points at distance at least `m₀` from the origin.

## Implementation notes

Points of the lattice are functions `Fin d → ℤ`, and the clusters are indexed by a sigma type
`Σ j, κ j`; the theorems reindex by `ℕ` at the end. The cubes of Theorem 3 also give the divergence
of `∑ |z|^(-d)` over the lattice (`UB.not_summable_one_div_norm_farLattice_pow`).
-/

@[expose] public noncomputable section

open Filter Metric Set
open scoped Topology

namespace UB

variable {d : ℕ}

/-! ### Lattice points -/

/-- The point of `ℝᵈ` with integer coordinates `z`. -/
def latticePoint (z : Fin d → ℤ) : Space d := WithLp.toLp 2 fun i ↦ (z i : ℝ)

/-- The coordinates of a lattice point. -/
lemma latticePoint_apply (z : Fin d → ℤ) (i : Fin d) : latticePoint z i = z i := rfl

/-- A coordinate of a lattice point is at most its norm. -/
lemma abs_le_norm_latticePoint (z : Fin d → ℤ) (i : Fin d) : |(z i : ℝ)| ≤ ‖latticePoint z‖ :=
  PiLp.norm_apply_le (latticePoint z) i

/-- Distinct lattice points are at distance at least `1`. -/
lemma one_le_dist_latticePoint {z w : Fin d → ℤ} (h : z ≠ w) :
    1 ≤ dist (latticePoint z) (latticePoint w) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h1 : (1 : ℝ) ≤ |(z i : ℝ) - w i| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi)
  rw [dist_eq_norm]
  exact h1.trans (PiLp.norm_apply_le (latticePoint z - latticePoint w) i)

/-- Balls of radius at most `1/4` centred at distinct lattice points other than the origin form a
configuration of balls. -/
lemma isBallConfiguration_latticePoint {ι : Type*} {z : ι → Fin d → ℤ}
    (hz : Function.Injective z) {r : ι → ℝ} (hr : ∀ n, 0 < r n) (hr4 : ∀ n, r n ≤ 1 / 4)
    (h1 : ∀ n, 1 ≤ ‖latticePoint (z n)‖) :
    IsBallConfiguration (fun n ↦ latticePoint (z n)) r := by
  refine ⟨hr, fun n m hnm ↦ closedBall_disjoint_closedBall ?_, fun n h ↦ ?_⟩
  · linarith [hr4 n, hr4 m, one_le_dist_latticePoint (hz.ne hnm)]
  · rw [mem_closedBall, dist_zero_left] at h
    linarith [hr4 n, h1 n]

/-- Distinct lattice points are separated. -/
lemma isSeparated_latticePoint {ι : Type*} {z : ι → Fin d → ℤ} (hz : Function.Injective z) :
    IsSeparated (fun n ↦ latticePoint (z n)) :=
  ⟨1 / 2, by norm_num, fun n m hnm ↦ by linarith [one_le_dist_latticePoint (hz.ne hnm)]⟩

/-- `∑ |z|^(-s)` converges over the lattice `ℤᵈ` for `s > d`. -/
lemma summable_norm_latticePoint_rpow {s : ℝ} (hs : (d : ℝ) < s) :
    Summable fun z : Fin d → ℤ ↦ ‖latticePoint z‖ ^ (-s) := by
  set b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis with hb
  set Λ : Submodule ℤ (Space d) := Submodule.span ℤ (range b)
  have hmem : ∀ z : Fin d → ℤ, latticePoint z ∈ Λ := fun z ↦ by
    have h : latticePoint z = ∑ i, z i • b i := by
      conv_lhs => rw [← b.sum_repr (latticePoint z)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hb, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        latticePoint_apply, Int.cast_smul_eq_zsmul]
    rw [h]
    exact sum_mem fun i _ ↦ zsmul_mem (Submodule.subset_span (mem_range_self i)) _
  have hrank : Module.finrank ℤ Λ = d := by
    rw [ZLattice.rank ℝ Λ, finrank_euclideanSpace_fin]
  have h := ZLattice.summable_norm_rpow Λ (-s) (by rw [hrank]; exact neg_lt_neg hs)
  refine h.comp_injective (i := fun z ↦ (⟨latticePoint z, hmem z⟩ : Λ))
    fun z w hzw ↦ funext fun i ↦ ?_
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

/-- If the integer intervals `[mⱼ, mⱼ + wⱼ)` are consecutive, a number determines the interval in
which it lies. -/
lemma eq_of_add_eq_add_of_lt {m w : ℕ → ℕ} (h : ∀ j j', j < j' → m j + w j ≤ m j') {j j' a a' : ℕ}
    (ha : a < w j) (ha' : a' < w j') (he : m j + a = m j' + a') : j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hlt
  · have := h j j' hlt
    omega
  · exact heq
  · have := h j' j hlt
    omega

/-- The coordinates of a point of the cube of `Nᵈ` lattice points whose corner is at distance `m`
from the origin on the coordinate axis `i₀`. -/
def cubePoint (i₀ : Fin d) (m : ℕ) {N : ℕ} (w : Fin d → Fin N) : Fin d → ℤ :=
  fun i ↦ (w i : ℕ) + if i = i₀ then (m : ℤ) else 0

/-- The coordinate `i₀` of a point of the cube. -/
lemma cubePoint_self (i₀ : Fin d) (m : ℕ) {N : ℕ} (w : Fin d → Fin N) :
    cubePoint i₀ m w i₀ = (m + (w i₀ : ℕ) : ℕ) := by
  rw [cubePoint, ite_eq_left rfl, Nat.cast_add, add_comm]

/-- The points of the consecutive cubes of sides `N j` with corners at distances `m j` are
distinct. -/
lemma cubePoint_injective (i₀ : Fin d) {m N : ℕ → ℕ} (h : ∀ j j', j < j' → m j + N j ≤ m j') :
    Function.Injective fun n : Σ j, Fin d → Fin (N j) ↦ cubePoint i₀ (m n.1) n.2 := by
  rintro ⟨j, w⟩ ⟨j', w'⟩ he
  have h0 : m j + (w i₀ : ℕ) = m j' + (w' i₀ : ℕ) := by
    have := congrFun he i₀
    simp only [cubePoint_self] at this
    exact_mod_cast this
  obtain rfl := eq_of_add_eq_add_of_lt h (w i₀).isLt (w' i₀).isLt h0
  have : w = w' := funext fun i ↦ by
    have := congrFun he i
    simp only [cubePoint, add_left_inj] at this
    exact Fin.val_injective (by exact_mod_cast this)
  rw [this]

/-- The points of the cube are at distance at least `m` from the origin. -/
lemma le_norm_cubePoint (i₀ : Fin d) (m : ℕ) {N : ℕ} (w : Fin d → Fin N) :
    (m : ℝ) ≤ ‖latticePoint (cubePoint i₀ m w)‖ := by
  refine le_trans ?_ (abs_le_norm_latticePoint _ i₀)
  rw [cubePoint_self, Int.cast_natCast, Nat.abs_cast]
  exact Nat.cast_le.2 (Nat.le_add_right _ _)

/-- The points of the cube are at distance at most `2m` from the origin, if `d N ≤ m`. -/
lemma norm_cubePoint_le (i₀ : Fin d) {m N : ℕ} (hN : d * N ≤ m) (w : Fin d → Fin N) :
    ‖latticePoint (cubePoint i₀ m w)‖ ≤ 2 * m := by
  have hle : ∀ i, |latticePoint (cubePoint i₀ m w) i| ≤ N + if i = i₀ then (m : ℝ) else 0 := by
    intro i
    have h1 : ((w i : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (w i).isLt.le
    rw [latticePoint_apply, cubePoint]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact add_le_add h1 le_rfl
  refine (PiLp.norm_le_sum_norm _).trans ((Finset.sum_le_sum fun i _ ↦ hle i).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, two_mul, ite_eq_left (Finset.mem_univ _)]
  exact add_le_add (by exact_mod_cast hN) le_rfl

/-- The number of points of a cube of side `N`, in the form `N^(d-2) N²`. -/
lemma natCast_card_cube (hd : 2 ≤ d) (N : ℕ) :
    (Fintype.card (Fin d → Fin N) : ℝ) = (N : ℝ) ^ (d - 2) * N ^ 2 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, ← pow_add,
    Nat.sub_add_cancel hd]

/-- The lower bound for the potential of a cube of `Nᵈ` lattice points, near one of its points. -/
lemma le_sum_one_div_norm_sub_cubePoint (hd : 3 ≤ d) (i₀ : Fin d) (m : ℕ) {N : ℕ} (hN : 0 < N)
    (w : Fin d → Fin N) {x : Space d} (hx : dist x (latticePoint (cubePoint i₀ m w)) ≤ 1 / 4)
    (hne : ∀ w' : Fin d → Fin N, x ≠ latticePoint (cubePoint i₀ m w')) :
    (N : ℝ) ^ 2 / (2 * d) ^ (d - 2) ≤
      ∑ w' : Fin d → Fin N, 1 / ‖x - latticePoint (cubePoint i₀ m w')‖ ^ (d - 2) := by
  set c : (Fin d → Fin N) → Space d := fun w ↦ latticePoint (cubePoint i₀ m w) with hc
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hdist : ∀ w', ‖x - c w'‖ ≤ 2 * d * N := by
    intro w'
    have h2 : dist (c w) (c w') ≤ d * N := by
      rw [dist_eq_norm]
      refine (PiLp.norm_le_sum_norm _).trans ((Finset.sum_le_card_nsmul _ _ (N : ℝ)
        fun i _ ↦ ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      have h3 : ((w i : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (w i).isLt.le
      have h4 : ((w' i : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (w' i).isLt.le
      simp only [hc, PiLp.sub_apply, latticePoint_apply, cubePoint, Int.cast_add]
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
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, natCast_card_cube (by omega),
    mul_pow (2 * (d : ℝ))]
  field_simp

/-! ### The lattice points far from the origin -/

/-- The lattice points at distance at least `m₀` from the origin. -/
abbrev FarLattice (d : ℕ) (m₀ : ℝ) : Type := {z : Fin d → ℤ // m₀ ≤ ‖latticePoint z‖}

/-- `∑ |z|^(-d)` diverges over the lattice points far from the origin. -/
lemma not_summable_one_div_norm_farLattice_pow (hd : d ≠ 0) (m₀ : ℝ) :
    ¬ Summable fun z : FarLattice d m₀ ↦ 1 / ‖latticePoint z.val‖ ^ d := by
  -- the cubes of side `2ᵏ` with corners at distance `d K 2ᵏ`
  set i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  set K : ℕ := ⌈m₀⌉₊ + 1
  have hK : 1 ≤ K := Nat.le_add_left _ _
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd
  set m : ℕ → ℕ := fun k ↦ d * K * 2 ^ k with hm
  have hstep : ∀ k k', k < k' → m k + 2 ^ k ≤ m k' := by
    intro k k' hk
    have h1 : m k * 2 ≤ m k' := by
      simp only [hm, mul_assoc, ← pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hk))
    have h2 : 2 ^ k ≤ m k := Nat.le_mul_of_pos_left _ (Nat.mul_pos hd1 hK)
    omega
  have hfar : ∀ n : Σ k, Fin d → Fin (2 ^ k),
      m₀ ≤ ‖latticePoint (cubePoint i₀ (m n.1) n.2)‖ := by
    refine fun n ↦ (Nat.le_ceil m₀).trans (le_trans (Nat.cast_le.2 ?_) (le_norm_cubePoint _ _ _))
    calc ⌈m₀⌉₊ ≤ 1 * K * 1 := by omega
      _ ≤ d * K * 2 ^ n.1 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hd1) (Nat.one_le_pow _ _ two_pos)
  intro hs
  refine not_summable_sigma (κ := fun k ↦ Fin d → Fin (2 ^ k))
    (g := fun n ↦ 1 / ‖latticePoint (cubePoint i₀ (m n.1) n.2)‖ ^ d) (fun n ↦ by positivity)
    (u := fun _ ↦ 1 / (2 * d * K : ℝ) ^ d) (fun _ ↦ by positivity)
    (by simp [summable_const_iff]) (fun k ↦ ?_)
    (hs.comp_injective (i := fun n ↦ (⟨_, hfar n⟩ : FarLattice d m₀))
      fun a b h ↦ cubePoint_injective i₀ hstep (congrArg Subtype.val h))
  have hmk : (0 : ℝ) < m k := Nat.cast_pos.2 (Nat.mul_pos (Nat.mul_pos hd1 hK) (by positivity))
  have hterm : ∀ w : Fin d → Fin (2 ^ k),
      1 / (2 * m k : ℝ) ^ d ≤ 1 / ‖latticePoint (cubePoint i₀ (m k) w)‖ ^ d := by
    intro w
    refine one_div_le_one_div_of_le (pow_pos (hmk.trans_le (le_norm_cubePoint _ _ _)) _)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_cubePoint_le _ ?_ w) _)
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hK)
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun w _ ↦ hterm w)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, hm]
  push_cast
  rw [← mul_assoc, ← mul_assoc, mul_pow _ (2 ^ k : ℝ)]
  field_simp

/-- There are infinitely many lattice points far from the origin. -/
lemma infinite_farLattice (hd : d ≠ 0) (m₀ : ℝ) : Infinite (FarLattice d m₀) :=
  not_finite_iff_infinite.1 fun _ ↦
    not_summable_one_div_norm_farLattice_pow hd m₀ Summable.of_finite

end UB
