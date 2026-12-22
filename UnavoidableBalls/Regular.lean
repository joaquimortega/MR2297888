/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Summable
public import UnavoidableBalls.Annuli

/-!
# Regularly located balls: Theorem 2, Lemma 2 and the Remark on p. 231

The general case of `ψ`-regularly located balls is proved first, from Proposition 1 and the
criterion of `UnavoidableBalls.Annuli`. Theorem 2 is the case `ψ = 1`, and Lemma 2 is a consequence
of Theorem 2; in the paper Theorem 2 is deduced from Theorem 1 and Lemma 2.

## Implementation notes

* The integral is compared with the dyadic series
  `∑ φ(2^(k+1))^(d-2) 4ᵏ / ψ(2ᵏ)^d` through lower integrals over the dyadic intervals.
* The constant of `psi_comparable` is replaced once by a constant `C ≥ 1` that also works on closed
  dyadic intervals (`exists_psi_le_mul`).
* In the divergence half the constant `η`, which separates the indices `k` with `ψ(2ᵏ) ≤ η 2ᵏ`
  from the rest, is used after reducing to `δ ≤ 1`.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r : ι → ℝ} {φ ψ : ℝ → ℝ}

/-- `2^(kd) = 2^(k(d-2)) 4ᵏ`. -/
private lemma pow_split (k : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    ((2 : ℝ) ^ k) ^ d = (2 ^ k) ^ (d - 2) * 4 ^ k := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.add_sub_cancel, pow_add, pow_right_comm (2 : ℝ) k 2]
  norm_num

/-- The comparability of `ψ` in the definition of `ψ`-regularly located balls, on closed dyadic
intervals `[x, 2x]` and with a constant `C ≥ 1`. -/
private lemma exists_psi_le_mul (hψ : ∀ t, 0 < t → 0 < ψ t)
    (hψC : ∃ C, ∀ y x, 0 < y → y < x → x < 2 * y → ψ y ≤ C * ψ x ∧ ψ x ≤ C * ψ y) :
    ∃ C, 1 ≤ C ∧ ∀ x t, 0 < x → x ≤ t → t ≤ 2 * x → ψ x ≤ C * ψ t ∧ ψ t ≤ C * ψ x := by
  obtain ⟨C₀, hC₀⟩ := hψC
  set C := max C₀ 1
  have hC : 1 ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hcomp : ∀ y x, 0 < y → y < x → x < 2 * y → ψ y ≤ C * ψ x ∧ ψ x ≤ C * ψ y := by
    intro y x hy hyx hx
    obtain ⟨h1, h2⟩ := hC₀ y x hy hyx hx
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hψ x (hy.trans hyx)).le),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hψ y hy).le)⟩
  have hC2 : C ≤ C ^ 2 := le_self_pow₀ hC two_ne_zero
  refine ⟨C ^ 2, one_le_pow₀ hC, fun x t hx hxt ht ↦ ?_⟩
  rcases hxt.eq_or_lt with rfl | hxt'
  · have := le_mul_of_one_le_left (hψ x hx).le (one_le_pow₀ (n := 2) hC)
    exact ⟨this, this⟩
  rcases ht.eq_or_lt with rfl | ht'
  · -- the end point `2x` is reached through `3x / 2`
    obtain ⟨h1, h2⟩ := hcomp x (3 / 2 * x) hx (by linarith) (by linarith)
    obtain ⟨h3, h4⟩ := hcomp (3 / 2 * x) (2 * x) (by positivity) (by linarith) (by linarith)
    rw [sq, mul_assoc, mul_assoc]
    exact ⟨h1.trans (mul_le_mul_of_nonneg_left h3 hC0),
      h4.trans (mul_le_mul_of_nonneg_left h2 hC0)⟩
  · obtain ⟨h1, h2⟩ := hcomp x t hx hxt' ht'
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hC2 (hψ t (hx.trans hxt')).le),
      h2.trans (mul_le_mul_of_nonneg_right hC2 (hψ x hx).le)⟩

/-- A lower bound for `ψ` on `[T / (3/2)ⁿ, T]`. -/
private lemma psi_lower {C : ℝ} (hC : 1 ≤ C) (hψ : ∀ t, 0 < t → 0 < ψ t)
    (hcomp : ∀ x t, 0 < x → x ≤ t → t ≤ 2 * x → ψ x ≤ C * ψ t ∧ ψ t ≤ C * ψ x)
    {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ∀ t, T / (3 / 2) ^ n ≤ t → t ≤ T → ψ T / C ^ n ≤ ψ t := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  induction n with
  | zero =>
    intro t h1 h2
    simp only [pow_zero, div_one] at h1 ⊢
    rw [le_antisymm h2 h1]
  | succ n ih =>
    intro t h1 h2
    have ht : 0 < t := lt_of_lt_of_le (by positivity) h1
    rcases h2.eq_or_lt with rfl | h2'
    · exact div_le_self (hψ t ht).le (one_le_pow₀ hC)
    have htt : t < min (3 / 2 * t) T := lt_min (by linarith) h2'
    have ht2 : min (3 / 2 * t) T < 2 * t := (min_le_left _ _).trans_lt (by linarith)
    have hlow : T / (3 / 2) ^ n ≤ min (3 / 2 * t) T := by
      refine le_min ?_ (div_le_self hT.le (one_le_pow₀ (by norm_num)))
      rw [pow_succ, ← div_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 2)] at h1
      linarith
    have h3 := (ih _ hlow (min_le_right _ _)).trans (hcomp t _ ht htt.le ht2.le).2
    rw [pow_succ, ← div_div, div_le_iff₀ hC0, mul_comm (ψ t)]
    exact h3

/-- Only finitely many centres of `ψ`-regularly located balls lie in a given ball. -/
private lemma finite_norm_le_psi (h : IsBallConfiguration c r)
    (hreg : IsPsiRegularlyLocated c r φ ψ) (T : ℝ) : {n | ‖c n‖ ≤ T}.Finite := by
  obtain ⟨C, hC, hcomp⟩ := exists_psi_le_mul hreg.psi_pos hreg.psi_comparable
  obtain ⟨δ, hδ, hsep⟩ := hreg.separated
  suffices ∀ T, 1 ≤ T → {n | ‖c n‖ ≤ T}.Finite from
    (this (max T 1) (le_max_right _ _)).subset fun n hn ↦
      show ‖c n‖ ≤ max T 1 from le_trans hn (le_max_left _ _)
  intro T hT
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  set t₀ := φ T
  have ht₀ : 0 < t₀ := hreg.pos T hT0
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (T / t₀) (by norm_num : (1 : ℝ) < 3 / 2)
  have hNt : T / (3 / 2) ^ N ≤ t₀ := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ ht₀]
    exact hN.le
  set q := ψ T / C ^ N
  have hq : 0 < q := div_pos (hreg.psi_pos T hT0) (pow_pos (zero_lt_one.trans_le hC) _)
  have hδq : 0 < δ * q := mul_pos hδ hq
  have hmem : ∀ n, ‖c n‖ ≤ T → 0 < ‖c n‖ ∧ q ≤ ψ ‖c n‖ := by
    intro n hn
    have hlt := h.lt_norm n
    have hpos : 0 < ‖c n‖ := (h.pos n).trans hlt
    have hφ : t₀ ≤ r n := by
      rw [hreg.radius n]
      exact hreg.antitoneOn hpos hT0 hn
    exact ⟨hpos, psi_lower hC hreg.psi_pos hcomp hT0 N _ (hNt.trans (hφ.trans hlt.le)) hn⟩
  by_contra hinf
  obtain ⟨M, hM⟩ := exists_nat_gt ((1 + T / (δ * q)) ^ d)
  obtain ⟨I, hI, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf M
  have key : (I.card : ℝ) ≤ (1 + T / (δ * q)) ^ d := by
    refine card_le_of_separated (x := 0) (c := c) I ⊤ finrank_direction_top_le
      (fun _ _ ↦ AffineSubspace.mem_top ℝ (Space d) _) hδq hT0.le ?_ ?_
    · intro n hn m hm hnm
      obtain ⟨hn0, hnq⟩ := hmem n (hI hn)
      obtain ⟨hm0, hmq⟩ := hmem m (hI hm)
      have hd' := (disjoint_ball_ball_iff (mul_pos hδ (hreg.psi_pos _ hn0))
        (mul_pos hδ (hreg.psi_pos _ hm0))).1 (hsep n m hnm)
      have h1 := mul_le_mul_of_nonneg_left hnq hδ.le
      have h2 := mul_le_mul_of_nonneg_left hmq hδ.le
      linarith
    · intro n hn
      rw [dist_zero_left]
      exact hI hn
  rw [hcard] at key
  exact absurd (key.trans_lt hM) (lt_irrefl _)

/-- `ψ`-regularly located balls form a locally finite family. -/
theorem IsPsiRegularlyLocated.locallyFinite (h : IsBallConfiguration c r)
    (hreg : IsPsiRegularlyLocated c r φ ψ) :
    LocallyFinite fun n ↦ closedBall (c n) (r n) := by
  intro x
  refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
  refine (finite_norm_le_psi h hreg (max 1 (‖x‖ + 1 + φ 1))).subset ?_
  rintro n ⟨y, hy, hyx⟩
  change ‖c n‖ ≤ max 1 (‖x‖ + 1 + φ 1)
  rcases le_or_gt ‖c n‖ 1 with h1 | h1
  · exact le_trans h1 (le_max_left _ _)
  have hr : r n ≤ φ 1 := by
    rw [hreg.radius n]
    exact hreg.antitoneOn (mem_Ioi.2 one_pos) (zero_lt_one.trans h1) h1.le
  rw [mem_closedBall, dist_eq_norm] at hy
  rw [mem_ball, dist_eq_norm] at hyx
  have h2 := norm_le_norm_add_norm_sub y (c n)
  have h3 := norm_le_norm_add_norm_sub' y x
  refine le_trans ?_ (le_max_right _ _)
  linarith

/-! ### The integral and the dyadic series -/

/-- A nonnegative function is integrable on `(1, ∞)` if and only if the sum of its lower integrals
over the dyadic intervals is finite. -/
private lemma integrableOn_Ioi_one_iff {g : ℝ → ℝ} (hg : ∀ t, 1 < t → 0 ≤ g t)
    (hmeas : AEStronglyMeasurable g (volume.restrict (Ioi 1))) :
    IntegrableOn g (Ioi 1) ↔
      ∑' k : ℕ, ∫⁻ t in Ioc (2 ^ k) (2 ^ (k + 1)), ENNReal.ofReal (g t) ≠ ∞ := by
  have hU : ⋃ k : ℕ, Ioc (2 ^ k) (2 ^ (k + 1)) = Ioi (1 : ℝ) := by
    ext t
    simp only [mem_iUnion, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨k, hk, -⟩
      exact (one_le_pow₀ one_le_two).trans_lt hk
    · intro ht
      obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow (zero_lt_one.trans ht) one_lt_two
      have hn : 0 ≤ n := by
        by_contra hneg
        have : (2 : ℝ) ^ (n + 1) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ one_le_two (by lia)
        rw [zpow_zero] at this
        linarith
      lift n to ℕ using hn
      exact ⟨n, by exact_mod_cast hn1, by exact_mod_cast hn2⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦ Ioc ((2 : ℝ) ^ k) (2 ^ (k + 1))) := by
    have := (pow_right_mono₀ (M₀ := ℝ) one_le_two).pairwise_disjoint_on_Ioc_succ
    simpa only [Nat.succ_eq_succ, Nat.succ_eq_add_one] using this
  have hae : 0 ≤ᵐ[volume.restrict (Ioi 1)] g :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hg)
  rw [IntegrableOn, Integrable, and_iff_right hmeas, hasFiniteIntegral_iff_ofReal hae,
    lt_top_iff_ne_top, ← lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj, hU]

/-- The lower integral of `t φ(t)^(d-2) ψ(t)^(-d)` over a dyadic interval, between the terms of two
dyadic series. -/
private lemma lintegral_dyadic_bounds {C : ℝ} (hC : 1 ≤ C) (hψ : ∀ t, 0 < t → 0 < ψ t)
    (hcomp : ∀ x t, 0 < x → x ≤ t → t ≤ 2 * x → ψ x ≤ C * ψ t ∧ ψ t ≤ C * ψ x)
    (hφ : ∀ t, 0 < t → 0 < φ t) (hanti : AntitoneOn φ (Ioi 0)) (k : ℕ) :
    ENNReal.ofReal (φ (2 ^ (k + 1)) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d / C ^ d) ≤
        ∫⁻ t in Ioc (2 ^ k) (2 ^ (k + 1)), ENNReal.ofReal (t * φ t ^ (d - 2) / ψ t ^ d) ∧
      ∫⁻ t in Ioc (2 ^ k) (2 ^ (k + 1)), ENNReal.ofReal (t * φ t ^ (d - 2) / ψ t ^ d) ≤
        ENNReal.ofReal (2 * C ^ d * (φ (2 ^ k) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d)) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have h2 : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k ↦ by positivity
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
    rw [← mul_pow]
    norm_num
  have hψk := hψ _ (h2 k)
  have hφk := hφ _ (h2 k)
  have hφk1 := hφ _ (h2 (k + 1))
  have hvol : volume (Ioc ((2 : ℝ) ^ k) (2 ^ (k + 1))) = ENNReal.ofReal (2 ^ k) := by
    rw [Real.volume_Ioc]
    congr 1
    ring
  have hbounds : ∀ t ∈ Ioc ((2 : ℝ) ^ k) (2 ^ (k + 1)), 0 < t ∧ φ (2 ^ (k + 1)) ≤ φ t ∧
      φ t ≤ φ (2 ^ k) ∧ ψ (2 ^ k) ≤ C * ψ t ∧ ψ t ≤ C * ψ (2 ^ k) := by
    intro t ht
    have ht0 : 0 < t := (h2 k).trans ht.1
    exact ⟨ht0, hanti ht0 (h2 (k + 1)) ht.2, hanti (h2 k) ht0 ht.1.le,
      hcomp _ _ (h2 k) ht.1.le (by rw [← pow_succ']; exact ht.2)⟩
  constructor
  · have hle : ∫⁻ _ in Ioc ((2 : ℝ) ^ k) (2 ^ (k + 1)), ENNReal.ofReal
        (2 ^ k * φ (2 ^ (k + 1)) ^ (d - 2) / (C * ψ (2 ^ k)) ^ d) ≤
        ∫⁻ t in Ioc (2 ^ k) (2 ^ (k + 1)), ENNReal.ofReal (t * φ t ^ (d - 2) / ψ t ^ d) := by
      refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
      obtain ⟨ht0, hφ1, -, -, hψ2⟩ := hbounds t ht
      have hψt := hψ t ht0
      exact div_le_div₀ (mul_nonneg ht0.le (pow_nonneg (hφ t ht0).le _))
        (mul_le_mul ht.1.le (pow_le_pow_left₀ hφk1.le hφ1 _) (by positivity) ht0.le)
        (by positivity) (pow_le_pow_left₀ hψt.le hψ2 _)
    rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul' (h2 k).le] at hle
    refine le_of_eq_of_le (congrArg _ ?_) hle
    rw [h4, mul_pow]
    ring
  · have hle : ∫⁻ t in Ioc (2 ^ k) (2 ^ (k + 1)), ENNReal.ofReal (t * φ t ^ (d - 2) / ψ t ^ d) ≤
        ∫⁻ _ in Ioc ((2 : ℝ) ^ k) (2 ^ (k + 1)), ENNReal.ofReal
          (2 ^ (k + 1) * φ (2 ^ k) ^ (d - 2) / (ψ (2 ^ k) / C) ^ d) := by
      refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
      obtain ⟨ht0, -, hφ2, hψ1, -⟩ := hbounds t ht
      have hφt := hφ t ht0
      exact div_le_div₀ (by positivity)
        (mul_le_mul ht.2 (pow_le_pow_left₀ hφt.le hφ2 _) (by positivity) (by positivity))
        (by positivity) (pow_le_pow_left₀ (by positivity) ((div_le_iff₀' hC0).2 hψ1) _)
    rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul' (h2 k).le] at hle
    refine hle.trans_eq (congrArg _ ?_)
    rw [h4, div_pow, div_div_eq_mul_div]
    ring

/-- The dyadic series with `φ(2ᵏ)` converges if the one with `φ(2^(k+1))` does. -/
private lemma summable_dyadic_of_succ {C : ℝ} (hC : 1 ≤ C) (hψ : ∀ t, 0 < t → 0 < ψ t)
    (hcomp : ∀ x t, 0 < x → x ≤ t → t ≤ 2 * x → ψ x ≤ C * ψ t ∧ ψ t ≤ C * ψ x)
    (hφ : ∀ t, 0 < t → 0 < φ t)
    (hs : Summable fun k : ℕ ↦ φ (2 ^ (k + 1)) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d) :
    Summable fun k : ℕ ↦ φ (2 ^ k) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have h2 : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k ↦ by positivity
  refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    (hs.mul_left (4 * C ^ d)))
  · have := hφ _ (h2 (k + 1))
    have := hψ _ (h2 (k + 1))
    positivity
  · have := hφ _ (h2 (k + 1))
    have := hψ _ (h2 k)
    have hψk : ψ (2 ^ k) / C ≤ ψ (2 ^ (k + 1)) :=
      (div_le_iff₀' hC0).2 (hcomp _ _ (h2 k) (pow_le_pow_right₀ one_le_two k.le_succ)
        (pow_succ' (2 : ℝ) k).le).1
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hψk d)).trans_eq ?_
    rw [div_pow, div_div_eq_mul_div, pow_succ (4 : ℝ)]
    ring

/-- The dyadic form of the integral `∫^∞ x φ(x)^(d-2) ψ(x)^(-d) dx`. -/
theorem integrableOn_iff_summable_dyadic (hψm : Measurable ψ) (hψ : ∀ t, 0 < t → 0 < ψ t)
    (hψC : ∃ C, ∀ y x, 0 < y → y < x → x < 2 * y → ψ y ≤ C * ψ x ∧ ψ x ≤ C * ψ y)
    (hφ : ∀ t, 0 < t → 0 < φ t) (hanti : AntitoneOn φ (Ioi 0)) :
    IntegrableOn (fun t ↦ t * φ t ^ (d - 2) / ψ t ^ d) (Ioi 1) ↔
      Summable fun k : ℕ ↦ φ (2 ^ (k + 1)) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d := by
  obtain ⟨C, hC, hcomp⟩ := exists_psi_le_mul hψ hψC
  have hφm : AEMeasurable φ (volume.restrict (Ioi 1)) :=
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioi
      (hanti.mono (Ioi_subset_Ioi zero_le_one))
  rw [integrableOn_Ioi_one_iff (g := fun t ↦ t * φ t ^ (d - 2) / ψ t ^ d) (fun t ht ↦ ?_)
    ((aemeasurable_id.mul (hφm.pow_const _)).div
      (hψm.aemeasurable.pow_const _)).aestronglyMeasurable]
  swap
  · have ht0 : 0 < t := zero_lt_one.trans ht
    have := hφ t ht0
    have := hψ t ht0
    positivity
  have hb := lintegral_dyadic_bounds (d := d) hC hψ hcomp hφ hanti
  refine ⟨fun hfin ↦ ?_, fun hs ↦ ?_⟩
  · have h1 := ENNReal.summable_toReal
      (ne_top_of_le_ne_top hfin (tsum_le_tsum fun k ↦ (hb k).1))
    refine (h1.mul_right (C ^ d)).congr fun k ↦ ?_
    have := hφ (2 ^ (k + 1)) (by positivity)
    have := hψ (2 ^ k) (by positivity)
    rw [ENNReal.toReal_ofReal (by positivity), div_mul_cancel₀ _ (by positivity)]
  · exact ne_top_of_le_ne_top
      ((summable_dyadic_of_succ hC hψ hcomp hφ hs).mul_left (2 * C ^ d)).tsum_ofReal_ne_top
      (tsum_le_tsum fun k ↦ (hb k).2)

/-! ### The centres in a dyadic shell -/

/-- `UB.mem_shell` for `ε = 1`. -/
private lemma mem_shell_one {hfin : ∀ T : ℝ, {n | ‖c n‖ ≤ T}.Finite} {k : ℕ} {n : ι} :
    n ∈ shell hfin 1 k ↔ 2 ^ k ≤ ‖c n‖ ∧ ‖c n‖ < 2 ^ (k + 1) := by
  rw [mem_shell, one_mul, one_mul]

/-- The centres in one dyadic shell are separated. -/
private lemma shell_separated {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) (hψ : ∀ t, 0 < t → 0 < ψ t)
    (hcomp : ∀ x t, 0 < x → x ≤ t → t ≤ 2 * x → ψ x ≤ C * ψ t ∧ ψ t ≤ C * ψ x)
    (hsep : ∀ n m, n ≠ m → Disjoint (ball (c n) (δ * ψ ‖c n‖)) (ball (c m) (δ * ψ ‖c m‖)))
    (hfin : ∀ T : ℝ, {n | ‖c n‖ ≤ T}.Finite) (k : ℕ) :
    ∀ n ∈ shell hfin 1 k, ∀ m ∈ shell hfin 1 k, n ≠ m →
      2 * (δ / C * ψ (2 ^ k)) ≤ dist (c n) (c m) := by
  intro n hn m hm hnm
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have key : ∀ i ∈ shell hfin 1 k, 0 < ‖c i‖ ∧ δ / C * ψ (2 ^ k) ≤ δ * ψ ‖c i‖ := by
    intro i hi
    rw [mem_shell_one] at hi
    refine ⟨h2.trans_le hi.1, ?_⟩
    have := (hcomp _ _ h2 hi.1 (by rw [← pow_succ']; exact hi.2.le)).1
    rw [div_mul_eq_mul_div, div_le_iff₀ (zero_lt_one.trans_le hC), mul_assoc, mul_comm (ψ ‖c i‖)]
    exact mul_le_mul_of_nonneg_left this hδ.le
  obtain ⟨hn0, hn1⟩ := key n hn
  obtain ⟨hm0, hm1⟩ := key m hm
  have hd' := (disjoint_ball_ball_iff (mul_pos hδ (hψ _ hn0))
    (mul_pos hδ (hψ _ hm0))).1 (hsep n m hnm)
  linarith

/-- The part of the sum of Proposition 1 over the `k`-th shell, for `ψ`-regularly located balls. -/
private lemma sum_shell_le (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hreg : IsPsiRegularlyLocated c r φ ψ) {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ)
    (hcomp : ∀ x t, 0 < x → x ≤ t → t ≤ 2 * x → ψ x ≤ C * ψ t ∧ ψ t ≤ C * ψ x)
    (hsep : ∀ n m, n ≠ m → Disjoint (ball (c n) (δ * ψ ‖c n‖)) (ball (c m) (δ * ψ ‖c m‖)))
    (hfin : ∀ T : ℝ, {n | ‖c n‖ ≤ T}.Finite) (k : ℕ) :
    ∑ n ∈ shell hfin 1 k, (r n / ‖c n‖) ^ (d - 2) ≤ 2 ^ (d - 1) * max 1 ((2 * C / δ) ^ d) *
      (φ 1 ^ (d - 2) * (1 / 2) ^ k + φ (2 ^ k) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d) := by
  have h2 : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k ↦ by positivity
  have hφk := hreg.pos _ (h2 k)
  have hψk := hreg.psi_pos _ (h2 k)
  set b : ℝ := 2 ^ k / ψ (2 ^ k) with hb
  -- the number of centres
  have hcard : ((shell hfin 1 k).card : ℝ) ≤
      2 ^ (d - 1) * max 1 ((2 * C / δ) ^ d) * (1 + b ^ d) := by
    have h1 := card_le_of_separated (x := 0) (c := c) (shell hfin 1 k) ⊤ finrank_direction_top_le
      (fun _ _ ↦ AffineSubspace.mem_top ℝ (Space d) _)
      (show 0 < δ / C * ψ (2 ^ k) by positivity) (h2 (k + 1)).le
      (shell_separated hC hδ hreg.psi_pos hcomp hsep hfin k) fun n hn ↦ by
        rw [dist_zero_left]
        exact (mem_shell_one.1 hn).2.le
    have hab : 2 ^ (k + 1) / (δ / C * ψ (2 ^ k)) = 2 * C / δ * b := by
      rw [hb, pow_succ]
      field_simp
    refine h1.trans ?_
    rw [hab, mul_assoc]
    refine (add_pow_le zero_le_one (by positivity) d).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [one_pow, mul_pow, mul_add, mul_one]
    exact add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hle : ∀ n ∈ shell hfin 1 k,
      (r n / ‖c n‖) ^ (d - 2) ≤ (φ (2 ^ k) / 2 ^ k) ^ (d - 2) := by
    intro n hn
    rw [mem_shell_one] at hn
    have hr : r n ≤ φ (2 ^ k) := by
      rw [hreg.radius n]
      exact hreg.antitoneOn (h2 k) ((h2 k).trans_le hn.1) hn.1
    exact pow_le_pow_left₀ (div_nonneg (h.pos n).le (norm_nonneg _))
      (div_le_div₀ hφk.le hr (h2 k) hn.1) _
  have hsum := Finset.sum_le_card_nsmul _ _ _ hle
  rw [nsmul_eq_mul] at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hbd : b ^ d * (φ (2 ^ k) / 2 ^ k) ^ (d - 2) =
      φ (2 ^ k) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d := by
    rw [hb, div_pow, div_pow, pow_split k (show 2 ≤ d by lia)]
    field_simp
  rw [add_mul, one_mul, hbd]
  refine add_le_add ?_ le_rfl
  rw [div_pow, one_div_pow, mul_one_div]
  exact div_le_div₀ (pow_nonneg (hreg.pos 1 one_pos).le _)
    (pow_le_pow_left₀ hφk.le (hreg.antitoneOn (mem_Ioi.2 one_pos) (h2 k)
      (one_le_pow₀ one_le_two)) _) (h2 k)
    (le_self_pow₀ (one_le_pow₀ one_le_two) (by lia))

/-- The convergence half of the Remark on p. 231, at the level of the sum of Proposition 1. -/
private lemma summable_of_summable_dyadic (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hreg : IsPsiRegularlyLocated c r φ ψ)
    (hs : Summable fun k : ℕ ↦ φ (2 ^ (k + 1)) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d) :
    Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2) := by
  have hfin := finite_norm_le_psi h hreg
  obtain ⟨C, hC, hcomp⟩ := exists_psi_le_mul hreg.psi_pos hreg.psi_comparable
  obtain ⟨δ, hδ, hsep⟩ := hreg.separated
  have hterm : ∀ n, 0 ≤ (r n / ‖c n‖) ^ (d - 2) := fun n ↦
    pow_nonneg (div_nonneg (h.pos n).le (norm_nonneg _)) _
  exact summable_of_summable_shell hfin one_pos hterm (Summable.of_nonneg_of_le
    (fun k ↦ Finset.sum_nonneg fun n _ ↦ hterm n)
    (fun k ↦ sum_shell_le hd h hreg hC hδ hcomp hsep hfin k)
    (((summable_geometric_two.mul_left _).add
      (summable_dyadic_of_succ hC hreg.psi_pos hcomp hreg.pos hs)).mul_left _))

/-! ### Divergence -/

/-- The radii of the balls of the `k`-th shell are at least `φ(2^(k+1))`. -/
private lemma le_radius_of_mem_shell (hreg : IsPsiRegularlyLocated c r φ ψ)
    {hfin : ∀ T : ℝ, {n | ‖c n‖ ≤ T}.Finite} {k : ℕ} {n : ι} (hn : n ∈ shell hfin 1 k) :
    φ (2 ^ (k + 1)) ≤ r n := by
  rw [mem_shell_one] at hn
  have h2 : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k ↦ by positivity
  rw [hreg.radius n]
  exact hreg.antitoneOn ((h2 k).trans_le hn.1) (h2 (k + 1)) hn.2.le

/-- On the part of the boundary of the balls within `16 · 2ᵏ`, the potential of the balls of the
`k`-th shell is bounded in terms of the `k`-th term of the dyadic series. -/
private lemma potential_shell_le (hd : 3 ≤ d) (hreg : IsPsiRegularlyLocated c r φ ψ)
    {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hcomp : ∀ x t, 0 < x → x ≤ t → t ≤ 2 * x → ψ x ≤ C * ψ t ∧ ψ t ≤ C * ψ x)
    (hsep : ∀ n m, n ≠ m → Disjoint (ball (c n) (δ * ψ ‖c n‖)) (ball (c m) (δ * ψ ‖c m‖)))
    (hfin : ∀ T : ℝ, {n | ‖c n‖ ≤ T}.Finite) {k : ℕ} (hk : ψ (2 ^ k) ≤ 2 ^ k) {ξ : Space d}
    (hξ : ξ ∈ frontier (ballUnion c r)) (hξn : ‖ξ‖ ≤ 16 * 2 ^ k) :
    potential (shell hfin 1 k) c (fun _ ↦ φ (2 ^ (k + 1))) ξ ≤
      1 + 4 ^ d * 1296 / (δ / C) ^ d *
        (φ (2 ^ (k + 1)) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d) := by
  have hψ := hreg.psi_pos
  have h2 : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k ↦ by positivity
  have hψk := hψ _ (h2 k)
  have hφk := hreg.pos _ (h2 (k + 1))
  set s : ℝ := δ / C * ψ (2 ^ k) with hsdef
  have hs0 : 0 < s := by positivity
  have hsle : s ≤ 2 ^ k := by
    have h1 : δ / C ≤ 1 := (div_le_self hδ.le hC).trans hδ1
    exact (mul_le_of_le_one_left hψk.le h1).trans hk
  have hex : ∃ m : ℕ, 18 * 2 ^ k < 2 ^ m * s := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (18 * 2 ^ k / s) (one_lt_two (α := ℝ))
    exact ⟨m, (div_lt_iff₀ hs0).1 hm⟩
  set m := Nat.find hex
  have hm : 18 * 2 ^ k < 2 ^ m * s := Nat.find_spec hex
  have hm' : (2 : ℝ) ^ m * s ≤ 36 * 2 ^ k := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, pow_zero, one_mul] at hm
      linarith [h2 k]
    have h1 := Nat.find_min hex (show m - 1 < Nat.find hex by lia)
    rw [not_lt] at h1
    have h3 : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h0]
    rw [h3, mul_assoc]
    linarith
  have hfar : ∀ n ∈ shell hfin 1 k, φ (2 ^ (k + 1)) ≤ ‖ξ - c n‖ := fun n hn ↦
    (le_radius_of_mem_shell hreg hn).trans
      (le_norm_sub_of_mem_frontier (closedBall_subset_ballUnion c r n) hξ)
  have hhi : ∀ n ∈ shell hfin 1 k, ‖ξ - c n‖ < 2 ^ m * s := by
    intro n hn
    have h1 := (mem_shell_one.1 hn).2.le
    rw [pow_succ] at h1
    exact ((norm_sub_le _ _).trans (by linarith)).trans_lt hm
  have key := sum_div_norm_sub_pow_le_geom (c := c) (r := fun _ ↦ φ (2 ^ (k + 1))) (x := ξ)
    (m := m) (τ := φ (2 ^ (k + 1)) ^ (d - 2)) (shell hfin 1 k) ⊤ finrank_direction_top_le
    (fun _ _ ↦ AffineSubspace.mem_top ℝ (Space d) _) hs0
    (shell_separated hC hδ hψ hcomp hsep hfin k) (fun _ _ ↦ hφk.le) hfar (by positivity)
    (fun _ _ ↦ le_rfl) hhi (two_pow_div_two_pow_sub_two (by lia))
  refine key.trans (add_le_add le_rfl ?_)
  have hgeom : ∑ i ∈ Finset.range m, (4 : ℝ) ^ i ≤ (2 ^ m) ^ 2 := by
    have h3 : ((2 : ℝ) ^ m) ^ 2 = 4 ^ m := by
      rw [pow_right_comm]
      norm_num
    rw [geom_sum_eq (by norm_num), h3]
    linarith [show (0 : ℝ) ≤ 4 ^ m by positivity]
  have hmb : (2 : ℝ) ^ m ≤ 36 * 2 ^ k / s := (le_div_iff₀ hs0).2 hm'
  have hsd : s ^ d = s ^ (d - 2) * s ^ 2 := by
    rw [← pow_add]
    congr 1
    lia
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
    rw [pow_right_comm]
    norm_num
  calc φ (2 ^ (k + 1)) ^ (d - 2) * (4 ^ d / s ^ (d - 2) *
        ∑ i ∈ Finset.range m, (4 : ℝ) ^ i)
      ≤ φ (2 ^ (k + 1)) ^ (d - 2) * (4 ^ d / s ^ (d - 2) * (36 * 2 ^ k / s) ^ 2) := by
        gcongr
        exact hgeom.trans (pow_le_pow_left₀ (by positivity) hmb 2)
    _ = φ (2 ^ (k + 1)) ^ (d - 2) * 4 ^ d * 1296 * 4 ^ k / s ^ d := by
        rw [hsd, h4]
        field_simp
        ring
    _ = 4 ^ d * 1296 / (δ / C) ^ d *
          (φ (2 ^ (k + 1)) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d) := by
        simp only [hsdef, mul_pow]
        field_simp

/-- The lower bound for the number of centres in the `k`-th shell: balls of radius
`R C ψ(2ᵏ)` around them cover a ball of radius `2ᵏ / 8`. -/
private lemma le_card_shell (hd : 3 ≤ d) {C R : ℝ} (hC : 1 ≤ C) (hR : 0 < R)
    (hψ : ∀ t, 0 < t → 0 < ψ t)
    (hcomp : ∀ x t, 0 < x → x ≤ t → t ≤ 2 * x → ψ x ≤ C * ψ t ∧ ψ t ≤ C * ψ x)
    (hdense : ∀ x : Space d, x ≠ 0 → ∃ n, c n ∈ ball x (R * ψ ‖x‖))
    (hfin : ∀ T : ℝ, {n | ‖c n‖ ≤ T}.Finite) {k : ℕ}
    (htk8 : R * C * ψ (2 ^ k) ≤ 2 ^ k / 8) :
    (1 / (8 * R * C)) ^ d * (2 ^ k / ψ (2 ^ k)) ^ d ≤ (shell hfin 1 k).card := by
  have h2 : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k ↦ by positivity
  have hψk := hψ _ (h2 k)
  set tk : ℝ := R * C * ψ (2 ^ k) with htk
  have htk0 : 0 < tk := by positivity
  set p : Space d := EuclideanSpace.single ⟨0, by lia⟩ (3 / 2 * 2 ^ k) with hp
  have hpn : ‖p‖ = 3 / 2 * 2 ^ k := by
    rw [hp, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hcover : ball p (2 ^ k / 8) ⊆ ⋃ n ∈ shell hfin 1 k, ball (c n) tk := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have h1 := abs_le.1 (abs_norm_sub_norm_le x p)
    rw [hpn] at h1
    have hx1 : 2 ^ k ≤ ‖x‖ := by linarith [h1.1, h2 k]
    have hx2 : ‖x‖ ≤ 2 * 2 ^ k := by linarith [h1.2, h2 k]
    have hx0 : 0 < ‖x‖ := (h2 k).trans_le hx1
    obtain ⟨n, hn⟩ := hdense x (norm_pos_iff.1 hx0)
    have hψx := (hcomp _ _ (h2 k) hx1 hx2).2
    have hn' : dist (c n) x < tk := by
      refine (mem_ball.1 hn).trans_le ?_
      rw [htk, mul_assoc]
      exact mul_le_mul_of_nonneg_left hψx hR.le
    refine mem_iUnion₂.2 ⟨n, mem_shell_one.2 ?_, by rwa [mem_ball, dist_comm]⟩
    rw [dist_eq_norm] at hn'
    have h3 := abs_le.1 (abs_norm_sub_norm_le (c n) x)
    rw [pow_succ]
    constructor
    · linarith [h1.1, h3.1, h2 k]
    · linarith [h1.2, h3.2, h2 k]
  have hcard := le_card_of_cover (x := p) (c := c) (shell hfin 1 k) htk0
    (div_pos (h2 k) (by norm_num : (0 : ℝ) < 8)) hcover
  have hquot : 2 ^ k / 8 / tk = 1 / (8 * R * C) * (2 ^ k / ψ (2 ^ k)) := by
    rw [htk]
    field_simp
  rwa [hquot, mul_pow] at hcard

/-- The part of the sum of the criterion over the `k`-th shell, for balls of radius `φ(2^(k+1))`, is
bounded below by the `k`-th term of the dyadic series. -/
private lemma le_sum_shell (hd : 3 ≤ d) (hreg : IsPsiRegularlyLocated c r φ ψ) {C R : ℝ}
    (hC : 1 ≤ C) (hR : 0 < R)
    (hcomp : ∀ x t, 0 < x → x ≤ t → t ≤ 2 * x → ψ x ≤ C * ψ t ∧ ψ t ≤ C * ψ x)
    (hdense : ∀ x : Space d, x ≠ 0 → ∃ n, c n ∈ ball x (R * ψ ‖x‖))
    (hfin : ∀ T : ℝ, {n | ‖c n‖ ≤ T}.Finite) {k : ℕ}
    (hk : ψ (2 ^ k) ≤ 1 / (8 * R * C) * 2 ^ k) :
    (1 / (8 * R * C)) ^ d / 2 ^ (d - 2) * (φ (2 ^ (k + 1)) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d) ≤
      ∑ n ∈ shell hfin 1 k, (φ (2 ^ (k + 1)) / ‖c n‖) ^ (d - 2) := by
  have h2 : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k ↦ by positivity
  have hψk := hreg.psi_pos _ (h2 k)
  have hφk := hreg.pos _ (h2 (k + 1))
  have htk8 : R * C * ψ (2 ^ k) ≤ 2 ^ k / 8 := by
    refine (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq ?_
    field_simp
  have hcard := le_card_shell hd hC hR hreg.psi_pos hcomp hdense hfin htk8
  have hle : ∀ n ∈ shell hfin 1 k, (φ (2 ^ (k + 1)) / 2 ^ (k + 1)) ^ (d - 2) ≤
      (φ (2 ^ (k + 1)) / ‖c n‖) ^ (d - 2) := by
    intro n hn
    have hn' := mem_shell_one.1 hn
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hφk.le ((h2 k).trans_le hn'.1) hn'.2.le) _
  have hsum := Finset.card_nsmul_le_sum _ _ _ hle
  rw [nsmul_eq_mul] at hsum
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans hsum)
  have h2k : ((2 : ℝ) ^ (k + 1)) ^ (d - 2) = (2 ^ k) ^ (d - 2) * 2 ^ (d - 2) := by
    rw [pow_succ, mul_pow]
  rw [div_pow (φ _), div_pow (2 ^ k), pow_split k (show 2 ≤ d by lia), h2k]
  field_simp

/-- The terms of the dyadic series with `ψ(2ᵏ) > η 2ᵏ` are dominated by a geometric series. -/
private lemma dyadic_term_le (hd : 3 ≤ d) (hreg : IsPsiRegularlyLocated c r φ ψ) {η : ℝ}
    (hη : 0 < η) {k : ℕ} (hk : η * 2 ^ k ≤ ψ (2 ^ k)) :
    φ (2 ^ (k + 1)) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d ≤ φ 1 ^ (d - 2) / η ^ d * (1 / 2) ^ k := by
  have h2 : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k ↦ by positivity
  have hφ1 := hreg.pos 1 one_pos
  have hφk := hreg.pos _ (h2 (k + 1))
  have h1 : φ (2 ^ (k + 1)) ≤ φ 1 :=
    hreg.antitoneOn (mem_Ioi.2 one_pos) (h2 (k + 1)) (one_le_pow₀ one_le_two)
  calc φ (2 ^ (k + 1)) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d
      ≤ φ 1 ^ (d - 2) * 4 ^ k / (η * 2 ^ k) ^ d :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hφk.le h1 _) (by positivity))
          (by positivity) (pow_le_pow_left₀ (by positivity) hk _)
    _ = φ 1 ^ (d - 2) / η ^ d / (2 ^ k) ^ (d - 2) := by
        rw [mul_pow, pow_split k (show 2 ≤ d by lia)]
        field_simp
    _ ≤ φ 1 ^ (d - 2) / η ^ d / 2 ^ k :=
        div_le_div_of_nonneg_left (by positivity) (h2 k)
          (le_self_pow₀ (one_le_pow₀ one_le_two) (by lia))
    _ = φ 1 ^ (d - 2) / η ^ d * (1 / 2) ^ k := by
        rw [one_div_pow, mul_one_div]

/-- If `∑ tₖ / (1 + C tₖ)` converges, with `tₖ ≥ 0` and `C > 0`, then so does `∑ tₖ`. -/
theorem summable_of_summable_div_one_add_mul {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) {C : ℝ} (hC : 0 < C)
    (hs : Summable fun k ↦ t k / (1 + C * t k)) : Summable t := by
  refine Summable.of_norm_bounded_eventually_nat (hs.mul_left 2) ?_
  filter_upwards [hs.tendsto_atTop_zero.eventually_lt_const
    (show (0 : ℝ) < 1 / (2 * C) by positivity)] with k hk
  have h1 : 0 < 1 + C * t k := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hC.le (ht k))
  rw [div_lt_div_iff₀ h1 (by positivity)] at hk
  rw [Real.norm_of_nonneg (ht k), mul_div_assoc', le_div_iff₀ h1, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith) (ht k)

/-- The divergence half of the Remark on p. 231. -/
private lemma not_avoidableFrom_of_not_summable_dyadic (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hreg : IsPsiRegularlyLocated c r φ ψ)
    (hs : ¬ Summable fun k : ℕ ↦ φ (2 ^ (k + 1)) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d) :
    ¬ AvoidableFrom (ballUnion c r) 0 := by
  have hfin := finite_norm_le_psi h hreg
  obtain ⟨C, hC, hcomp⟩ := exists_psi_le_mul hreg.psi_pos hreg.psi_comparable
  obtain ⟨δ₀, hδ₀, hsep₀⟩ := hreg.separated
  obtain ⟨R, hR, hdense⟩ := hreg.dense
  set δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hsep : ∀ n m, n ≠ m →
      Disjoint (ball (c n) (δ * ψ ‖c n‖)) (ball (c m) (δ * ψ ‖c m‖)) := by
    intro n m hnm
    have key : ∀ i, ball (c i) (δ * ψ ‖c i‖) ⊆ ball (c i) (δ₀ * ψ ‖c i‖) := fun i ↦
      ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (hreg.psi_pos _ ((h.pos i).trans (h.lt_norm i))).le)
    exact (hsep₀ n m hnm).mono (key n) (key m)
  have h2 : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k ↦ by positivity
  set σ : ℕ → ℝ := fun k ↦ φ (2 ^ (k + 1)) ^ (d - 2) * 4 ^ k / ψ (2 ^ k) ^ d
  have hσ0 : ∀ k, 0 ≤ σ k := fun k ↦ by
    have := hreg.pos _ (h2 (k + 1))
    have := hreg.psi_pos _ (h2 k)
    positivity
  -- only the shells with `ψ(2ᵏ) ≤ η 2ᵏ` are used
  set η : ℝ := min 1 (1 / (8 * R * C))
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  set I : ℕ → Finset ι := fun k ↦ if ψ (2 ^ k) ≤ η * 2 ^ k then shell hfin 1 k else ∅ with hI
  set C₃ : ℝ := 4 ^ d * 1296 / (δ / C) ^ d
  have hC₃0 : 0 < C₃ := by positivity
  have hK0 : ∀ k, 0 < 1 + C₃ * σ k := fun k ↦
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hC₃0.le (hσ0 k))
  have hIsub : ∀ k, I k ⊆ shell hfin 1 k := fun k ↦ by
    simp only [hI]
    split_ifs
    exacts [Finset.Subset.rfl, Finset.empty_subset _]
  refine not_avoidableFrom_of_not_summable (c := c) hd (isClosed_ballUnion (hreg.locallyFinite h))
    h.zero_notMem_ballUnion one_pos I (fun k _ ↦ φ (2 ^ (k + 1))) (fun k ↦ 1 + C₃ * σ k)
    (fun k _ _ ↦ hreg.pos _ (h2 (k + 1)))
    (fun k n hn ↦ (closedBall_subset_closedBall (le_radius_of_mem_shell hreg (hIsub k hn))).trans
      (closedBall_subset_ballUnion c r n))
    (fun k n hn ↦ (mem_shell.1 (hIsub k hn)).1) (fun k n hn ↦ (mem_shell.1 (hIsub k hn)).2.le)
    hK0 (fun k ξ hξ hξn ↦ ?_) fun hsum ↦ hs ?_
  · -- the upper bound for the potential on the boundary
    rw [one_mul] at hξn
    by_cases hk : ψ (2 ^ k) ≤ η * 2 ^ k
    · simp only [hI, ite_eq_left hk]
      exact potential_shell_le hd hreg hC hδ (min_le_right _ _) hcomp hsep hfin
        (hk.trans (mul_le_of_le_one_left (h2 k).le (min_le_left _ _))) hξ hξn
    · simpa only [hI, ite_eq_right hk, potential, Finset.sum_empty] using (hK0 k).le
  · -- divergence of the series
    set c₄ : ℝ := (1 / (8 * R * C)) ^ d / 2 ^ (d - 2)
    have hc₄0 : 0 < c₄ := by positivity
    set t : ℕ → ℝ := fun k ↦ if ψ (2 ^ k) ≤ η * 2 ^ k then σ k else 0 with ht
    have ht0 : ∀ k, 0 ≤ t k := by
      intro k
      simp only [ht]
      split_ifs
      exacts [hσ0 k, le_rfl]
    have htsum : Summable t := by
      refine summable_of_summable_div_one_add_mul ht0 hC₃0 (Summable.of_nonneg_of_le
        (fun k ↦ div_nonneg (ht0 k) (add_nonneg zero_le_one (mul_nonneg hC₃0.le (ht0 k))))
        (fun k ↦ ?_) (hsum.mul_left (1 / c₄)))
      by_cases hk : ψ (2 ^ k) ≤ η * 2 ^ k
      · simp only [ht, hI, ite_eq_left hk]
        rw [one_div_mul_eq_div, le_div_iff₀ hc₄0, div_mul_eq_mul_div, mul_comm (σ k)]
        exact div_le_div_of_nonneg_right (le_sum_shell hd hreg hC hR hcomp hdense hfin
          (hk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (h2 k).le))) (hK0 k).le
      · simp only [ht, hI, ite_eq_right hk, Finset.sum_empty, zero_div, mul_zero, le_refl]
    refine Summable.of_nonneg_of_le hσ0 (fun k ↦ ?_)
      (htsum.add (summable_geometric_two.mul_left (φ 1 ^ (d - 2) / η ^ d)))
    by_cases hk : ψ (2 ^ k) ≤ η * 2 ^ k
    · have := hreg.pos 1 one_pos
      simp only [ht, ite_eq_left hk]
      exact le_add_of_nonneg_right (by positivity)
    · simp only [ht, ite_eq_right hk, zero_add]
      exact dyadic_term_le hd hreg hη0 (not_le.1 hk).le

/-- **Remark on p. 231.** `ψ`-regularly located disjoint closed balls are avoidable if and only if
`∫^∞ x φ(x)^(d-2) ψ(x)^(-d) dx < ∞`. -/
theorem avoidableFrom_iff_integrableOn_psi (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hreg : IsPsiRegularlyLocated c r φ ψ) :
    AvoidableFrom (ballUnion c r) 0 ↔
      IntegrableOn (fun t ↦ t * φ t ^ (d - 2) / ψ t ^ d) (Ioi 1) := by
  rw [integrableOn_iff_summable_dyadic hreg.measurable_psi hreg.psi_pos hreg.psi_comparable
    hreg.pos hreg.antitoneOn]
  refine ⟨fun hav ↦ ?_, fun hs ↦ ?_⟩
  · by_contra hs
    exact not_avoidableFrom_of_not_summable_dyadic hd h hreg hs hav
  · exact proposition1 hd h (hreg.locallyFinite h) (summable_of_summable_dyadic hd h hreg hs)

/-- Regularly located balls are `ψ`-regularly located with `ψ = 1`. -/
private lemma IsRegularlyLocated.toPsi (hreg : IsRegularlyLocated c r φ) :
    IsPsiRegularlyLocated c r φ (fun _ ↦ 1) where
  measurable_psi := measurable_const
  psi_pos _ _ := one_pos
  psi_comparable := ⟨1, fun _ _ _ _ _ ↦ by norm_num⟩
  separated := by
    obtain ⟨ε, hε, hsep⟩ := hreg.separated
    refine ⟨ε, hε, fun n m hnm ↦ ball_disjoint_ball ?_⟩
    have := hsep n m hnm
    linarith
  dense := by
    obtain ⟨R, hR, hdense⟩ := hreg.dense
    exact ⟨R, hR, fun x _ ↦ by simpa only [mul_one] using hdense x⟩
  radius := hreg.radius
  pos t ht := hreg.pos t ht.le
  antitoneOn := hreg.antitoneOn.mono Ioi_subset_Ici_self

/-- **Theorem 2.** Let `d ≥ 3` and let the balls be regularly located. The collection of balls is
avoidable if and only if `∫^∞ r φ(r)^(d-2) dr < ∞`. -/
theorem theorem2 (hd : 3 ≤ d) (h : IsBallConfiguration c r) (hreg : IsRegularlyLocated c r φ) :
    AvoidableFrom (ballUnion c r) 0 ↔ IntegrableOn (fun t ↦ t * φ t ^ (d - 2)) (Ioi 1) := by
  rw [avoidableFrom_iff_integrableOn_psi hd h hreg.toPsi]
  simp only [one_pow, div_one]

/-- **Lemma 2.** If the balls are regularly located and `r² φ(r)^(d-2)` is an unbounded function of
`r`, then the collection of balls is unavoidable. -/
theorem lemma2 (hd : 3 ≤ d) (h : IsBallConfiguration c r) (hreg : IsRegularlyLocated c r φ)
    (hunb : ¬ BddAbove ((fun t ↦ t ^ 2 * φ t ^ (d - 2)) '' Ici 0)) :
    ¬ AvoidableFrom (ballUnion c r) 0 := by
  rw [theorem2 hd h hreg]
  intro hint
  refine hunb ?_
  set g : ℝ → ℝ := fun t ↦ t * φ t ^ (d - 2) with hg
  set Q := ∫ t in Ioi 1, g t
  have hnonneg : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ g t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have := hreg.pos t ht0.le
    simp only [hg]
    positivity
  refine ⟨max (4 * φ 0 ^ (d - 2)) (4 * Q), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht0 : (0 : ℝ) ≤ t := ht
  have hφt := hreg.pos t ht0
  rcases le_or_gt t 2 with h2 | h2
  · refine le_trans ?_ (le_max_left _ _)
    exact mul_le_mul (by nlinarith)
      (pow_le_pow_left₀ hφt.le (hreg.antitoneOn self_mem_Ici ht ht0) _)
      (by positivity) (by norm_num)
  refine le_trans ?_ (le_max_right _ _)
  have hsub : Ioc (t / 2) t ⊆ Ioi 1 := fun s hs ↦ lt_trans (by linarith) hs.1
  have h1 : ∫ _ in Ioc (t / 2) t, t / 2 * φ t ^ (d - 2) ≤ ∫ s in Ioc (t / 2) t, g s := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
      measurableSet_Ioc fun s hs ↦ ?_
    have hs0 : 0 ≤ s := le_trans (by linarith) hs.1.le
    exact mul_le_mul hs.1.le (pow_le_pow_left₀ hφt.le (hreg.antitoneOn hs0 ht hs.2) _)
      (by positivity) hs0
  have h3 : ∫ s in Ioc (t / 2) t, g s ≤ Q :=
    setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hnonneg))
      (ae_of_all _ hsub)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul] at h1
  change t ^ 2 * φ t ^ (d - 2) ≤ 4 * Q
  linarith

/-- In the proof of Theorem 2 (p. 229): for regularly located balls the sum `∑ (rₙ / |cₙ|)^(d-2)`
and the integral `∫^∞ r φ(r)^(d-2) dr` converge or diverge together. -/
theorem summable_iff_integrableOn (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hreg : IsRegularlyLocated c r φ) :
    (Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)) ↔
      IntegrableOn (fun t ↦ t * φ t ^ (d - 2)) (Ioi 1) := by
  refine ⟨fun hs ↦ ?_, fun hint ↦ ?_⟩
  · exact (theorem2 hd h hreg).1 (proposition1 hd h (h.locallyFinite hreg.separated) hs)
  have hpsi := hreg.toPsi
  refine summable_of_summable_dyadic hd h hpsi ?_
  refine (integrableOn_iff_summable_dyadic hpsi.measurable_psi hpsi.psi_pos hpsi.psi_comparable
    hpsi.pos hpsi.antitoneOn).1 ?_
  simpa only [one_pow, div_one] using hint

end UB
