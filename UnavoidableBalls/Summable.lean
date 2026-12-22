/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Kernel
public import UnavoidableBalls.Geometry

/-!
# Proposition 1

If `∑ (rₙ / |cₙ|)^(d-2) < ∞`, the balls are avoidable. The general form
`UB.avoidableFrom_of_summable` only asks that the complement `Ω` of the balls be a region, that is,
open and connected; for locally finite families of disjoint closed balls this is a theorem.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r : ι → ℝ}

/-- For every point `p` outside the balls, `x ↦ ∑ (rₙ / |x - cₙ|)^(d-2)` is an upper function for
the harmonic measure of the balls. -/
theorem isSupersolution_tsum (hd : 3 ≤ d) (hr : ∀ n, 0 < r n) (hcl : IsClosed (ballUnion c r))
    {p : Space d} (hp : p ∉ ballUnion c r)
    (hs : Summable fun n ↦ (r n / ‖p - c n‖) ^ (d - 2)) :
    IsSupersolution univ (ballUnion c r) (fun x ↦ ∑' n, (r n / ‖x - c n‖) ^ (d - 2)) := by
  have h := isSupersolution_tsum_div_norm_sub_pow (b := fun n ↦ r n ^ (d - 2)) (by omega) hcl
    (center_mem_interior_ballUnion hr) (fun n ↦ pow_nonneg (hr n).le _) hp
    (by simpa only [div_pow] using hs) fun ξ hξ hne ↦ ?_
  · simpa only [div_pow] using h
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hξ
    refine ⟨{n}, ?_⟩
    rw [Finset.sum_singleton, ← div_pow]
    exact one_le_pow₀ ((one_le_div (norm_pos_iff.2 (sub_ne_zero.2 (hne n)))).2
      (mem_closedBall_iff_norm.1 hn))

/-- The kernel `(s / |y - a|)^(d-2)` of the closed ball `B(a, s)`, truncated at the value `1`, is
superharmonic on `ℝᵈ`. -/
theorem superharmonicOn_div_max_norm_sub_pow (hd : 3 ≤ d) (a : Space d) {s : ℝ} (hs : 0 < s) :
    SuperharmonicOn (fun y ↦ (s / max s ‖y - a‖) ^ (d - 2)) univ := by
  have h1 : SuperharmonicOn (fun y ↦ (s / max s ‖y - a‖) ^ (d - 2)) (ball a s) := by
    refine (superharmonicOn_const 1 _).congr isOpen_ball fun y hy ↦ ?_
    simp only [max_eq_left (mem_ball_iff_norm.1 hy).le, div_self hs.ne', one_pow]
  have h2 : SuperharmonicOn (fun y ↦ (s / max s ‖y - a‖) ^ (d - 2)) {a}ᶜ := by
    refine ((superharmonicOn_const 1 _).min (harmonicOnNhd_div_norm_sub_pow (by omega) a
      s).superharmonicOn isOpen_compl_singleton).congr isOpen_compl_singleton fun y hy ↦ ?_
    have hpos : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
    rcases le_total s ‖y - a‖ with h | h
    · simp only [max_eq_right h, min_eq_right
        (pow_le_one₀ (div_nonneg hs.le hpos.le) ((div_le_one hpos).2 h))]
    · simp only [max_eq_left h, div_self hs.ne', one_pow,
        min_eq_left (one_le_pow₀ ((one_le_div hpos).2 h))]
  have h3 : ball a s ∪ {a}ᶜ = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    rcases eq_or_ne y a with rfl | hy
    · exact Or.inl (mem_ball_self hs)
    · exact Or.inr hy
  exact h3 ▸ h1.union h2 isOpen_ball isOpen_compl_singleton

/-- **Proposition 1**, for balls whose complement is a region: if `∑ (rₙ / |cₙ|)^(d-2)` converges,
the balls are avoidable. The balls may overlap, and they need not be locally finite. -/
theorem avoidableFrom_of_summable (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hcl : IsClosed (ballUnion c r)) (hconn : IsPreconnected (ballUnion c r)ᶜ)
    (h0 : (0 : Space d) ∉ ballUnion c r) (hs : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)) :
    AvoidableFrom (ballUnion c r) 0 := by
  set a : ι → ℝ := fun n ↦ (r n / ‖c n‖) ^ (d - 2)
  -- a tail of the series with sum less than `1 / 2`
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero a).eventually_lt_const
    (show (0 : ℝ) < 1 / 2 by norm_num)).exists
  set σ := ∑' n : {n // n ∉ F}, a n.val
  have h0n : ∀ n, r n < ‖c n‖ := fun n ↦ by
    have : (0 : Space d) ∉ closedBall (c n) (r n) := fun h ↦ h0 (mem_iUnion.2 ⟨n, h⟩)
    simpa using this
  -- choose a large radius
  have hsmall : ∀ᶠ T in atTop, ∑ n ∈ F, (r n / (T - ‖c n‖)) ^ (d - 2) < 1 / 2 - σ := by
    have h1 : Tendsto (fun T : ℝ ↦ ∑ n ∈ F, (r n / (T - ‖c n‖)) ^ (d - 2)) atTop
        (𝓝 (∑ _ ∈ F, (0 : ℝ) ^ (d - 2))) :=
      tendsto_finsetSum _ fun n _ ↦ (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ (-‖c n‖) tendsto_id)).pow _
    rw [Finset.sum_eq_zero fun n _ ↦ zero_pow (by omega)] at h1
    exact h1.eventually_lt_const (by linarith)
  have hfar : ∀ᶠ T in atTop, ∀ n ∈ F, ‖c n‖ + r n < T :=
    (eventually_all_finset F).2 fun n _ ↦ eventually_gt_atTop _
  obtain ⟨T, hTsmall, hTfar, hT⟩ := (hsmall.and (hfar.and (eventually_gt_atTop 0))).exists
  -- a point on the sphere where the tail of the series of the truncated kernels is small
  have hk0 : ∀ n, (r n / max (r n) ‖0 - c n‖) ^ (d - 2) = a n := fun n ↦ by
    rw [zero_sub, norm_neg, max_eq_right (h0n n).le]
  obtain ⟨x₀, hx₀T, hx₀⟩ := exists_mem_sphere_forall_sum_le (by omega)
    (fun n : {n // n ∉ F} ↦ superharmonicOn_div_max_norm_sub_pow hd (c n) (hr n))
    (fun n x ↦ pow_nonneg (div_nonneg (hr n).le ((hr n).le.trans (le_max_left _ _))) _)
    (by simp only [hk0]; exact hs.subtype _) hT
  simp only [hk0] at hx₀
  -- `x₀` lies in none of the balls
  have htail : ∀ n ∉ F, r n < ‖x₀ - c n‖ := by
    intro n hn
    have h1 := hx₀ {⟨n, hn⟩}
    rw [Finset.sum_singleton] at h1
    by_contra! h2
    rw [max_eq_left h2, div_self (hr n).ne', one_pow] at h1
    linarith
  have hhead : ∀ n ∈ F, T - ‖c n‖ ≤ ‖x₀ - c n‖ ∧ r n < T - ‖c n‖ := fun n hn ↦
    ⟨mem_sphere_zero_iff_norm.1 hx₀T ▸ norm_sub_norm_le _ _, by linarith [hTfar n hn]⟩
  have hx₀A : x₀ ∉ ballUnion c r := by
    simp only [ballUnion, mem_iUnion, not_exists, mem_closedBall, dist_eq_norm, not_le]
    intro n
    by_cases hn : n ∈ F
    · exact (hhead n hn).2.trans_le (hhead n hn).1
    · exact htail n hn
  -- the sum at `x₀` is less than `1`
  set b : ι → ℝ := fun n ↦ (r n / ‖x₀ - c n‖) ^ (d - 2) with hb
  have hbound : ∀ u : Finset {n // n ∉ F}, ∑ n ∈ u, b n.val ≤ σ := fun u ↦
    le_of_eq_of_le (Finset.sum_congr rfl fun n _ ↦ by
      rw [hb, max_eq_right (htail n.val n.property).le]) (hx₀ u)
  have hsbt : Summable fun n : {n // n ∉ F} ↦ b n.val := summable_of_sum_le
    (fun n ↦ pow_nonneg (div_nonneg (hr n).le (norm_nonneg _)) _) hbound
  have hhead_le : ∑ n ∈ F, b n ≤ ∑ n ∈ F, (r n / (T - ‖c n‖)) ^ (d - 2) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have h1 : 0 < T - ‖c n‖ := (hr n).trans (hhead n hn).2
    exact pow_le_pow_left₀ (div_nonneg (hr n).le (norm_nonneg _))
      (div_le_div_of_nonneg_left (hr n).le h1 (hhead n hn).1) _
  have hW : ∑' n, b n < 1 := by
    have h1 := (F.summable_compl_iff.1 hsbt).sum_add_tsum_subtype_compl F
    have h2 : ∑' n : {n // n ∉ F}, b n.val ≤ σ := hsbt.tsum_le_of_sum_le hbound
    linarith
  -- conclusion
  have hsup := isSupersolution_tsum hd hr hcl h0 (by simpa only [zero_sub, norm_neg] using hs)
  have hmem : x₀ ∈ univ \ ballUnion c r := ⟨mem_univ _, hx₀A⟩
  have hΩ : univ \ ballUnion c r = (ballUnion c r)ᶜ := (compl_eq_univ_sdiff _).symm
  exact harmonicMeasure_lt_one_of_isPreconnected (by omega) (hΩ ▸ hcl.isOpen_compl)
    (hΩ ▸ hconn) hmem ⟨mem_univ _, h0⟩ ((harmonicMeasure_le hsup hmem).trans_lt hW)

/-- **Proposition 1.** Let `d ≥ 3`. If `∑ (rₙ / |cₙ|)^(d-2) < ∞`, then the collection of
(disjoint, locally finite) closed balls is avoidable. -/
theorem proposition1 (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n))
    (hs : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)) : AvoidableFrom (ballUnion c r) 0 :=
  avoidableFrom_of_summable hd h.pos (isClosed_ballUnion hfin)
    (isPreconnected_compl_ballUnion (by omega) h.pos h.disjoint hfin)
    h.zero_notMem_ballUnion hs

end UB
