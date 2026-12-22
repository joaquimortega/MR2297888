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
  have hΩ : univ \ ballUnion c r = (ballUnion c r)ᶜ := (compl_eq_univ_sdiff _).symm
  have hcA : ∀ n, c n ∈ ballUnion c r := fun n ↦
    mem_iUnion.2 ⟨n, mem_closedBall_self (hr n).le⟩
  have hs' : Summable fun n ↦ r n ^ (d - 2) / ‖p - c n‖ ^ (d - 2) := by
    simpa only [div_pow] using hs
  have hharm : HarmonicOnNhd (fun x ↦ ∑' n, (r n / ‖x - c n‖) ^ (d - 2)) (ballUnion c r)ᶜ := by
    simp only [div_pow]
    exact harmonicOnNhd_tsum_div_norm_sub_pow (by omega) hcl.isOpen_compl
      (fun n hn ↦ hn (hcA n)) (fun n ↦ pow_nonneg (hr n).le _)
      (fun n h ↦ hp (by rw [h]; exact hcA n)) hs'
  have hnonneg : ∀ (x : Space d) n, 0 ≤ (r n / ‖x - c n‖) ^ (d - 2) := fun x n ↦
    pow_nonneg (div_nonneg (hr n).le (norm_nonneg _)) _
  refine ⟨hΩ ▸ hharm.superharmonicOn, fun x _ ↦ tsum_nonneg (hnonneg x), fun ξ hξ δ hδ ↦ ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hξ
  rw [hΩ]
  rcases eq_or_ne ξ (c n) with rfl | hne
  · -- the centre is an interior point of the balls
    have h1 : ∀ᶠ x in 𝓝 (c n), x ∈ ballUnion c r :=
      mem_of_superset (closedBall_mem_nhds _ (hr n)) (subset_iUnion (fun m ↦
        closedBall (c m) (r m)) n)
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx'
    exact absurd hx hx'
  have hpos : 0 < ‖ξ - c n‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hval : 1 ≤ (r n / ‖ξ - c n‖) ^ (d - 2) := by
    refine one_le_pow₀ ((one_le_div hpos).2 ?_)
    rwa [← dist_eq_norm]
  have hcont : ContinuousAt (fun x ↦ (r n / ‖x - c n‖) ^ (d - 2)) ξ :=
    (continuousAt_const.div (continuousAt_id.sub continuousAt_const).norm hpos.ne').pow _
  have h1 : ∀ᶠ x in 𝓝 ξ, 1 - δ < (r n / ‖x - c n‖) ^ (d - 2) :=
    hcont.eventually_const_lt (by linarith)
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxΩ
  have hsx : Summable fun m ↦ (r m / ‖x - c m‖) ^ (d - 2) := by
    simp only [div_pow]
    exact summable_div_norm_sub_pow hcl.isOpen_compl (fun m hm ↦ hm (hcA m))
      (fun m ↦ pow_nonneg (hr m).le _) (fun m h ↦ hp (by rw [h]; exact hcA m)) hs' hxΩ
  exact hx.le.trans (hsx.le_tsum n fun m _ ↦ hnonneg x m)

/-- **Proposition 1**, for balls whose complement is a region: if `∑ (rₙ / |cₙ|)^(d-2)` converges,
the balls are avoidable. The balls may overlap, and they need not be locally finite. -/
theorem avoidableFrom_of_summable (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hcl : IsClosed (ballUnion c r)) (hconn : IsPreconnected (ballUnion c r)ᶜ)
    (h0 : (0 : Space d) ∉ ballUnion c r) (hs : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)) :
    AvoidableFrom (ballUnion c r) 0 := by
  classical
  set a : ι → ℝ := fun n ↦ (r n / ‖c n‖) ^ (d - 2) with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ pow_nonneg (div_nonneg (hr n).le (norm_nonneg _)) _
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
  -- the truncated kernels
  set k : ι → Space d → ℝ := fun n y ↦ (r n / max (r n) ‖y - c n‖) ^ (d - 2) with hk
  have hmax : ∀ n (y : Space d), 0 < max (r n) ‖y - c n‖ := fun n y ↦
    (hr n).trans_le (le_max_left _ _)
  have hkcont : ∀ n, Continuous (k n) := fun n ↦
    (continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm)
      fun y ↦ (hmax n y).ne').pow _
  have hone : SuperharmonicOn (fun _ : Space d ↦ (1 : ℝ)) univ := by
    simpa using (isSupersolution_one (d := d) univ ∅).superharmonicOn
  have hksup : ∀ n, SuperharmonicOn (k n) univ := by
    intro n
    have h1 : SuperharmonicOn (k n) (ball (c n) (r n)) := by
      refine (hone.mono (subset_univ _)).congr isOpen_ball fun y hy ↦ ?_
      rw [mem_ball, dist_eq_norm] at hy
      simp only [hk, max_eq_left hy.le, div_self (hr n).ne', one_pow]
    have h2 : SuperharmonicOn (k n) {c n}ᶜ := by
      have hop : IsOpen ({c n}ᶜ : Set (Space d)) := isOpen_compl_singleton
      refine ((hone.mono (subset_univ _)).min (harmonicOnNhd_div_norm_sub_pow (by omega) (c n)
        (r n)).superharmonicOn hop).congr hop fun y hy ↦ ?_
      have hpos : 0 < ‖y - c n‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
      rcases le_total (r n) ‖y - c n‖ with h | h
      · have : (r n / ‖y - c n‖) ^ (d - 2) ≤ 1 :=
          pow_le_one₀ (div_nonneg (hr n).le hpos.le) ((div_le_one hpos).2 h)
        simp only [hk, max_eq_right h, min_eq_right this]
      · have : 1 ≤ (r n / ‖y - c n‖) ^ (d - 2) := one_le_pow₀ ((one_le_div hpos).2 h)
        simp only [hk, max_eq_left h, div_self (hr n).ne', one_pow, min_eq_left this]
    have h3 : ball (c n) (r n) ∪ {c n}ᶜ = univ := by
      refine eq_univ_of_forall fun y ↦ ?_
      rcases eq_or_ne y (c n) with rfl | h
      · exact Or.inl (mem_ball_self (hr n))
      · exact Or.inr h
    exact h3 ▸ h1.union h2 isOpen_ball isOpen_compl_singleton
  have hk0 : ∀ n, k n 0 = a n := fun n ↦ by
    simp only [hk, ha, zero_sub, norm_neg, max_eq_right (h0n n).le]
  -- a point on the sphere where the tail is small
  set Z : Finset ι → Set (Space d) := fun G ↦
    sphere 0 T ∩ {x | ∑ n ∈ G with n ∉ F, k n x ≤ σ}
  have hZclosed : ∀ G, IsClosed (Z G) := fun G ↦
    isClosed_sphere.inter
      (isClosed_le (continuous_finsetSum _ fun n _ ↦ hkcont n) continuous_const)
  have hZcompact : ∀ G, IsCompact (Z G) := fun G ↦
    (isCompact_sphere _ _).of_isClosed_subset (hZclosed G) inter_subset_left
  have hsa : Summable fun n : {n // n ∉ F} ↦ a n.val := hs.subtype _
  have hZne : ∀ G, (Z G).Nonempty := by
    intro G
    set H := G.filter fun n ↦ n ∉ F
    set v : Space d → ℝ := fun x ↦ ∑ n ∈ H, k n x
    have hvcont : Continuous v := continuous_finsetSum _ fun n _ ↦ hkcont n
    have hvsup : SuperharmonicOn v univ :=
      SuperharmonicOn.sum H (fun n _ ↦ hksup n) isOpen_univ
    have : Nontrivial (Space d) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : Space d) T).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 hT.le) hvcont.continuousOn
    have hcomp : ∀ x ∈ ball (0 : Space d) T, v z ≤ v x := by
      have hconst : HarmonicOnNhd (fun _ : Space d ↦ v z) (ball 0 T) := fun x _ ↦
        harmonicAt_const _
      refine (hvsup.mono (subset_univ _)).le_of_frontier (by omega) isOpen_ball
        isBounded_ball hconst fun y hy δ hδ ↦ ?_
      rw [frontier_ball _ hT.ne'] at hy
      have h1 : v z ≤ v y := hmin hy
      have h2 : ∀ᶠ x in 𝓝 y, v z - δ < v x :=
        hvcont.continuousAt.eventually_const_lt (by linarith)
      filter_upwards [h2.filter_mono nhdsWithin_le_nhds] with x hx
      linarith
    have h1 : v 0 ≤ σ := by
      have h2 : v 0 = ∑ n ∈ G.subtype (fun n ↦ n ∉ F), a n.val := by
        rw [Finset.sum_subtype_eq_sum_filter]
        exact Finset.sum_congr rfl fun n _ ↦ hk0 n
      rw [h2]
      exact hsa.sum_le_tsum _ fun n _ ↦ ha0 _
    exact ⟨z, hz, (hcomp 0 (mem_ball_self hT)).trans h1⟩
  have hZdir : Directed (· ⊇ ·) Z := by
    intro G₁ G₂
    have hmono : ∀ G G' : Finset ι, G ⊆ G' → Z G' ⊆ Z G := by
      refine fun G G' h x hx ↦ ⟨hx.1, ?_⟩
      have h' : ∑ n ∈ G' with n ∉ F, k n x ≤ σ := hx.2
      change ∑ n ∈ G with n ∉ F, k n x ≤ σ
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h)
        fun n _ _ ↦ ?_).trans h'
      exact pow_nonneg (div_nonneg (hr n).le (hmax n x).le) _
    exact ⟨G₁ ∪ G₂, hmono _ _ Finset.subset_union_left, hmono _ _ Finset.subset_union_right⟩
  obtain ⟨x₀, hx₀⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z hZdir
    hZne hZcompact hZclosed
  rw [mem_iInter] at hx₀
  have hx₀norm : ‖x₀‖ = T := mem_sphere_zero_iff_norm.1 (hx₀ ∅).1
  -- `x₀` lies in none of the balls of the tail
  have htail : ∀ n ∉ F, r n < ‖x₀ - c n‖ := by
    intro n hn
    have h1 := (hx₀ {n}).2
    rw [mem_ofPred_eq, Finset.filter_singleton, ite_eq_left hn, Finset.sum_singleton] at h1
    by_contra! h2
    simp only [hk, max_eq_left h2, div_self (hr n).ne', one_pow] at h1
    linarith
  have hhead : ∀ n ∈ F, T - ‖c n‖ ≤ ‖x₀ - c n‖ ∧ r n < T - ‖c n‖ := by
    intro n hn
    refine ⟨hx₀norm ▸ norm_sub_norm_le _ _, ?_⟩
    linarith [hTfar n hn]
  have hx₀A : x₀ ∉ ballUnion c r := by
    simp only [ballUnion, mem_iUnion, not_exists, mem_closedBall, dist_eq_norm, not_le]
    intro n
    by_cases hn : n ∈ F
    · exact (hhead n hn).2.trans_le (hhead n hn).1
    · exact htail n hn
  set b : ι → ℝ := fun n ↦ (r n / ‖x₀ - c n‖) ^ (d - 2) with hb
  have hb0 : ∀ n, 0 ≤ b n := fun n ↦ pow_nonneg (div_nonneg (hr n).le (norm_nonneg _)) _
  have hbound : ∀ u : Finset {n // n ∉ F}, ∑ n ∈ u, b n.val ≤ σ := by
    intro u
    have h1 := (hx₀ (u.map (Function.Embedding.subtype _))).2
    have h2 : ((u.map (Function.Embedding.subtype _)).filter fun n ↦ n ∉ F) =
        u.map (Function.Embedding.subtype _) := by
      refine Finset.filter_true_of_mem fun n hn ↦ ?_
      obtain ⟨m, _, rfl⟩ := Finset.mem_map.1 hn
      exact m.property
    rw [mem_ofPred_eq, h2, Finset.sum_map] at h1
    refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ ↦ ?_) h1
    simp only [hb, hk, Function.Embedding.subtype_apply,
      max_eq_right (htail n.val n.property).le]
  have hsbt : Summable fun n : {n // n ∉ F} ↦ b n.val :=
    summable_of_sum_le (fun n ↦ hb0 _) hbound
  have hsb : Summable b := F.summable_compl_iff.1 hsbt
  have hhead_le : ∑ n ∈ F, b n ≤ ∑ n ∈ F, (r n / (T - ‖c n‖)) ^ (d - 2) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have h1 : 0 < T - ‖c n‖ := (hr n).trans (hhead n hn).2
    exact pow_le_pow_left₀ (div_nonneg (hr n).le (norm_nonneg _))
      (div_le_div_of_nonneg_left (hr n).le h1 (hhead n hn).1) _
  have hW : ∑' n, b n < 1 := by
    have h1 := hsb.sum_add_tsum_subtype_compl F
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
    (hs : Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2)) : AvoidableFrom (ballUnion c r) 0 := by
  exact avoidableFrom_of_summable hd h.pos (isClosed_ballUnion hfin)
    (isPreconnected_compl_ballUnion (by omega) h.pos h.disjoint hfin)
    h.zero_notMem_ballUnion hs

end UB
