/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Superharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.Harnack.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Addendum: the union of two avoidable sets is avoidable

Lemma 3 and Proposition 3 (due to J.-P. Rosay), for arbitrary closed sets.

## Implementation notes

The paper's condition `u ≡ 1` quasi-everywhere on the boundary is replaced by upper functions, so
no capacity is needed.

In the statement of `UB.lemma3` the radius `R` is a natural number (this is how `∃ R₀ > 0`
elaborates); the proof holds for all large real radii, which is the private `lemma3_aux` used in
Proposition 3.

The set of directions in Lemma 3 need not be shown to be measurable: the
proof gives a closed subset of it with the required measure, which is also what Proposition 3 uses.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {A B : Set (Space d)} {p q x : Space d}

/-- A function harmonic in a ball, continuous on the closed ball and with boundary values in
`[0, b]` takes its values in `[0, b]`. -/
private lemma mem_Icc_of_harmonicOnNhd_ball (hd : d ≠ 0) {R b : ℝ} (hR : R ≠ 0)
    {H : Space d → ℝ} (hH : HarmonicOnNhd H (ball 0 R)) (hHc : ContinuousOn H (closedBall 0 R))
    (hbd : ∀ z ∈ sphere (0 : Space d) R, H z ∈ Icc 0 b) : ∀ x ∈ ball 0 R, H x ∈ Icc 0 b := by
  have hlim : ∀ z ∈ frontier (ball (0 : Space d) R), Tendsto H (𝓝[ball 0 R] z) (𝓝 (H z)) := by
    intro z hz
    rw [frontier_ball 0 hR] at hz
    exact (hHc z (sphere_subset_closedBall hz)).mono ball_subset_closedBall
  intro x hx
  constructor
  · refine SuperharmonicOn.le_of_frontier (h := fun _ ↦ 0) hd isOpen_ball isBounded_ball
      hH.superharmonicOn (harmonicOnNhd_const 0) (fun z hz δ hδ ↦ ?_) x hx
    have h0 := (hbd z (by rwa [frontier_ball 0 hR] at hz)).1
    filter_upwards [(hlim z hz).eventually_const_lt (show -δ < H z by linarith)] with y hy
    linarith
  · refine SuperharmonicOn.le_of_frontier (v := fun _ ↦ b) hd isOpen_ball isBounded_ball
      (harmonicOnNhd_const b).superharmonicOn hH (fun z hz δ hδ ↦ ?_) x hx
    have hb := (hbd z (by rwa [frontier_ball 0 hR] at hz)).2
    filter_upwards [(hlim z hz).eventually_lt_const (show H z < b + δ by linarith)] with y hy
    exact hy.le

/-- **Lemma 3**, with a closed set of directions. -/
private lemma lemma3_aux (hd : 3 ≤ d) (hA : IsClosed A) (hp : p ∉ A) (hav : AvoidableFrom A p) :
    ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∃ Z : Set (sphere (0 : Space d) 1), IsClosed Z ∧
      Z ⊆ {θ | R • (θ : Space d) ∉ A ∧ harmonicMeasure univ A (R • (θ : Space d)) ≤ 1 / 4} ∧
      3 / 4 * (volume : Measure (Space d)).toSphere.real univ <
        (volume : Measure (Space d)).toSphere.real Z := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hd0 : d ≠ 0 := by omega
  have hcompl : univ \ A = Aᶜ := (compl_eq_univ_sdiff A).symm
  have hU : IsOpen (univ \ A) := hcompl ▸ hA.isOpen_compl
  obtain ⟨q, hq, hωq⟩ := exists_harmonicMeasure_lt (D := univ) (A := A) hU ⟨trivial, hp⟩ hav
    (η := 1 / 32) (by norm_num)
  obtain ⟨v, hv, hvq⟩ := exists_isSupersolution_lt hq hωq
  have hvc : ∀ z ∉ A, ContinuousAt v z := by
    intro z hz
    have h := hv.superharmonicOn.continuousOn
    rw [hcompl] at h
    exact h.continuousAt (hA.isOpen_compl.mem_nhds hz)
  -- the choice of `R₀`
  have hratio : Tendsto (fun R : ℝ ↦ ((R - ‖q‖ - 1) / (R - 2 * ‖q‖ - 1)) ^ d) atTop (𝓝 1) := by
    have hden : Tendsto (fun R : ℝ ↦ R - 2 * ‖q‖ - 1) atTop atTop := by
      simp only [sub_eq_add_neg]
      exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)
    have h1 : Tendsto (fun R : ℝ ↦ 1 + ‖q‖ / (R - 2 * ‖q‖ - 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
    rw [add_zero] at h1
    have h2 : Tendsto (fun R : ℝ ↦ (R - ‖q‖ - 1) / (R - 2 * ‖q‖ - 1)) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [hden.eventually_gt_atTop 0] with R hR
      rw [eq_div_iff hR.ne', add_mul, div_mul_cancel₀ _ hR.ne']
      ring
    simpa using h2.pow d
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 ((hratio.eventually_lt_const one_lt_two).and
    (eventually_gt_atTop (2 * ‖q‖ + 1)))
  refine ⟨max R₁ 1, lt_max_of_lt_right one_pos, fun R hR ↦ ?_⟩
  obtain ⟨hr2, hRq⟩ := hR₁ R ((le_max_left _ _).trans hR)
  have hq0 := norm_nonneg q
  have hR0 : 0 < R := by linarith
  -- the open set of bad directions
  set W : Set (Space d) := {x | x ∈ A ∨ 1 / 4 < v x}
  have hW : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
    by_cases hxA : x ∈ A
    · have h := eventually_nhdsWithin_iff.1 (hv.boundary x hxA (1 / 2) (by norm_num))
      filter_upwards [h] with y hy
      by_cases hyA : y ∈ A
      · exact Or.inl hyA
      · exact Or.inr (lt_of_lt_of_le (by norm_num) (hy ⟨trivial, hyA⟩))
    · filter_upwards [(hvc x hxA).eventually_const_lt (hx.resolve_left hxA)] with y hy
      exact Or.inr hy
  set φ : sphere (0 : Space d) 1 → Space d := fun θ ↦ R • (θ : Space d) with hφdef
  have hφ : Continuous φ := continuous_subtypeVal.const_smul R
  have hφs : ∀ θ, φ θ ∈ sphere (0 : Space d) R := by
    intro θ
    simp [hφdef, norm_smul, abs_of_pos hR0]
  set G : Set (sphere (0 : Space d) 1) := φ ⁻¹' W
  have hG : IsOpen G := hW.preimage hφ
  set μ := (volume : Measure (Space d)).toSphere
  have hN : 0 < μ.real univ := (volume : Measure (Space d)).toSphere_real_univ_pos
  set B : ℝ := ((R - ‖q‖ - 1) / (R - 2 * ‖q‖ - 1)) ^ d * μ.real univ / 8 with hBdef
  -- every compact set of bad directions is small
  have hk : ∀ k ⊆ G, IsCompact k → μ.real k ≤ B := by
    intro k hkG hk
    have hdisj : Disjoint (sphere (0 : Space d) R ∩ Wᶜ) (φ '' k) := by
      refine Set.disjoint_left.2 fun z hz ↦ ?_
      rintro ⟨θ, hθ, rfl⟩
      exact hz.2 (hkG hθ)
    obtain ⟨g, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_sphere.inter hW.isClosed_compl) (hk.image hφ).isClosed hdisj
    obtain ⟨H, hH, hHc, hHg⟩ :=
      TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere (c := (0 : Space d))
        (r := R) (g := fun x ↦ g x / 4) (g.continuous.div_const 4).continuousOn
    have hHbd : ∀ z ∈ sphere (0 : Space d) R, H z ∈ Icc 0 (1 / 4) := by
      intro z hz
      rw [hHg hz]
      have h := hg01 z
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hHball := mem_Icc_of_harmonicOnNhd_ball hd0 hR0.ne' hH hHc hHbd
    -- `H ≤ v` outside `A`
    have hHv : ∀ x ∈ ball 0 R \ A, H x ≤ v x := by
      have hUo : IsOpen (ball (0 : Space d) R \ A) := isOpen_ball.sdiff hA
      have hUA : ball (0 : Space d) R \ A ⊆ univ \ A := sdiff_subset_sdiff_left (subset_univ _)
      refine SuperharmonicOn.le_of_frontier hd0 hUo (isBounded_ball.subset sdiff_subset)
        (hv.superharmonicOn.mono hUA) (hH.mono sdiff_subset) fun z hz δ hδ ↦ ?_
      rw [hUo.frontier_eq] at hz
      have hzR : z ∈ closedBall (0 : Space d) R :=
        (closure_mono sdiff_subset).trans closure_ball_subset_closedBall hz.1
      by_cases hzA : z ∈ A
      · filter_upwards [nhdsWithin_mono z hUA (hv.boundary z hzA δ hδ), self_mem_nhdsWithin]
          with y hy hyU
        linarith [(hHball y hyU.1).2]
      · have hzs : z ∈ sphere (0 : Space d) R := by
          refine mem_sphere.2 (le_antisymm hzR (not_lt.1 fun h ↦ hz.2 ⟨h, hzA⟩))
        have hzv : H z ≤ v z := by
          by_cases hzW : z ∈ W
          · have h1 := (hHbd z hzs).2
            exact h1.trans (hzW.resolve_left hzA).le
          · have h1 : g z = 0 := hg0 ⟨hzs, hzW⟩
            rw [hHg hzs]
            change g z / 4 ≤ v z
            rw [h1, zero_div]
            exact hv.nonneg z ⟨trivial, hzA⟩
        have hHz : Tendsto H (𝓝[ball 0 R \ A] z) (𝓝 (H z)) :=
          (hHc z hzR).mono (sdiff_subset.trans ball_subset_closedBall)
        have hlim := hHz.sub ((hvc z hzA).continuousWithinAt (s := ball 0 R \ A))
        have hlt : H z - v z < δ := by linarith
        filter_upwards [hlim.eventually_lt_const hlt] with y hy
        linarith
    have hqR : q ∈ ball (0 : Space d) R := by
      rw [mem_ball_zero_iff]
      linarith
    have hHq : H q < 1 / 32 := (hHv q ⟨hqR, hq.2⟩).trans_lt hvq
    -- Harnack's inequality
    have hH0 : H 0 ≤ ((R - ‖q‖ - 1) / (R - 2 * ‖q‖ - 1)) ^ d * (1 / 32) := by
      have hsub : closedBall q (R - ‖q‖ - 1) ⊆ ball (0 : Space d) R := by
        refine closedBall_subset_ball' ?_
        rw [dist_zero_right]
        linarith
      have h := (hH.mono hsub).le_div_pow_mul_of_nonneg
        (fun z hz ↦ (hHball z (hsub (ball_subset_closedBall hz))).1)
        (show 0 < R - 2 * ‖q‖ - 1 by linarith) (x := 0)
        (by rw [dist_zero_left]; linarith)
      rw [finrank_euclideanSpace_fin] at h
      refine h.trans (mul_le_mul_of_nonneg_left hHq.le (pow_nonneg (div_nonneg ?_ ?_) _))
      · linarith
      · linarith
    -- the mean value property
    have hmean := hH.integral_toSphere_eq_of_continuousOn (μ := volume) hHc hR0
    simp only [zero_add, smul_eq_mul] at hmean
    have hle : μ.real k * (1 / 4) ≤ ∫ θ, H (φ θ) ∂μ := by
      rw [← smul_eq_mul, ← integral_indicator_const _ hk.isClosed.measurableSet]
      refine integral_mono ((integrable_const _).indicator hk.isClosed.measurableSet)
        ((hHc.comp_continuous hφ fun θ ↦
          sphere_subset_closedBall (hφs θ)).integrable_of_hasCompactSupport
          (.of_compactSpace _)) fun θ ↦ ?_
      rw [hHg (hφs θ)]
      by_cases hθ : θ ∈ k
      · have h1 : g (φ θ) = 1 := hg1 (mem_image_of_mem φ hθ)
        simp [indicator_of_mem hθ, h1]
      · rw [indicator_of_notMem hθ]
        exact div_nonneg (hg01 _).1 (by norm_num)
    have h2 : μ.real univ * H 0 ≤
        μ.real univ * (((R - ‖q‖ - 1) / (R - 2 * ‖q‖ - 1)) ^ d * (1 / 32)) :=
      mul_le_mul_of_nonneg_left hH0 hN.le
    change ∫ θ, H (φ θ) ∂μ = μ.real univ * H 0 at hmean
    rw [hBdef]
    linarith
  have hB : B < μ.real univ / 4 := by
    have h := mul_lt_mul_of_pos_right hr2 hN
    rw [hBdef]
    linarith
  have hGB : μ G ≤ ENNReal.ofReal B := by
    rw [hG.measure_eq_iSup_isCompact μ]
    refine iSup₂_le fun k hkG ↦ iSup_le fun hkc ↦ ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hk k hkG hkc)
  have hGB' : μ.real G ≤ B := by
    have hB0 : 0 ≤ B := by
      have h := hk ∅ (empty_subset _) isCompact_empty
      simpa using h
    exact ENNReal.toReal_le_of_le_ofReal hB0 hGB
  refine ⟨Gᶜ, hG.isClosed_compl, fun θ hθ ↦ ?_, ?_⟩
  · have hθ' : φ θ ∉ A ∧ v (φ θ) ≤ 1 / 4 := by
      refine ⟨fun h ↦ hθ (Or.inl h), not_lt.1 fun h ↦ hθ (Or.inr h)⟩
    exact ⟨hθ'.1, (harmonicMeasure_le hv ⟨trivial, hθ'.1⟩).trans hθ'.2⟩
  · rw [measureReal_compl hG.measurableSet]
    linarith

/-- **Lemma 3.** Let `A` be a closed set, avoidable from some point. For all large `R`, the points
`x` of the sphere `S(0, R)` outside `A` at which the harmonic measure of `A` is at most `1/4` fill
more than three quarters of the area of the sphere. (The sphere is parametrised by the unit sphere,
and `volume.toSphere` is its surface measure.) -/
theorem lemma3 (hd : 3 ≤ d) (hA : IsClosed A) (hp : p ∉ A) (hav : AvoidableFrom A p) :
    ∃ R₀ > 0, ∀ R ≥ R₀,
      3 / 4 * (volume : Measure (Space d)).toSphere.real univ <
        (volume : Measure (Space d)).toSphere.real
          {θ | R • (θ : Space d) ∉ A ∧ harmonicMeasure univ A (R • (θ : Space d)) ≤ 1 / 4} := by
  obtain ⟨R₀, hR₀, h⟩ := lemma3_aux hd hA hp hav
  refine ⟨⌈R₀⌉₊, Nat.ceil_pos.2 hR₀, fun R hR ↦ ?_⟩
  obtain ⟨Z, -, hZ, hZμ⟩ := h R (Nat.ceil_le.1 hR)
  simp only [Nat.cast_smul_eq_nsmul] at hZ
  exact hZμ.trans_le (measureReal_mono hZ)

/-- **Proposition 3.** If the closed sets `A` and `B` are avoidable and `ℝᵈ \ (A ∪ B)` is connected,
then `A ∪ B` is avoidable, from every point outside it. -/
theorem proposition3 (hd : 3 ≤ d) (hA : IsClosed A) (hB : IsClosed B)
    (hconn : IsPreconnected (A ∪ B)ᶜ) (hp : p ∉ A) (hAp : AvoidableFrom A p) (hq : q ∉ B)
    (hBq : AvoidableFrom B q) (hx : x ∉ A ∪ B) : AvoidableFrom (A ∪ B) x := by
  obtain ⟨R₁, -, h₁⟩ := lemma3_aux hd hA hp hAp
  obtain ⟨R₂, -, h₂⟩ := lemma3_aux hd hB hq hBq
  set R := max R₁ R₂
  obtain ⟨X, -, hXA, hXμ⟩ := h₁ R (le_max_left _ _)
  obtain ⟨Y, hY, hYB, hYμ⟩ := h₂ R (le_max_right _ _)
  set μ := (volume : Measure (Space d)).toSphere
  have hXY : (X ∩ Y).Nonempty := by
    rw [← not_disjoint_iff_nonempty_inter]
    intro h
    have h1 := measureReal_union (μ := μ) h hY.measurableSet
    have h2 : μ.real (X ∪ Y) ≤ μ.real univ := measureReal_mono (subset_univ _)
    have h3 : 0 ≤ μ.real univ := measureReal_nonneg
    linarith
  obtain ⟨θ, hθX, hθY⟩ := hXY
  obtain ⟨hθA, hωA⟩ := hXA hθX
  obtain ⟨hθB, hωB⟩ := hYB hθY
  set p' : Space d := R • (θ : Space d)
  have hp' : p' ∈ univ \ (A ∪ B) := ⟨trivial, fun h ↦ h.elim hθA hθB⟩
  have hcompl : univ \ (A ∪ B) = (A ∪ B)ᶜ := (compl_eq_univ_sdiff _).symm
  have hU : IsOpen (univ \ (A ∪ B)) := hcompl ▸ (hA.union hB).isOpen_compl
  obtain ⟨vA, hvA, hvAp⟩ := exists_isSupersolution_lt (D := univ) (A := A) (x := p')
    ⟨trivial, hθA⟩ (t := 3 / 8) (hωA.trans_lt (by norm_num))
  obtain ⟨vB, hvB, hvBp⟩ := exists_isSupersolution_lt (D := univ) (A := B) (x := p')
    ⟨trivial, hθB⟩ (t := 3 / 8) (hωB.trans_lt (by norm_num))
  have hω : harmonicMeasure univ (A ∪ B) p' < 1 :=
    (harmonicMeasure_le (hvA.add_union hvB hU) hp').trans_lt (by linarith)
  exact harmonicMeasure_lt_one_of_isPreconnected (by omega) hU (hcompl ▸ hconn) hp'
    ⟨trivial, hx⟩ hω

end UB
