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

The set of directions in Lemma 3 need not be shown to be measurable: the proof gives a closed subset
of it with the required measure, which is also what Proposition 3 uses.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {A B : Set (Space d)} {p q x : Space d}

/-- A function harmonic in a ball, continuous on the closed ball and with boundary values in
`[0, b]` takes its values in `[0, b]`. -/
private lemma mem_Icc_of_harmonicOnNhd_ball (hd : d ≠ 0) {R b : ℝ}
    {H : Space d → ℝ} (hH : HarmonicOnNhd H (ball 0 R)) (hHc : ContinuousOn H (closedBall 0 R))
    (hbd : ∀ z ∈ sphere (0 : Space d) R, H z ∈ Icc 0 b) : ∀ x ∈ ball 0 R, H x ∈ Icc 0 b := by
  have hlim : ∀ z ∈ frontier (ball (0 : Space d) R), ContinuousWithinAt H (ball 0 R) z :=
    fun z hz ↦ (hHc z (sphere_subset_closedBall (frontier_ball_subset_sphere hz))).mono
      ball_subset_closedBall
  exact fun x hx ↦
    ⟨hH.superharmonicOn.le_of_frontier_of_continuousWithinAt (h := fun _ ↦ 0) hd isOpen_ball
        isBounded_ball (harmonicOnNhd_const 0) (fun _ _ ↦ continuousWithinAt_const) hlim
        (fun z hz ↦ (hbd z (frontier_ball_subset_sphere hz)).1) x hx,
      (superharmonicOn_const b _).le_of_frontier_of_continuousWithinAt hd isOpen_ball
        isBounded_ball hH hlim (fun _ _ ↦ continuousWithinAt_const)
        (fun z hz ↦ (hbd z (frontier_ball_subset_sphere hz)).2) x hx⟩

/-- For an upper function `v` and `t < 1`, the points of `A` and the points at which `v > t` form
an open set. -/
private lemma isOpen_setOf_mem_or_lt {v : Space d → ℝ} (hA : IsClosed A)
    (hv : IsSupersolution univ A v) {t : ℝ} (ht : t < 1) : IsOpen {x | x ∈ A ∨ t < v x} := by
  have hU : IsOpen (univ \ A) := isOpen_univ.sdiff hA
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  by_cases hxA : x ∈ A
  · filter_upwards [eventually_nhdsWithin_iff.1
      (hv.boundary x hxA ((1 - t) / 2) (by linarith))] with y hy
    by_cases hyA : y ∈ A
    · exact Or.inl hyA
    · exact Or.inr (by linarith [hy ⟨trivial, hyA⟩])
  · filter_upwards [(hv.continuousAt hU ⟨trivial, hxA⟩).eventually_const_lt
      (hx.resolve_left hxA)] with y hy
    exact Or.inr hy

/-- The constant of Harnack's inequality in `measureReal_le_of_isCompact` tends to `1`. -/
private lemma tendsto_harnack_ratio (a : ℝ) (d : ℕ) :
    Tendsto (fun R : ℝ ↦ ((R - a - 1) / (R - 2 * a - 1)) ^ d) atTop (𝓝 1) := by
  have hden : Tendsto (fun R : ℝ ↦ R - 2 * a - 1) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h1 : Tendsto (fun R : ℝ ↦ 1 + a / (R - 2 * a - 1)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
  rw [add_zero] at h1
  have h2 : Tendsto (fun R : ℝ ↦ (R - a - 1) / (R - 2 * a - 1)) atTop (𝓝 1) := by
    refine h1.congr' ?_
    filter_upwards [hden.eventually_gt_atTop 0] with R hR
    rw [eq_div_iff hR.ne', add_mul, div_mul_cancel₀ _ hR.ne']
    ring
  simpa using h2.pow d

/-- If an upper function `v` for `A` is less than `1 / 32` at `q`, then a compact set of directions
`θ` with `R θ ∈ A` or `v(R θ) > 1 / 4` has small measure. The proof compares `v` with the harmonic
function in `B(0, R)` whose boundary values are `1 / 4` at the points `R θ`. -/
private lemma measureReal_le_of_isCompact (hd : d ≠ 0) (hA : IsClosed A) {v : Space d → ℝ}
    (hv : IsSupersolution univ A v) (hq : q ∉ A) (hvq : v q < 1 / 32) {R : ℝ}
    (hRq : 2 * ‖q‖ + 1 < R) {k : Set (sphere (0 : Space d) 1)} (hk : IsCompact k)
    (hkv : ∀ θ ∈ k, R • (θ : Space d) ∈ A ∨ 1 / 4 < v (R • (θ : Space d))) :
    (volume : Measure (Space d)).toSphere.real k ≤ ((R - ‖q‖ - 1) / (R - 2 * ‖q‖ - 1)) ^ d *
      (volume : Measure (Space d)).toSphere.real univ / 8 := by
  have hq0 := norm_nonneg q
  have hR0 : 0 < R := by linarith
  have hU : IsOpen (univ \ A) := isOpen_univ.sdiff hA
  set W : Set (Space d) := {x | x ∈ A ∨ 1 / 4 < v x}
  have hW : IsOpen W := isOpen_setOf_mem_or_lt hA hv (by norm_num)
  set φ : sphere (0 : Space d) 1 → Space d := fun θ ↦ R • (θ : Space d) with hφdef
  have hφ : Continuous φ := continuous_subtypeVal.const_smul R
  have hφs : ∀ θ, φ θ ∈ sphere (0 : Space d) R := fun θ ↦ by
    simp [hφdef, norm_smul, abs_of_pos hR0]
  set μ := (volume : Measure (Space d)).toSphere
  -- the harmonic function with boundary values `g / 4`
  obtain ⟨g, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_sphere.inter hW.isClosed_compl) (hk.image hφ).isClosed
    (show Disjoint (sphere (0 : Space d) R ∩ Wᶜ) (φ '' k) by
      refine Set.disjoint_left.2 fun z hz ↦ ?_
      rintro ⟨θ, hθ, rfl⟩
      exact hz.2 (hkv θ hθ))
  obtain ⟨H, hH, hHc, hHg⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere (c := (0 : Space d))
      (r := R) (g := fun x ↦ g x / 4) (g.continuous.div_const 4).continuousOn
  have hHbd : ∀ z ∈ sphere (0 : Space d) R, H z ∈ Icc 0 (1 / 4) := by
    intro z hz
    rw [hHg hz]
    have h := hg01 z
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hHball := mem_Icc_of_harmonicOnNhd_ball hd hH hHc hHbd
  -- `H ≤ v` outside `A`
  have hHv : ∀ x ∈ ball 0 R \ A, H x ≤ v x := by
    refine hv.le_of_frontier hd hA isOpen_ball isBounded_ball (subset_univ _)
      (hH.mono sdiff_subset) (fun z _ _ δ hδ ↦ ?_) fun z hz hzA δ hδ ↦ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      linarith [(hHball y hy.1).2]
    · have hzs := frontier_ball_subset_sphere hz
      have hzv : H z ≤ v z := by
        by_cases hzW : z ∈ W
        · exact (hHbd z hzs).2.trans (hzW.resolve_left hzA).le
        · rw [hHg hzs]
          change g z / 4 ≤ v z
          rw [hg0 ⟨hzs, hzW⟩, Pi.zero_apply, zero_div]
          exact hv.nonneg z ⟨trivial, hzA⟩
      have hlim := ((hHc z (sphere_subset_closedBall hzs)).mono
        ((sdiff_subset (t := A)).trans ball_subset_closedBall)).sub
          (hv.continuousAt hU ⟨trivial, hzA⟩).continuousWithinAt
      filter_upwards [hlim.eventually_lt_const (show H z - v z < δ by linarith)] with y hy
      exact (sub_lt_iff_lt_add'.1 hy).le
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
    have hHq : H q ≤ 1 / 32 := (hHv q ⟨by rw [mem_ball_zero_iff]; linarith, hq⟩).trans hvq.le
    exact h.trans (mul_le_mul_of_nonneg_left hHq
      (pow_nonneg (div_nonneg (by linarith) (by linarith)) _))
  -- the mean value property
  have hmean := hH.integral_toSphere_eq_of_continuousOn (μ := volume) hHc hR0
  simp only [zero_add, smul_eq_mul] at hmean
  change ∫ θ, H (φ θ) ∂μ = μ.real univ * H 0 at hmean
  have hle : μ.real k * (1 / 4) ≤ ∫ θ, H (φ θ) ∂μ := by
    rw [← smul_eq_mul, ← integral_indicator_const _ hk.isClosed.measurableSet]
    refine integral_mono ((integrable_const _).indicator hk.isClosed.measurableSet)
      ((hHc.comp_continuous hφ fun θ ↦
        sphere_subset_closedBall (hφs θ)).integrable_of_hasCompactSupport
        (.of_compactSpace _)) fun θ ↦ ?_
    by_cases hθ : θ ∈ k
    · rw [indicator_of_mem hθ, hHg (hφs θ)]
      change 1 / 4 ≤ g (φ θ) / 4
      rw [hg1 (mem_image_of_mem φ hθ), Pi.one_apply]
    · rw [indicator_of_notMem hθ]
      exact (hHbd _ (hφs θ)).1
  linarith [mul_le_mul_of_nonneg_left hH0 (measureReal_nonneg (μ := μ) (s := univ))]

/-- **Lemma 3**, with a closed set of directions. -/
private lemma lemma3_aux (hd : 3 ≤ d) (hA : IsClosed A) (hp : p ∉ A) (hav : AvoidableFrom A p) :
    ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∃ Z : Set (sphere (0 : Space d) 1), IsClosed Z ∧
      Z ⊆ {θ | R • (θ : Space d) ∉ A ∧ harmonicMeasure univ A (R • (θ : Space d)) ≤ 1 / 4} ∧
      3 / 4 * (volume : Measure (Space d)).toSphere.real univ <
        (volume : Measure (Space d)).toSphere.real Z := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨q, hq, hωq⟩ := exists_harmonicMeasure_lt (D := univ) (A := A)
    (isOpen_univ.sdiff hA) ⟨trivial, hp⟩ hav (η := 1 / 32) (by norm_num)
  obtain ⟨v, hv, hvq⟩ := exists_isSupersolution_lt hq hωq
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (((tendsto_harnack_ratio ‖q‖ d).eventually_lt_const
    one_lt_two).and (eventually_gt_atTop (2 * ‖q‖ + 1)))
  refine ⟨max R₁ 1, lt_max_of_lt_right one_pos, fun R hR ↦ ?_⟩
  obtain ⟨hr2, hRq⟩ := hR₁ R ((le_max_left _ _).trans hR)
  -- the open set of bad directions
  set G : Set (sphere (0 : Space d) 1) :=
    {θ | R • (θ : Space d) ∈ A ∨ 1 / 4 < v (R • (θ : Space d))}
  have hG : IsOpen G := (isOpen_setOf_mem_or_lt hA hv (by norm_num)).preimage
    (continuous_subtypeVal.const_smul R)
  set μ := (volume : Measure (Space d)).toSphere
  have hN : 0 < μ.real univ := (volume : Measure (Space d)).toSphere_real_univ_pos
  set B : ℝ := ((R - ‖q‖ - 1) / (R - 2 * ‖q‖ - 1)) ^ d * μ.real univ / 8 with hBdef
  have hk : ∀ k ⊆ G, IsCompact k → μ.real k ≤ B := fun k hkG hk ↦
    measureReal_le_of_isCompact (by omega) hA hv hq.2 hvq hRq hk fun θ hθ ↦ hkG hθ
  have hB : B < μ.real univ / 4 := by
    rw [hBdef]
    linarith [mul_lt_mul_of_pos_right hr2 hN]
  have hGB : μ.real G ≤ B := by
    refine ENNReal.toReal_le_of_le_ofReal
      (by simpa using hk ∅ (empty_subset _) isCompact_empty) ?_
    rw [hG.measure_eq_iSup_isCompact μ]
    refine iSup₂_le fun k hkG ↦ iSup_le fun hkc ↦ ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hk k hkG hkc)
  refine ⟨Gᶜ, hG.isClosed_compl, fun θ hθ ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := not_or.1 hθ
    exact ⟨h1, (harmonicMeasure_le hv ⟨trivial, h1⟩).trans (not_lt.1 h2)⟩
  · rw [measureReal_compl hG.measurableSet]
    linarith

/-- **Lemma 3.** Let `A` be a closed set, avoidable from some point. For all large `R`, the points
`x` of the sphere `S(0, R)` outside `A` at which the harmonic measure of `A` is at most `1/4` fill
more than three quarters of the area of the sphere. (The sphere is parametrised by the unit sphere,
and `volume.toSphere` is its surface measure. The set is not shown to be measurable: its size is the
outer measure, and the proof finds a closed subset with the same lower bound.) -/
theorem lemma3 (hd : 3 ≤ d) (hA : IsClosed A) (hp : p ∉ A) (hav : AvoidableFrom A p) :
    ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀,
      3 / 4 * (volume : Measure (Space d)).toSphere.real univ <
        (volume : Measure (Space d)).toSphere.real
          {θ | R • (θ : Space d) ∉ A ∧ harmonicMeasure univ A (R • (θ : Space d)) ≤ 1 / 4} := by
  obtain ⟨R₀, hR₀, h⟩ := lemma3_aux hd hA hp hav
  refine ⟨R₀, hR₀, fun R hR ↦ ?_⟩
  obtain ⟨Z, -, hZ, hZμ⟩ := h R hR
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
