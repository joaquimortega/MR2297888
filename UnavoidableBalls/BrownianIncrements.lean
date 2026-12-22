/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Defs
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Increments of Brownian motion

Elementary facts about `UB.IsBrownianMotion`: measurability, continuity of the paths, independence
of the increments, and the local estimate `UB.exists_abs_integral_increment_sub_le` for a function
that is harmonic near the starting point.

## Implementation notes

* The local estimate uses the layer-cake route: the mean value property of `f` on balls, integrated
  over the super-level sets of the Gaussian density, at the radius `η / 2` (so that no limit of
  radii is needed). The constant is `C = 32 d² m₄`, with `m₄` the fourth moment of the standard
  Gaussian.
* `pi_gaussianReal_eq_withDensity` is proved here, since the Tau Ceti modules
  `TauCeti.Probability.Distributions.Gaussian.Pi` and `TauCeti.MeasureTheory.Measure.PiWithDensity`,
  which contain it and a more general fact, are not built in this project's package store.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace UB

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space d}

/-- The measure of a Brownian motion is a probability measure. -/
theorem IsBrownianMotion.isProbabilityMeasure (hB : IsBrownianMotion B P) :
    IsProbabilityMeasure P :=
  hB.iIndepFun.isProbabilityMeasure

/-- The position of a Brownian motion at a fixed time is almost everywhere measurable. -/
theorem IsBrownianMotion.aemeasurable (hB : IsBrownianMotion B P) (t : ℝ≥0) :
    AEMeasurable (B t) P := by
  have h : AEMeasurable (fun ω i ↦ B t ω i) P :=
    AEMeasurable.of_eval fun i ↦ (hB.isBrownianReal i).aemeasurable t
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp_aemeasurable h

/-- Almost all paths are continuous and start at the origin. -/
theorem IsBrownianMotion.ae_continuous (hB : IsBrownianMotion B P) :
    ∀ᵐ ω ∂P, Continuous (B · ω) ∧ B 0 ω = 0 := by
  have hc : ∀ᵐ ω ∂P, ∀ i, Continuous (B · ω i) := ae_all_iff.2 fun i ↦ (hB.isBrownianReal i).cont
  have h0 : ∀ᵐ ω ∂P, ∀ i, B 0 ω i = 0 :=
    ae_all_iff.2 fun i ↦ (hB.isBrownianReal i).eval_zero_ae_eq_zero
  filter_upwards [hc, h0] with ω hc h0
  refine ⟨?_, ?_⟩
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hc)
  · ext i
    simpa using h0 i

/-- The increment `B (s + δ) - B s` is independent of the values of `B` at finitely many times
`t ≤ s`. -/
theorem IsBrownianMotion.indepFun_increment (hB : IsBrownianMotion B P) (s δ : ℝ≥0)
    (T : Finset ℝ≥0) (hT : ∀ t ∈ T, t ≤ s) :
    IndepFun (fun ω ↦ B (s + δ) ω - B s ω) (fun ω (t : T) ↦ B t ω) P := by
  have := hB.isProbabilityMeasure
  set X : Fin d → Ω → ℝ := fun i ω ↦ B (s + δ) ω i - B s ω i
  set Y : Fin d → Ω → (T → ℝ) := fun i ω t ↦ B t ω i
  have mX i : AEMeasurable (X i) P :=
    ((hB.isBrownianReal i).aemeasurable _).sub ((hB.isBrownianReal i).aemeasurable _)
  have mY i : AEMeasurable (Y i) P :=
    AEMeasurable.of_eval fun t ↦ (hB.isBrownianReal i).aemeasurable _
  have hXY i : IndepFun (X i) (Y i) P :=
    ((hB.isBrownianReal i).indepFun_shift s).comp (φ := fun p : ℝ≥0 → ℝ ↦ p δ)
      (ψ := fun (q : Iic s → ℝ) (t : T) ↦ q ⟨t, hT t t.property⟩) (by fun_prop) (by fun_prop)
  have hpair : ProbabilityTheory.iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P :=
    hB.iIndepFun.comp (fun _ p ↦ (p (s + δ) - p s, fun t : T ↦ p t)) (fun _ ↦ by fun_prop)
  have hXi : ProbabilityTheory.iIndepFun X P :=
    hpair.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hYi : ProbabilityTheory.iIndepFun Y P :=
    hpair.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have key : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (AEMeasurable.of_eval mX)
      (AEMeasurable.of_eval mY), (iIndepFun_iff_map_fun_eq_pi_map mX).1 hXi,
      (iIndepFun_iff_map_fun_eq_pi_map mY).1 hYi]
    have mXY i : AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P := (mX i).prodMk (mY i)
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map mXY).1 hpair
    have h2 : (fun i ↦ P.map fun ω ↦ (X i ω, Y i ω))
        = fun i ↦ (P.map (X i)).prod (P.map (Y i)) :=
      funext fun i ↦ (indepFun_iff_map_prod_eq_prod_map_map (mX i) (mY i)).1 (hXY i)
    rw [h2] at h1
    have h3 := (measurePreserving_arrowProdEquivProdArrow ℝ (T → ℝ) (Fin d)
      (fun i ↦ P.map (X i)) (fun i ↦ P.map (Y i))).map_eq
    rw [← h3, ← h1, AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.measurable _).aemeasurable (AEMeasurable.of_eval mXY)]
    rfl
  have h := key.comp (φ := fun v : Fin d → ℝ ↦ WithLp.toLp 2 v)
    (ψ := fun (w : Fin d → T → ℝ) (t : T) ↦ WithLp.toLp 2 fun i ↦ w i t)
    (by fun_prop) (by fun_prop)
  exact h

/-- If the integrals of `h` over all balls centred at the origin with radius at most `r` vanish,
then so does the integral of `h` against a centred Gaussian weight over `B(0, r)` (layer cake). -/
private lemma setIntegral_ball_gaussian_mul_eq_zero {h : Space d → ℝ} (hh : Continuous h)
    {r c v : ℝ} (hr : 0 < r) (hc : 0 < c) (hv : 0 < v)
    (h0 : ∀ ρ, 0 < ρ → ρ ≤ r → ∫ z in ball 0 ρ, h z = 0) :
    ∫ z in ball (0 : Space d) r, c * Real.exp (-‖z‖ ^ 2 / (2 * v)) * h z = 0 := by
  set γ : Space d → ℝ := fun z ↦ c * Real.exp (-‖z‖ ^ 2 / (2 * v)) with hγ
  have hγc : Continuous γ := by fun_prop
  set F : ℝ → Space d → ℝ := fun t z ↦ {p : ℝ × Space d | p.1 < γ p.2}.indicator
    (fun p ↦ h p.2) (t, z)
  have hFint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioo 0 c)).prod (volume.restrict (ball (0 : Space d) r))) := by
    have : Function.uncurry F
        = {p : ℝ × Space d | p.1 < γ p.2}.indicator (fun p ↦ h p.2) := rfl
    rw [this]
    refine Integrable.indicator ?_ (measurableSet_lt measurable_fst
      (hγc.measurable.comp measurable_snd))
    rw [Measure.prod_restrict]
    exact ((hh.comp continuous_snd).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall (0 : Space d) r))).mono_set
        (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)
  have hleft (z : Space d) : ∫ t in Ioo 0 c, F t z = γ z * h z := by
    have h1 : (fun t ↦ F t z) = (Iio (γ z)).indicator fun _ ↦ h z := rfl
    have h2 : γ z ≤ c := by
      refine mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.2 ?_)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    have h3 : 0 ≤ γ z := by positivity
    rw [h1, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_eq_right h2,
      setIntegral_const, Real.volume_real_Ioo_of_le h3, sub_zero, smul_eq_mul]
  have hright : ∀ t ∈ Ioo 0 c, ∫ z in ball (0 : Space d) r, F t z = 0 := by
    intro t ht
    set a : ℝ := -(2 * v * Real.log (t / c)) with ha
    have hapos : 0 < a := by
      have : Real.log (t / c) < 0 :=
        Real.log_neg (div_pos ht.1 hc) ((div_lt_one hc).2 ht.2)
      rw [ha, neg_pos]
      exact mul_neg_of_pos_of_neg (by positivity) this
    have h1 : (fun z ↦ F t z) = (ball (0 : Space d) (Real.sqrt a)).indicator h := by
      ext z
      have : t < γ z ↔ z ∈ ball (0 : Space d) (Real.sqrt a) := by
        rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg z), hγ]
        simp only
        rw [mul_comm c, ← div_lt_iff₀ hc, ← Real.log_lt_iff_lt_exp (div_pos ht.1 hc),
          lt_div_iff₀ (by positivity), ha]
        constructor <;> intro h <;> linarith
      by_cases hz : t < γ z
      · rw [indicator_of_mem (this.1 hz)]
        exact indicator_of_mem (s := {p : ℝ × Space d | p.1 < γ p.2}) (a := (t, z)) hz _
      · rw [indicator_of_notMem (mt this.2 hz)]
        exact indicator_of_notMem (s := {p : ℝ × Space d | p.1 < γ p.2}) (a := (t, z)) hz _
    have h2 : ball (0 : Space d) r ∩ ball 0 (Real.sqrt a) = ball 0 (min r (Real.sqrt a)) := by
      ext z
      simp
    rw [h1, setIntegral_indicator measurableSet_ball, h2]
    exact h0 _ (lt_min hr (Real.sqrt_pos.2 hapos)) (min_le_left _ _)
  calc ∫ z in ball (0 : Space d) r, γ z * h z
      = ∫ z in ball (0 : Space d) r, ∫ t in Ioo 0 c, F t z := by simp only [hleft]
    _ = ∫ t in Ioo 0 c, ∫ z in ball (0 : Space d) r, F t z :=
        (integral_integral_swap hFint).symm
    _ = 0 := setIntegral_eq_zero_of_forall_eq_zero hright

/-- A product of centred Gaussian laws has the product of the Gaussian densities as density. -/
private lemma pi_gaussianReal_eq_withDensity {δ : ℝ≥0} (hδ : δ ≠ 0) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 δ)
      = (volume : Measure (Fin d → ℝ)).withDensity fun w ↦ ∏ i, gaussianPDF 0 δ (w i) := by
  refine Measure.pi_eq fun t ht ↦ ?_
  have hbox : MeasurableSet (univ.pi t) := MeasurableSet.univ_pi ht
  have hint : Integrable (fun w : Fin d → ℝ ↦ ∏ i, gaussianPDFReal 0 δ (w i)) :=
    Integrable.fintype_prod fun _ ↦ integrable_gaussianPDFReal 0 δ
  have h1 (w : Fin d → ℝ) : ∏ i, gaussianPDF 0 δ (w i)
      = ENNReal.ofReal (∏ i, gaussianPDFReal 0 δ (w i)) :=
    (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _).symm
  have h2 : (univ.pi t).indicator (fun w ↦ ∏ i, gaussianPDFReal 0 δ (w i))
      = fun w ↦ ∏ i, (t i).indicator (gaussianPDFReal 0 δ) (w i) := by
    ext w
    by_cases hw : w ∈ univ.pi t
    · rw [indicator_of_mem hw]
      exact Finset.prod_congr rfl fun i _ ↦
        (indicator_of_mem (mem_univ_pi.1 hw i) (gaussianPDFReal 0 δ)).symm
    · rw [indicator_of_notMem hw]
      obtain ⟨i, hi⟩ := not_forall.1 fun h ↦ hw (mem_univ_pi.2 h)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp only [withDensity_apply _ hbox, h1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (ae_of_all _ fun w ↦ Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _),
    ← integral_indicator hbox, h2, integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg fun x ↦
      indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _) x]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [integral_indicator (ht i), gaussianReal_apply_eq_integral 0 hδ]

/-- The expectation of a function of a Brownian increment is its integral against the Gaussian
density. -/
private lemma integral_increment_eq (hB : IsBrownianMotion B P) (s : ℝ≥0) {δ : ℝ≥0} (hδ : δ ≠ 0)
    {g : Space d → ℝ} (hg : Measurable g) :
    ∫ ω, g (B (s + δ) ω - B s ω) ∂P = ∫ z : Space d,
      (Real.sqrt (2 * Real.pi * δ))⁻¹ ^ d * Real.exp (-‖z‖ ^ 2 / (2 * δ)) * g z := by
  have := hB.isProbabilityMeasure
  set X : Fin d → Ω → ℝ := fun i ω ↦ B (s + δ) ω i - B s ω i
  have mX i : AEMeasurable (X i) P :=
    ((hB.isBrownianReal i).aemeasurable _).sub ((hB.isBrownianReal i).aemeasurable _)
  have hXi : iIndepFun X P :=
    hB.iIndepFun.comp (fun _ p ↦ p (s + δ) - p s) (fun _ ↦ by fun_prop)
  have hlaw i : P.map (X i) = gaussianReal 0 δ :=
    (((hB.isBrownianReal i).shift s).hasLaw_eval δ).map_eq
  have hmap : P.map (fun ω i ↦ X i ω)
      = (volume : Measure (Fin d → ℝ)).withDensity fun w ↦ ∏ i, gaussianPDF 0 δ (w i) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map mX).1 hXi]
    simp only [hlaw]
    exact pi_gaussianReal_eq_withDensity hδ
  have hprod (w : Fin d → ℝ) : (∏ i, gaussianPDF 0 δ (w i)).toReal
      = (Real.sqrt (2 * Real.pi * δ))⁻¹ ^ d
        * Real.exp (-‖WithLp.toLp 2 w‖ ^ 2 / (2 * δ)) := by
    simp only [ENNReal.toReal_prod, gaussianPDF, ENNReal.toReal_ofReal,
      gaussianPDFReal_nonneg]
    simp only [gaussianPDFReal, sub_zero, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq,
      ← Finset.sum_div, Finset.sum_neg_distrib]
  have mg : Measurable fun w : Fin d → ℝ ↦ g (WithLp.toLp 2 w) :=
    hg.comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  calc ∫ ω, g (B (s + δ) ω - B s ω) ∂P
      = ∫ w, g (WithLp.toLp 2 w) ∂P.map (fun ω i ↦ X i ω) :=
        (integral_map (AEMeasurable.of_eval mX) mg.aestronglyMeasurable).symm
    _ = ∫ w : Fin d → ℝ, (Real.sqrt (2 * Real.pi * δ))⁻¹ ^ d
          * Real.exp (-‖WithLp.toLp 2 w‖ ^ 2 / (2 * δ)) * g (WithLp.toLp 2 w) := by
        have mpdf : Measurable fun w : Fin d → ℝ ↦ ∏ i, gaussianPDF 0 δ (w i) :=
          Finset.measurable_prod _ fun i _ ↦
            (measurable_gaussianPDF 0 δ).comp (measurable_pi_apply i)
        have hlt : ∀ w : Fin d → ℝ, ∏ i, gaussianPDF 0 δ (w i) < ⊤ := fun w ↦
          ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
        rw [hmap, integral_withDensity_eq_integral_toReal_smul mpdf (ae_of_all _ hlt)]
        simp only [hprod, smul_eq_mul]
    _ = _ := (PiLp.volume_preserving_toLp (Fin d)).integral_comp
          (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
          fun z : Space d ↦ (Real.sqrt (2 * Real.pi * δ))⁻¹ ^ d
            * Real.exp (-‖z‖ ^ 2 / (2 * δ)) * g z

/-- The fourth moment of a Brownian increment. -/
private lemma integral_norm_increment_pow_four_le (hB : IsBrownianMotion B P) (s δ : ℝ≥0) :
    Integrable (fun ω ↦ ‖B (s + δ) ω - B s ω‖ ^ 4) P ∧
      ∫ ω, ‖B (s + δ) ω - B s ω‖ ^ 4 ∂P
        ≤ d ^ 2 * (∫ x, x ^ 4 ∂gaussianReal 0 1) * δ ^ 2 := by
  have hlaw i : HasLaw (fun ω ↦ B (s + δ) ω i - B s ω i) (gaussianReal 0 δ) P :=
    ((hB.isBrownianReal i).shift s).hasLaw_eval δ
  have hmom : ∫ x, x ^ 4 ∂gaussianReal 0 δ = (∫ x, x ^ 4 ∂gaussianReal 0 1) * δ ^ 2 := by
    have h1 : (gaussianReal 0 1).map (Real.sqrt δ * ·) = gaussianReal 0 δ := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      ext
      exact Real.sq_sqrt δ.coe_nonneg
    have h2 : Real.sqrt δ ^ 4 = (δ : ℝ) ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt δ.coe_nonneg]
    rw [← h1, integral_map (by fun_prop) (by fun_prop)]
    simp only [mul_pow, h2]
    rw [integral_const_mul, mul_comm]
  have hint i : Integrable (fun ω ↦ (B (s + δ) ω i - B s ω i) ^ 4) P := by
    have h1 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 δ) := by
      have := (memLp_id_gaussianReal (μ := 0) (v := δ) 4).integrable_norm_pow (p := 4) (by simp)
      refine this.congr (ae_of_all _ fun x ↦ ?_)
      simp [Even.pow_abs (show Even 4 by decide)]
    rw [← (hlaw i).map_eq] at h1
    exact h1.comp_aemeasurable (hlaw i).aemeasurable
  have hval i : ∫ ω, (B (s + δ) ω i - B s ω i) ^ 4 ∂P
      = (∫ x, x ^ 4 ∂gaussianReal 0 1) * δ ^ 2 := by
    rw [← hmom]
    exact (hlaw i).integral_comp (f := fun x : ℝ ↦ x ^ 4) (by fun_prop)
  have hle (z : Space d) : ‖z‖ ^ 4 ≤ d * ∑ i, z i ^ 4 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ z i ^ 2)
    rw [Finset.card_univ, Fintype.card_fin, ← EuclideanSpace.real_norm_sq_eq] at h1
    simpa only [← pow_mul] using h1
  have hsum : Integrable (fun ω ↦ d * ∑ i, (B (s + δ) ω i - B s ω i) ^ 4) P :=
    (integrable_finsetSum _ fun i _ ↦ hint i).const_mul _
  have mZ : AEMeasurable (fun ω ↦ B (s + δ) ω - B s ω) P :=
    (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hI : Integrable (fun ω ↦ ‖B (s + δ) ω - B s ω‖ ^ 4) P := by
    refine hsum.mono' (mZ.norm.pow_const 4).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simpa using hle (B (s + δ) ω - B s ω)
  refine ⟨hI, ?_⟩
  calc ∫ ω, ‖B (s + δ) ω - B s ω‖ ^ 4 ∂P
      ≤ ∫ ω, d * ∑ i, (B (s + δ) ω i - B s ω i) ^ 4 ∂P :=
        integral_mono hI hsum fun ω ↦ by simpa using hle (B (s + δ) ω - B s ω)
    _ = d ^ 2 * (∫ x, x ^ 4 ∂gaussianReal 0 1) * δ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
        simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **The local estimate.** If `f` is continuous, `|f| ≤ M`, and `f` is harmonic in `B(y, η)`, then
`|E f(y + B (s + δ) - B s) - f y| ≤ C M δ² / η⁴`, with `C` depending only on the dimension. -/
theorem exists_abs_integral_increment_sub_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space d},
      IsBrownianMotion B P → ∀ {f : Space d → ℝ} {M η : ℝ} {y : Space d}, Continuous f →
      (∀ x, |f x| ≤ M) → 0 < η → HarmonicOnNhd f (ball y η) → ∀ s δ : ℝ≥0,
      |∫ ω, f (y + (B (s + δ) ω - B s ω)) ∂P - f y| ≤ C * M * δ ^ 2 / η ^ 4 := by
  set m : ℝ := ∫ x, x ^ 4 ∂gaussianReal 0 1 with hm
  refine ⟨32 * d ^ 2 * m, by positivity, ?_⟩
  intro Ω _ P B hB f M η y hf hfM hη hharm s δ
  have := hB.isProbabilityMeasure
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM y)
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp
  set r : ℝ := η / 2 with hr
  have hr0 : 0 < r := half_pos hη
  set h : Space d → ℝ := fun z ↦ f (y + z) - f y with hhdef
  have hh : Continuous h := by fun_prop
  have hZ : AEMeasurable (fun ω ↦ B (s + δ) ω - B s ω) P :=
    (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hbound (z : Space d) : ‖h z‖ ≤ 2 * M := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hfM _) (hfM _))
  have hint : Integrable (fun ω ↦ h (B (s + δ) ω - B s ω)) P :=
    Integrable.of_bound (hh.comp_aestronglyMeasurable hZ.aestronglyMeasurable) (2 * M)
      (ae_of_all _ fun ω ↦ hbound _)
  have hsub : ∫ ω, f (y + (B (s + δ) ω - B s ω)) ∂P - f y
      = ∫ ω, h (B (s + δ) ω - B s ω) ∂P := by
    have h1 : Integrable (fun ω ↦ f (y + (B (s + δ) ω - B s ω))) P :=
      (hint.add (integrable_const (f y))).congr (ae_of_all _ fun ω ↦ by simp [hhdef])
    rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul]
  have hmean : ∀ ρ, 0 < ρ → ρ ≤ r → ∫ z in ball 0 ρ, h z = 0 := by
    intro ρ _ hρr
    have h1 : ∫ z in ball 0 ρ, f (y + z) = volume.real (ball y ρ) • f y := by
      have h2 := (measurePreserving_add_left volume y).setIntegral_preimage_emb
        (MeasurableEquiv.addLeft y).measurableEmbedding f (ball y ρ)
      rw [preimage_add_ball, sub_self] at h2
      rw [h2]
      refine (hharm.mono (closedBall_subset_ball ?_)).setIntegral_ball_eq
      exact hρr.trans_lt (half_lt_self hη)
    have h3 : IntegrableOn (fun z ↦ f (y + z)) (ball 0 ρ) :=
      ((by fun_prop : Continuous fun z ↦ f (y + z)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Space d) ρ)).mono_set ball_subset_closedBall
    rw [hhdef, integral_sub h3 (integrableOn_const measure_ball_lt_top.ne), h1,
      setIntegral_const, Measure.addHaar_real_ball_center, Measure.addHaar_real_ball_center,
      sub_self]
  have hin : ∫ ω, (ball 0 r).indicator h (B (s + δ) ω - B s ω) ∂P = 0 := by
    rw [integral_increment_eq hB s hδ (hh.measurable.indicator measurableSet_ball)]
    have hδ0 : (0 : ℝ) < δ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hδ)
    have h1 := setIntegral_ball_gaussian_mul_eq_zero hh hr0
      (c := (Real.sqrt (2 * Real.pi * δ))⁻¹ ^ d) (v := δ)
      (pow_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) d) hδ0 hmean
    rw [← integral_indicator measurableSet_ball] at h1
    refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans h1
    exact (indicator_mul_right (ball (0 : Space d) r)
      (fun z ↦ (Real.sqrt (2 * Real.pi * δ))⁻¹ ^ d * Real.exp (-‖z‖ ^ 2 / (2 * δ))) h).symm
  have hout : ∫ ω, h (B (s + δ) ω - B s ω) ∂P
      = ∫ ω, (ball 0 r)ᶜ.indicator h (B (s + δ) ω - B s ω) ∂P := by
    have h1 : Integrable (fun ω ↦ (ball 0 r).indicator h (B (s + δ) ω - B s ω)) P :=
      Integrable.of_bound ((hh.measurable.indicator measurableSet_ball).comp_aemeasurable
        hZ).aestronglyMeasurable (2 * M)
        (ae_of_all _ fun ω ↦ (norm_indicator_le_norm_self _ _).trans (hbound _))
    rw [indicator_compl]
    simp only [Pi.sub_apply]
    rw [integral_sub hint h1, hin, sub_zero]
  obtain ⟨h4i, h4⟩ := integral_norm_increment_pow_four_le hB s δ
  have htail (z : Space d) : ‖(ball 0 r)ᶜ.indicator h z‖ ≤ 2 * M / r ^ 4 * ‖z‖ ^ 4 := by
    by_cases hz : z ∈ (ball (0 : Space d) r)ᶜ
    · rw [indicator_of_mem hz]
      have hz' : r ≤ ‖z‖ := by simpa using hz
      refine (hbound z).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      gcongr
    · rw [indicator_of_notMem hz, norm_zero]
      positivity
  rw [hsub, hout, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h4i.const_mul _)
    (ae_of_all _ fun ω ↦ htail _)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  rw [← hm, hr]
  field_simp
  ring

/-- Brownian motion leaves every ball in probability: `P(|x + B_t| < R) → 0` as `t → ∞`. -/
theorem IsBrownianMotion.tendsto_measure_ball (hd : d ≠ 0) (hB : IsBrownianMotion B P)
    (x : Space d) (R : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ P {ω | x + B t ω ∈ ball 0 R}) atTop (𝓝 0) := by
  let i : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  have hsub (t : ℝ≥0) : {ω | x + B t ω ∈ ball 0 R} ⊆ (B t · i) ⁻¹' Ioo (-R - x i) (R - x i) := by
    intro ω hω
    have h1 : |x i + B t ω i| < R := by
      refine lt_of_le_of_lt ?_ (mem_ball_zero_iff.1 hω)
      simpa using PiLp.norm_apply_le (x + B t ω) i
    rw [abs_lt] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hle (t : ℝ≥0) (ht : t ≠ 0) : P {ω | x + B t ω ∈ ball 0 R}
      ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi * t))⁻¹ * ENNReal.ofReal (2 * R) := by
    have hlaw := (hB.isBrownianReal i).hasLaw_eval t
    refine (measure_mono (hsub t)).trans ?_
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioo, hlaw.map_eq,
      gaussianReal_apply 0 ht]
    have hlen : R - x i - (-R - x i) = 2 * R := by ring
    refine (setLIntegral_mono measurable_const fun y _ ↦ ?_).trans_eq
      (by rw [setLIntegral_const, Real.volume_Ioo, hlen])
    refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) ?_)
    refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    exact neg_nonpos.2 (sq_nonneg _)
  have hlim : Tendsto (fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.sqrt (2 * Real.pi * t))⁻¹
      * ENNReal.ofReal (2 * R)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ≥0 ↦ (Real.sqrt (2 * Real.pi * t))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        ((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop Real.two_pi_pos))
    have h2 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (2 * R))
      (ENNReal.tendsto_ofReal h1) (Or.inr ENNReal.ofReal_ne_top)
    rwa [ENNReal.ofReal_zero, zero_mul] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht using hle t ht.ne'

end UB
