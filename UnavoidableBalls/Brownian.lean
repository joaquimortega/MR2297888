/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.BrownianIncrements
public import UnavoidableBalls.Exhaustion

/-!
# Brownian motion

The harmonic measure of a family of balls is the probability that Brownian motion hits one of the
balls. The proof uses neither stochastic integrals nor the strong Markov property: Brownian motion
is observed at the dyadic times of `[0, t]` until it comes close to the closed set `K`, and the mean
value property of the harmonic function `f` controls the increments.

## Implementation notes

For one path `w`, `gridTime` is the first point of a dyadic grid at which `x + w` is in a closed set
`L`, `hitTime` is its limit as the grid gets finer, and `stopTime` is the limit of `hitTime` for the
closed neighbourhoods of `K`. The limits are defined for every `ω` from `B` itself, without
choosing a continuous modification; continuity of the paths is only used almost surely.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r : ι → ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {B : ℝ≥0 → Ω → Space d}

/-! ### The dyadic grid of `[0, t]` -/

/-- The `k`-th point `k t / 2ᵐ` of the `m`-th dyadic grid of `[0, t]`. -/
private def grid (t : ℝ≥0) (m k : ℕ) : ℝ≥0 := k * (t / 2 ^ m)

/-- The first point `u` of the `m`-th grid with `x + w u ∈ L`, or `t` if there is none. -/
private def gridTime (L : Set (Space d)) (x : Space d) (t : ℝ≥0) (w : ℝ≥0 → Space d)
    (m : ℕ) : ℝ≥0 :=
  open scoped Classical in
  (Finset.range (2 ^ m + 1)).inf' Finset.nonempty_range_add_one
    fun k ↦ if x + w (grid t m k) ∈ L then grid t m k else t

variable {L K : Set (Space d)} {x : Space d} {t : ℝ≥0} {w : ℝ≥0 → Space d} {m k : ℕ}

/-- The grid starts at `0`. -/
private lemma grid_zero : grid t m 0 = 0 := by simp [grid]

/-- The last point of the grid is `t`. -/
private lemma grid_last : grid t m (2 ^ m) = t := by
  rw [grid, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀]
  positivity

/-- The points of the grid are increasing. -/
private lemma grid_strictMono (ht : 0 < t) : StrictMono (grid t m) := fun a b hab ↦
  mul_lt_mul_of_pos_right (by exact_mod_cast hab) (div_pos ht (by positivity))

/-- The grid lies in `[0, t]`. -/
private lemma grid_le (hk : k ≤ 2 ^ m) : grid t m k ≤ t := by
  calc grid t m k ≤ grid t m (2 ^ m) := by unfold grid; gcongr
    _ = t := grid_last

/-- Every point of a grid is a point of the next one. -/
private lemma grid_succ_level : grid t (m + 1) (2 * k) = grid t m k := by
  simp only [grid, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

/-- `gridTime` is at most `t`. -/
private lemma gridTime_le : gridTime L x t w m ≤ t := by
  refine (Finset.inf'_le _ (Finset.self_mem_range_succ (2 ^ m))).trans ?_
  split_ifs
  exacts [grid_last.le, le_rfl]

/-- `gridTime` is at most every grid point at which the path is in `L`. -/
private lemma gridTime_le_grid (hk : k ≤ 2 ^ m) (h : x + w (grid t m k) ∈ L) :
    gridTime L x t w m ≤ grid t m k :=
  (Finset.inf'_le _ (Finset.mem_range_succ_iff.2 hk)).trans_eq (ite_eq_left h)

/-- `gridTime` is a grid point, and the path is in `L` there unless it is the last one. -/
private lemma exists_gridTime_eq : ∃ n ≤ 2 ^ m, gridTime L x t w m = grid t m n ∧
    (gridTime L x t w m < t → x + w (gridTime L x t w m) ∈ L) := by
  classical
  obtain ⟨n, hn, h⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_add_one (n := 2 ^ m))
    fun k ↦ if x + w (grid t m k) ∈ L then grid t m k else t
  change gridTime L x t w m = _ at h
  by_cases hL : x + w (grid t m n) ∈ L
  · rw [ite_eq_left hL] at h
    exact ⟨n, Finset.mem_range_succ_iff.1 hn, h, fun _ ↦ h ▸ hL⟩
  · rw [ite_eq_right hL] at h
    exact ⟨2 ^ m, le_rfl, h.trans grid_last.symm, fun hlt ↦ absurd h hlt.ne⟩

/-- A grid point is before `gridTime` if and only if the path is outside `L` up to that point. -/
private lemma grid_lt_gridTime_iff (ht : 0 < t) (hk : k < 2 ^ m) :
    grid t m k < gridTime L x t w m ↔ ∀ l ≤ k, x + w (grid t m l) ∉ L := by
  have hkt : grid t m k < t := (grid_strictMono ht hk).trans_eq grid_last
  constructor
  · intro h l hl hL
    exact (h.trans_le (gridTime_le_grid (hl.trans hk.le) hL)).not_ge
      ((grid_strictMono ht).monotone hl)
  · intro h
    refine (Finset.lt_inf'_iff _).2 fun l _ ↦ ?_
    split_ifs with hL
    · exact grid_strictMono ht (lt_of_not_ge fun hl ↦ h l hl hL)
    · exact hkt

/-- `gridTime` decreases as the grid gets finer. -/
private lemma antitone_gridTime : Antitone (gridTime L x t w) := by
  refine antitone_nat_of_succ_le fun m ↦ Finset.le_inf' _ _ fun k hk ↦ ?_
  split_ifs with hL
  · rw [← grid_succ_level] at hL ⊢
    refine gridTime_le_grid ?_ hL
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Finset.mem_range_succ_iff.1 hk)
  · exact gridTime_le

/-- `gridTime` decreases as the set gets larger. -/
private lemma gridTime_anti_set {L' : Set (Space d)} (h : L ⊆ L') :
    gridTime L' x t w m ≤ gridTime L x t w m := by
  refine Finset.le_inf' _ _ fun k hk ↦ ?_
  split_ifs with hL
  · exact gridTime_le_grid (Finset.mem_range_succ_iff.1 hk) (h hL)
  · exact gridTime_le

/-! ### The two limits, for one path -/

/-- The limit of `gridTime` as the grid gets finer. -/
private def hitTime (L : Set (Space d)) (x : Space d) (t : ℝ≥0) (w : ℝ≥0 → Space d) : ℝ≥0 :=
  ⨅ m, gridTime L x t w m

/-- `gridTime` converges to `hitTime` as the grid gets finer. -/
private lemma tendsto_gridTime :
    Tendsto (gridTime L x t w) atTop (𝓝 (hitTime L x t w)) :=
  tendsto_atTop_ciInf antitone_gridTime (OrderBot.bddBelow _)

/-- `hitTime` is at most `t`. -/
private lemma hitTime_le : hitTime L x t w ≤ t :=
  (ciInf_le (OrderBot.bddBelow _) 0).trans gridTime_le

/-- The limit of `hitTime` for the closed neighbourhoods of `K` of radius `1 / (j + 1)`. -/
private def stopTime (K : Set (Space d)) (x : Space d) (t : ℝ≥0) (w : ℝ≥0 → Space d) : ℝ≥0 :=
  ⨆ j : ℕ, hitTime (cthickening (1 / (j + 1)) K) x t w

/-- `hitTime` increases as the neighbourhood of `K` shrinks. -/
private lemma monotone_hitTime :
    Monotone fun j : ℕ ↦ hitTime (cthickening (1 / (j + 1)) K) x t w := fun _ _ hij ↦
  ciInf_mono (OrderBot.bddBelow _) fun _ ↦
    gridTime_anti_set (cthickening_mono (Nat.one_div_le_one_div hij) K)

/-- The times `hitTime` for the neighbourhoods of `K` are bounded. -/
private lemma bddAbove_hitTime :
    BddAbove (range fun j : ℕ ↦ hitTime (cthickening (1 / (j + 1)) K) x t w) :=
  ⟨t, forall_mem_range.2 fun _ ↦ hitTime_le⟩

/-- `hitTime` converges to `stopTime` as the neighbourhood of `K` shrinks. -/
private lemma tendsto_hitTime :
    Tendsto (fun j : ℕ ↦ hitTime (cthickening (1 / (j + 1)) K) x t w) atTop
      (𝓝 (stopTime K x t w)) :=
  tendsto_atTop_ciSup monotone_hitTime bddAbove_hitTime

/-- `stopTime` is at most `t`. -/
private lemma stopTime_le : stopTime K x t w ≤ t := ciSup_le fun _ ↦ hitTime_le

/-- If `hitTime < t`, the path is in the closed set `L` at that time. -/
private lemma mem_of_hitTime_lt (hw : Continuous w) (hL : IsClosed L)
    (h : hitTime L x t w < t) : x + w (hitTime L x t w) ∈ L := by
  refine hL.mem_of_tendsto (((hw.tendsto _).comp tendsto_gridTime).const_add x) ?_
  filter_upwards [tendsto_gridTime.eventually_lt_const h] with m hm
  obtain ⟨n, -, -, hmem⟩ := exists_gridTime_eq (L := L) (x := x) (t := t) (w := w) (m := m)
  exact hmem hm

/-- If `stopTime < t`, the path is in the closed set `K` at that time. -/
private lemma mem_of_stopTime_lt (hw : Continuous w) (hK : IsClosed K)
    (h : stopTime K x t w < t) : x + w (stopTime K x t w) ∈ K := by
  have hmem (j : ℕ) : x + w (stopTime K x t w) ∈ cthickening (1 / (j + 1)) K := by
    refine isClosed_cthickening.mem_of_tendsto
      (((hw.tendsto _).comp tendsto_hitTime).const_add x) ?_
    filter_upwards [eventually_ge_atTop j] with i hi
    refine cthickening_mono (Nat.one_div_le_one_div (α := ℝ) hi) K ?_
    exact mem_of_hitTime_lt hw isClosed_cthickening
      ((le_ciSup bddAbove_hitTime i).trans_lt h)
  suffices x + w (stopTime K x t w) ∈ closure K by rwa [hK.closure_eq] at this
  rw [mem_closure_iff_infEDist_zero]
  have h0 : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 / (j + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' h0 fun j ↦ mem_cthickening_iff.1 (hmem j))

/-- If the path is in `K` at the time `s`, then `hitTime` for a neighbourhood of `K` is at most
`s`. -/
private lemma hitTime_le_of_mem (hw : Continuous w) (ht : 0 < t) {s : ℝ≥0} (hs : s ≤ t)
    (hsK : x + w s ∈ K) {η : ℝ} (hη : 0 < η) : hitTime (cthickening η K) x t w ≤ s := by
  set n : ℕ → ℕ := fun m ↦ ⌈s / (t / 2 ^ m)⌉₊
  have hδ (m : ℕ) : 0 < t / 2 ^ m := div_pos ht (by positivity)
  have hn (m : ℕ) : n m ≤ 2 ^ m := by
    refine Nat.ceil_le.2 ((div_le_iff₀ (hδ m)).2 (hs.trans_eq ?_))
    exact grid_last.symm
  have hlow (m : ℕ) : s ≤ grid t m (n m) := (div_le_iff₀ (hδ m)).1 (Nat.le_ceil _)
  have hupp (m : ℕ) : grid t m (n m) ≤ s + t / 2 ^ m := by
    refine (mul_le_mul_left (Nat.ceil_lt_add_one zero_le).le _).trans_eq ?_
    rw [add_mul, one_mul, div_mul_cancel₀ _ (hδ m).ne']
  have h0 : Tendsto (fun m : ℕ ↦ t / 2 ^ m) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num)).const_mul t
  have hu : Tendsto (fun m ↦ grid t m (n m)) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h0.const_add s) hlow hupp
  refine ge_of_tendsto hu ?_
  filter_upwards [(((hw.tendsto _).comp hu).const_add x).eventually (ball_mem_nhds _ hη)]
    with m hm
  refine (ciInf_le (OrderBot.bddBelow _) m).trans (gridTime_le_grid (hn m) ?_)
  exact mem_cthickening_of_dist_le _ _ _ _ hsK (mem_ball.1 hm).le

/-- Before `stopTime` the path is not in `K`. -/
private lemma notMem_of_lt_stopTime (hw : Continuous w) (ht : 0 < t) {s : ℝ≥0}
    (hs : s < stopTime K x t w) : x + w s ∉ K := fun hsK ↦
  hs.not_ge <| ciSup_le fun _ ↦ hitTime_le_of_mem hw ht (hs.le.trans stopTime_le) hsK
    (by positivity)

/-! ### Measurability and the expectation -/

/-- `gridTime` is almost everywhere measurable. -/
private lemma aemeasurable_gridTime (hB : IsBrownianMotion B P) (hL : MeasurableSet L) :
    AEMeasurable (fun ω ↦ gridTime L x t (B · ω) m) P := by
  classical
  have h : AEMeasurable ((Finset.range (2 ^ m + 1)).inf' Finset.nonempty_range_add_one
      fun k ω ↦ if x + B (grid t m k) ω ∈ L then grid t m k else t) P := by
    refine Finset.inf'_induction _ _ (p := fun g ↦ AEMeasurable g P)
      (fun _ h₁ _ h₂ ↦ h₁.inf h₂) fun k _ ↦ ?_
    have hm : Measurable fun z : Space d ↦ if x + z ∈ L then grid t m k else t :=
      Measurable.ite (hL.preimage (measurable_const_add x)) measurable_const measurable_const
    exact hm.comp_aemeasurable (hB.aemeasurable _)
  refine h.congr (ae_of_all _ fun ω ↦ ?_)
  rw [Finset.inf'_apply]
  rfl

/-- The position of Brownian motion at `gridTime` is almost everywhere measurable. -/
private lemma aemeasurable_apply_gridTime (hB : IsBrownianMotion B P) (hL : MeasurableSet L)
    (ht : 0 < t) : AEMeasurable (fun ω ↦ B (gridTime L x t (B · ω) m) ω) P := by
  set T : Ω → ℝ≥0 := fun ω ↦ gridTime L x t (B · ω) m
  have h : AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range (2 ^ m + 1),
      (T ⁻¹' {grid t m k}).indicator (B (grid t m k)) ω) P :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ (hB.aemeasurable _).indicator₀
      ((aemeasurable_gridTime hB hL).nullMeasurableSet_preimage (measurableSet_singleton _))
  refine h.congr (ae_of_all _ fun ω ↦ ?_)
  obtain ⟨n, hn, he, -⟩ :=
    exists_gridTime_eq (L := L) (x := x) (t := t) (w := (B · ω)) (m := m)
  change T ω = grid t m n at he
  change _ = B (T ω) ω
  beta_reduce
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range_succ_iff.2 hn),
    indicator_of_mem (by exact he), he]
  intro k _ hkn
  refine indicator_of_notMem (fun hk : T ω = grid t m k ↦ hkn ?_) _
  exact (grid_strictMono ht).injective (hk.symm.trans he)

/-- One term of the telescoping sum: the increment after the time `k t / 2ᵐ`, on the event that
the path has not been seen in the `η`-neighbourhood of `K` up to that time. -/
private lemma abs_integral_step_le (hB : IsBrownianMotion B P) {f : Space d → ℝ} {M η C : ℝ}
    (hf : Continuous f) (hM : ∀ y, |f y| ≤ M) (hfK : HarmonicOnNhd f Kᶜ) (hη : 0 < η)
    (hC0 : 0 ≤ C) (s δ : ℝ≥0) (hC : ∀ y, HarmonicOnNhd f (ball y η) →
      |∫ ω, f (y + (B (s + δ) ω - B s ω)) ∂P - f y| ≤ C * M * δ ^ 2 / η ^ 4)
    (T : Finset ℝ≥0) (hT : ∀ u ∈ T, u ≤ s) (hs : s ∈ T) (A : Set (T → Space d))
    (hA : MeasurableSet A) (hAs : ∀ v ∈ A, x + v ⟨s, hs⟩ ∉ cthickening η K) :
    |∫ ω, A.indicator (fun v ↦ f (x + v ⟨s, hs⟩ + (B (s + δ) ω - B s ω)) - f (x + v ⟨s, hs⟩))
        (fun u : T ↦ B u ω) ∂P| ≤ C * M * δ ^ 2 / η ^ 4 := by
  have := hB.isProbabilityMeasure
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set Y : Ω → Space d := fun ω ↦ B (s + δ) ω - B s ω
  set V : Ω → T → Space d := fun ω u ↦ B u ω
  have hY : AEMeasurable Y P := (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hV : AEMeasurable V P := aemeasurable_pi_iff.2 fun _ ↦ hB.aemeasurable _
  set z : (T → Space d) → Space d := fun v ↦ x + v ⟨s, hs⟩
  have hz : Measurable z := measurable_const.add (measurable_pi_apply (⟨s, hs⟩ : T))
  set F : Space d × (T → Space d) → ℝ := fun p ↦
    A.indicator (fun v ↦ f (z v + p.1) - f (z v)) p.2 with hFdef
  have hFm : Measurable F := by
    have : F = (Prod.snd ⁻¹' A).indicator fun p ↦ f (z p.2 + p.1) - f (z p.2) := by
      ext p
      rfl
    rw [this]
    refine Measurable.indicator ?_ (hA.preimage measurable_snd)
    exact (hf.measurable.comp ((hz.comp measurable_snd).add measurable_fst)).sub
      (hf.measurable.comp (hz.comp measurable_snd))
  have hFb (p) : ‖F p‖ ≤ 2 * M := by
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hM _) (hM _))
  have hFi : Integrable F ((P.map Y).prod (P.map V)) :=
    Integrable.of_bound hFm.aestronglyMeasurable _ (ae_of_all _ hFb)
  have hind : IndepFun Y V P := hB.indepFun_increment s δ T hT
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hY hV).1 hind
  have heq : ∫ ω, F (Y ω, V ω) ∂P = ∫ v, ∫ y, F (y, v) ∂(P.map Y) ∂(P.map V) := by
    rw [← integral_prod_symm F hFi, ← hmap,
      integral_map (hY.prodMk hV) hFm.aestronglyMeasurable]
  change |∫ ω, F (Y ω, V ω) ∂P| ≤ _
  rw [heq, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C * M * δ ^ 2 / η ^ 4)
    (ae_of_all _ fun v ↦ ?_)).trans (by simp)
  by_cases hv : v ∈ A
  · have hball : ball (z v) η ⊆ Kᶜ := fun y hy hyK ↦
      hAs v hv (mem_cthickening_of_dist_le _ _ _ _ hyK (mem_ball'.1 hy).le)
    have hint : Integrable (fun y ↦ f (z v + y)) (P.map Y) :=
      Integrable.of_bound (hf.comp (continuous_const_add _)).aestronglyMeasurable M
        (ae_of_all _ fun _ ↦ hM _)
    have : ∫ y, F (y, v) ∂(P.map Y) = ∫ ω, f (z v + Y ω) ∂P - f (z v) := by
      simp only [hFdef, indicator_of_mem hv]
      rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
        integral_map (f := fun y ↦ f (z v + y)) hY
          (hf.comp (continuous_const_add _)).aestronglyMeasurable]
    rw [this, Real.norm_eq_abs]
    exact hC (z v) (hfK.mono hball)
  · simp only [hFdef, indicator_of_notMem hv, integral_zero, norm_zero]
    positivity

/-- The expectation estimate for one grid. -/
private lemma abs_integral_gridTime_sub_le (hB : IsBrownianMotion B P) {f : Space d → ℝ}
    {M η C : ℝ} (hf : Continuous f) (hM : ∀ y, |f y| ≤ M) (hfK : HarmonicOnNhd f Kᶜ)
    (hη : 0 < η) (ht : 0 < t) (hC0 : 0 ≤ C)
    (hC : ∀ y, HarmonicOnNhd f (ball y η) → ∀ s δ : ℝ≥0,
      |∫ ω, f (y + (B (s + δ) ω - B s ω)) ∂P - f y| ≤ C * M * δ ^ 2 / η ^ 4) (m : ℕ) :
    |∫ ω, f (x + B (gridTime (cthickening η K) x t (B · ω) m) ω) ∂P - f x| ≤
      2 ^ m * (C * M * ((t / 2 ^ m : ℝ≥0) : ℝ) ^ 2 / η ^ 4) := by
  classical
  have := hB.isProbabilityMeasure
  set L := cthickening η K
  have hLm : MeasurableSet L := isClosed_cthickening.measurableSet
  set δ := t / 2 ^ m with hδ
  set T : Ω → ℝ≥0 := fun ω ↦ gridTime L x t (B · ω) m
  set D : ℕ → Ω → ℝ := fun k ↦ {ω | grid t m k < T ω}.indicator
    fun ω ↦ f (x + B (grid t m (k + 1)) ω) - f (x + B (grid t m k) ω) with hDdef
  have hfm (u : Ω → Space d) (hu : AEMeasurable u P) :
      Integrable (fun ω ↦ f (x + u ω)) P :=
    Integrable.of_bound (hf.comp_aestronglyMeasurable (hu.const_add x).aestronglyMeasurable) M
      (ae_of_all _ fun _ ↦ hM _)
  have hDi (k : ℕ) : Integrable (D k) P :=
    ((hfm _ (hB.aemeasurable _)).sub (hfm _ (hB.aemeasurable _))).indicator₀
      ((aemeasurable_gridTime hB hLm).nullMeasurableSet_preimage
        (measurableSet_Ioi (a := grid t m k)))
  have htel : ∫ ω, f (x + B (T ω) ω) ∂P - f x = ∑ k ∈ Finset.range (2 ^ m), ∫ ω, D k ω ∂P := by
    have h1 : ∫ ω, f (x + B (T ω) ω) ∂P - f x = ∫ ω, (f (x + B (T ω) ω) - f x) ∂P := by
      rw [integral_sub (hfm _ (aemeasurable_apply_gridTime hB hLm ht)) (integrable_const _),
        integral_const, probReal_univ, one_smul]
    rw [h1, ← integral_finsetSum _ fun k _ ↦ hDi k]
    refine integral_congr_ae ?_
    filter_upwards [hB.ae_continuous] with ω hω
    obtain ⟨n, hn, he, -⟩ :=
      exists_gridTime_eq (L := L) (x := x) (t := t) (w := (B · ω)) (m := m)
    change T ω = grid t m n at he
    have hD (k : ℕ) : D k ω = if k < n then
        f (x + B (grid t m (k + 1)) ω) - f (x + B (grid t m k) ω) else 0 := by
      simp only [hDdef, indicator_apply, mem_ofPred_eq, he, (grid_strictMono ht).lt_iff_lt]
    have hfilter : (Finset.range (2 ^ m)).filter (· < n) = Finset.range n := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp only [hD]
    rw [← Finset.sum_filter, hfilter,
      Finset.sum_range_sub fun k ↦ f (x + B (grid t m k) ω), grid_zero, hω.2, add_zero, he]
  have hstep : ∀ k ∈ Finset.range (2 ^ m), |∫ ω, D k ω ∂P| ≤ C * M * (δ : ℝ) ^ 2 / η ^ 4 := by
    intro k hk
    rw [Finset.mem_range] at hk
    set G : Finset ℝ≥0 := (Finset.range (k + 1)).image (grid t m)
    have hmem (l : ℕ) (hl : l ≤ k) : grid t m l ∈ G :=
      Finset.mem_image_of_mem _ (Finset.mem_range_succ_iff.2 hl)
    have hGle : ∀ u ∈ G, u ≤ grid t m k := by
      intro u hu
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hu
      exact (grid_strictMono ht).monotone (Finset.mem_range_succ_iff.1 hl)
    set A : Set (G → Space d) := {v | ∀ l (hl : l ≤ k), x + v ⟨_, hmem l hl⟩ ∉ L} with hAdef
    have hA : MeasurableSet A := by
      simp only [hAdef, ofPred_forall]
      exact .iInter fun l ↦ .iInter fun hl ↦
        (hLm.preimage (measurable_const.add (measurable_pi_apply (⟨_, hmem l hl⟩ : G)))).compl
    have hsucc : grid t m (k + 1) = grid t m k + δ := by
      simp only [grid, Nat.cast_add, Nat.cast_one, add_mul, one_mul, hδ]
    have key := abs_integral_step_le hB (x := x) hf hM hfK hη hC0 (grid t m k) δ
      (fun y hy ↦ hC y hy _ _) G hGle (hmem k le_rfl) A hA (fun v hv ↦ hv k le_rfl)
    refine le_of_eq_of_le (congrArg _ (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))) key
    have hiff : grid t m k < T ω ↔ (fun u : G ↦ B u ω) ∈ A := grid_lt_gridTime_iff ht hk
    simp only [hDdef, indicator_apply, mem_ofPred_eq, hiff, hsucc, add_add_sub_cancel]
  rw [htel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hstep).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- **Optional stopping.** Let `f` be a bounded continuous function, harmonic outside the closed set
`K`, and `t ≥ 0`. There is a random time `S ≤ t`, almost everywhere measurable, such that
`E f(x + B_S) = f x`, and such that almost surely either `S` is the first time at which the path
`x + B` is in `K`, or `S = t` and the path does not meet `K` before the time `t`. (That `S` is a
stopping time for a filtration is not stated.) -/
theorem exists_stopping (hB : IsBrownianMotion B P) {f : Space d → ℝ}
    (hf : Continuous f) (hfb : ∃ M, ∀ x, |f x| ≤ M) {K : Set (Space d)} (hK : IsClosed K)
    (hfK : HarmonicOnNhd f Kᶜ) (x : Space d) (t : ℝ≥0) :
    ∃ S : Ω → ℝ≥0, AEMeasurable S P ∧ AEMeasurable (fun ω ↦ B (S ω) ω) P ∧ (∀ ω, S ω ≤ t) ∧
      (∀ᵐ ω ∂P, (∀ s < S ω, x + B s ω ∉ K) ∧ (x + B (S ω) ω ∈ K ∨ S ω = t)) ∧
      ∫ ω, f (x + B (S ω) ω) ∂P = f x := by
  have := hB.isProbabilityMeasure
  rcases eq_zero_or_pos t with rfl | ht
  · refine ⟨fun _ ↦ 0, aemeasurable_const, hB.aemeasurable 0, fun _ ↦ le_rfl,
      ae_of_all _ fun _ ↦ ⟨fun s hs ↦ absurd hs not_lt_zero, Or.inr rfl⟩, ?_⟩
    have h : (fun ω ↦ f (x + B 0 ω)) =ᵐ[P] fun _ ↦ f x := by
      filter_upwards [hB.ae_continuous] with ω hω
      rw [hω.2, add_zero]
    rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]
  obtain ⟨M, hM⟩ := hfb
  obtain ⟨C, hC0, hC⟩ := exists_abs_integral_increment_sub_le d
  set L : ℕ → Set (Space d) := fun j ↦ cthickening (1 / (j + 1)) K
  have hLm (j : ℕ) : MeasurableSet (L j) := isClosed_cthickening.measurableSet
  -- dominated convergence for `f` along convergent random times
  have hlim {T : ℕ → Ω → ℝ≥0} {S : Ω → ℝ≥0}
      (hT : ∀ n, AEMeasurable (fun ω ↦ B (T n ω) ω) P)
      (h : ∀ ω, Tendsto (fun n ↦ T n ω) atTop (𝓝 (S ω))) :
      AEMeasurable (fun ω ↦ B (S ω) ω) P ∧
        Tendsto (fun n ↦ ∫ ω, f (x + B (T n ω) ω) ∂P) atTop
          (𝓝 (∫ ω, f (x + B (S ω) ω) ∂P)) := by
    have hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ B (T n ω) ω) atTop (𝓝 (B (S ω) ω)) := by
      filter_upwards [hB.ae_continuous] with ω hω
      exact (hω.1.tendsto _).comp (h ω)
    refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop hT hae, ?_⟩
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ hf.comp_aestronglyMeasurable ((hT n).const_add x).aestronglyMeasurable)
      (integrable_const _) (fun _ ↦ ae_of_all _ fun _ ↦ hM _) ?_
    filter_upwards [hae] with ω hω
    exact (hf.tendsto _).comp (hω.const_add x)
  have hhit (j : ℕ) : AEMeasurable (fun ω ↦ B (hitTime (L j) x t (B · ω)) ω) P ∧
      ∫ ω, f (x + B (hitTime (L j) x t (B · ω)) ω) ∂P = f x := by
    obtain ⟨h1, h2⟩ := hlim (T := fun m ω ↦ gridTime (L j) x t (B · ω) m)
      (fun m ↦ aemeasurable_apply_gridTime hB (hLm j) ht) (fun _ ↦ tendsto_gridTime)
    refine ⟨h1, tendsto_nhds_unique h2 (tendsto_iff_norm_sub_tendsto_zero.2 ?_)⟩
    set η : ℝ := 1 / (j + 1)
    have hη : 0 < η := by positivity
    have h0 : Tendsto (fun m : ℕ ↦ C * M * (t : ℝ) ^ 2 / η ^ 4 * (1 / 2) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (C * M * (t : ℝ) ^ 2 / η ^ 4)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) h0
    refine (abs_integral_gridTime_sub_le hB hf hM hfK hη ht hC0
      (fun y hy s δ ↦ hC hB hf hM hη hy s δ) m).trans_eq ?_
    have h2 : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by
      rw [← mul_pow, mul_one_div_cancel two_ne_zero, one_pow]
    have h3 : (t : ℝ) / 2 ^ m = t * (1 / 2) ^ m := by rw [div_pow, one_pow, mul_one_div]
    rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, h3]
    linear_combination (C * M * (t : ℝ) ^ 2 * (1 / 2) ^ m / η ^ 4) * h2
  obtain ⟨h1, h2⟩ := hlim (T := fun j ω ↦ hitTime (L j) x t (B · ω))
    (S := fun ω ↦ stopTime K x t (B · ω)) (fun j ↦ (hhit j).1) (fun _ ↦ tendsto_hitTime)
  refine ⟨fun ω ↦ stopTime K x t (B · ω),
    AEMeasurable.iSup fun j ↦ AEMeasurable.iInf fun m ↦ aemeasurable_gridTime hB (hLm j),
    h1, fun _ ↦ stopTime_le, ?_, ?_⟩
  · filter_upwards [hB.ae_continuous] with ω hω
    refine ⟨fun s hs ↦ notMem_of_lt_stopTime hω.1 ht hs, ?_⟩
    rcases stopTime_le.lt_or_eq with h | h
    exacts [Or.inl (mem_of_stopTime_lt hω.1 hK h), Or.inr h]
  · refine tendsto_nhds_unique h2 ?_
    simp only [(hhit _).2, tendsto_const_nhds]

/-- Before the time `t`, the path meets `K` if and only if it is in `K` at the stopping time. -/
private lemma exists_le_mem_iff {X : ℝ≥0 → Space d} {S : ℝ≥0} (hS : S ≤ t)
    (h1 : ∀ s < S, X s ∉ K) (h2 : X S ∈ K ∨ S = t) : (∃ s ≤ t, X s ∈ K) ↔ X S ∈ K := by
  refine ⟨fun ⟨s, hs, hsK⟩ ↦ h2.elim id fun h ↦ ?_, fun h ↦ ⟨S, hS, h⟩⟩
  have hSs : S ≤ s := le_of_not_gt fun hlt ↦ h1 s hlt hsK
  rwa [le_antisymm hSs (h ▸ hs)]

omit [MeasurableSpace Ω] in
/-- The path meets `K` if and only if it does so before some integer time. -/
private lemma setOf_exists_mem_eq_iUnion {X : ℝ≥0 → Ω → Space d} :
    {ω | ∃ s, X s ω ∈ K} = ⋃ n : ℕ, {ω | ∃ s ≤ (n : ℝ≥0), X s ω ∈ K} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iUnion]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨_, s, _, hs⟩ ↦ ⟨s, hs⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_ge s
  exact ⟨n, s, hn, hs⟩

/-- The event that the path meets `K` is measurable up to a null set. -/
private lemma nullMeasurableSet_hit (hB : IsBrownianMotion B P) (hK : IsClosed K)
    (x : Space d) : NullMeasurableSet {ω | ∃ s, x + B s ω ∈ K} P := by
  rw [setOf_exists_mem_eq_iUnion (X := fun s ω ↦ x + B s ω)]
  refine .iUnion fun n ↦ ?_
  obtain ⟨S, -, hBS, hSt, hae, -⟩ := exists_stopping hB (f := fun _ ↦ (0 : ℝ)) continuous_const
    ⟨0, fun _ ↦ by simp⟩ hK (fun _ _ ↦ harmonicAt_const 0) x n
  refine ((hBS.const_add x).nullMeasurableSet_preimage hK.measurableSet).congr ?_
  filter_upwards [hae] with ω hω
  exact (exists_le_mem_iff (X := fun s ↦ x + B s ω) (hSt ω) hω.1 hω.2).symm

/-- **Harmonic measure is the hitting probability of Brownian motion**, for a locally finite family
of closed balls in `ℝᵈ`, `d ≥ 3`. -/
theorem brownian_hitting_probability (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) (hB : IsBrownianMotion B P)
    (x : Space d) :
    P {ω | ∃ t, x + B t ω ∈ ballUnion c r} =
      ENNReal.ofReal (harmonicMeasure univ (ballUnion c r) x) := by
  have := hB.isProbabilityMeasure
  set A := ballUnion c r
  set u := harmonicMeasure univ A
  have hA : IsClosed A := isClosed_ballUnion hfin
  refine le_antisymm ?_ ?_
  · have hmem (y : Space d) : y ∈ univ ∪ A := Or.inl trivial
    have hu0 (y : Space d) : 0 ≤ u y := harmonicMeasure_nonneg (hmem y)
    have hu1 (y : Space d) : u y ≤ 1 := harmonicMeasure_le_one (hmem y)
    have hub (y : Space d) : |u y| ≤ 1 := by rw [abs_of_nonneg (hu0 y)]; exact hu1 y
    have huc : Continuous u := continuous_harmonicMeasure hd hr hfin
    rw [setOf_exists_mem_eq_iUnion (X := fun s ω ↦ x + B s ω), Monotone.measure_iUnion]
    swap
    · exact fun i j hij ω ⟨s, hs, h⟩ ↦ ⟨s, hs.trans (by exact_mod_cast hij), h⟩
    refine iSup_le fun n ↦ ?_
    obtain ⟨S, -, hBS, hSt, hae, hint⟩ := exists_stopping hB huc ⟨1, hub⟩ hA
      (harmonicOnNhd_harmonicMeasure hd hr hfin) x n
    set G := {ω | x + B (S ω) ω ∈ A}
    have hG : NullMeasurableSet G P :=
      (hBS.const_add x).nullMeasurableSet_preimage hA.measurableSet
    have hle : P {ω | ∃ s ≤ (n : ℝ≥0), x + B s ω ∈ A} ≤ P G := by
      refine measure_mono_ae ?_
      filter_upwards [hae] with ω hω h
      exact (exists_le_mem_iff (X := fun s ↦ x + B s ω) (hSt ω) hω.1 hω.2).1 h
    refine hle.trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hint]
    have h1 : ∫ ω, G.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real G := by
      rw [integral_indicator₀ hG, setIntegral_const, smul_eq_mul, mul_one]
    rw [← h1]
    refine integral_mono ((integrable_const _).indicator₀ hG)
      (Integrable.of_bound (huc.comp_aestronglyMeasurable
        (hBS.const_add x).aestronglyMeasurable) 1 (ae_of_all _ fun _ ↦ hub _)) fun ω ↦ ?_
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω]
      exact (harmonicMeasure_of_mem hω).ge
    · rw [indicator_of_notMem hω]
      exact hu0 _
  · obtain ⟨F, R, s, hF, hs, hlim⟩ := exists_exhaustion hd hr hfin
    refine le_of_tendsto' (ENNReal.tendsto_ofReal (hlim x)) fun j ↦ ?_
    obtain ⟨hFc, hFA, -, -⟩ := hF j
    obtain ⟨hsc, hs0, hs1, -, hsR, hsh⟩ := hs j
    set K := F j ∪ (ball 0 (R j))ᶜ with hKdef
    have hK : IsClosed K := hFc.union isOpen_ball.isClosed_compl
    have hsK : HarmonicOnNhd (s j) Kᶜ := by
      rwa [hKdef, compl_union, compl_compl, inter_comm, ← Set.sdiff_eq]
    have hsb (y : Space d) : |s j y| ≤ 1 := by rw [abs_of_nonneg (hs0 y)]; exact hs1 y
    have hkey (t : ℝ≥0) : ENNReal.ofReal (s j x) ≤
        P {ω | ∃ t, x + B t ω ∈ A} + P {ω | x + B t ω ∈ ball 0 (R j)} := by
      obtain ⟨S, -, hBS, -, hae, hint⟩ := exists_stopping hB hsc ⟨1, hsb⟩ hK hsK x t
      set G := {ω | x + B (S ω) ω ∈ F j}
      set H := {ω | x + B t ω ∈ ball 0 (R j)}
      set N := toMeasurable P (G ∪ H)
      have hN : MeasurableSet N := measurableSet_toMeasurable _ _
      have hle : s j x ≤ P.real N := by
        rw [← hint, ← integral_indicator_one hN]
        refine integral_mono_ae
          (Integrable.of_bound (hsc.comp_aestronglyMeasurable
            (hBS.const_add x).aestronglyMeasurable) 1 (ae_of_all _ fun _ ↦ hsb _))
          ((integrable_const (1 : ℝ)).indicator hN) ?_
        filter_upwards [hae] with ω hω
        by_cases h : ω ∈ N
        · rw [indicator_of_mem h]
          exact hs1 _
        rw [indicator_of_notMem h]
        have h' : ω ∉ G ∪ H := fun h' ↦ h (subset_toMeasurable _ _ h')
        by_cases hR : x + B (S ω) ω ∈ ball 0 (R j)
        swap
        · exact (hsR _ hR).le
        refine absurd ?_ h'
        rcases hω.2 with (hf | hf) | hf
        exacts [Or.inl hf, absurd hR hf, Or.inr (show x + B t ω ∈ ball 0 (R j) from hf ▸ hR)]
      refine (ENNReal.ofReal_le_ofReal hle).trans ?_
      rw [ofReal_measureReal, measure_toMeasurable]
      refine (measure_union_le _ _).trans (add_le_add_left (measure_mono fun ω hω ↦ ?_) _)
      exact ⟨S ω, hFA hω⟩
    have hd0 : d ≠ 0 := by omega
    have h0 := (hB.tendsto_measure_ball hd0 x (R j)).const_add (P {ω | ∃ t, x + B t ω ∈ A})
    rw [add_zero] at h0
    exact ge_of_tendsto' h0 hkey

/-- The definition of the paper (p. 223): a collection of balls is avoidable if and only if there is
a positive probability that Brownian motion, starting from `0`, never hits any of the balls. -/
theorem avoidableFrom_iff_brownian (hd : 3 ≤ d) (h : IsBallConfiguration c r)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) (hB : IsBrownianMotion B P) :
    AvoidableFrom (ballUnion c r) 0 ↔ 0 < P {ω | ∀ t, B t ω ∉ ballUnion c r} := by
  have := hB.isProbabilityMeasure
  have hhit := brownian_hitting_probability hd h.pos hfin hB 0
  have hmeas := nullMeasurableSet_hit hB (isClosed_ballUnion (c := c) (r := r) hfin) 0
  simp only [zero_add] at hhit hmeas
  have hcompl : {ω | ∀ t, B t ω ∉ ballUnion c r} = {ω | ∃ t, B t ω ∈ ballUnion c r}ᶜ := by
    ext ω
    simp
  rw [hcompl, prob_compl_eq_one_sub₀ hmeas, hhit, tsub_pos_iff_lt, ENNReal.ofReal_lt_one]
  rfl

end UB
