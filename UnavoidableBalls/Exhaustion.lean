/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Kernel
public import UnavoidableBalls.Geometry
import TauCeti.Analysis.PDE.Perron.Barrier
import TauCeti.Analysis.PDE.Harnack.Convergence

/-!
# The harmonic measure of a family of balls

For a locally finite family of closed balls, `x ↦ ω(x, ∂A; ℝᵈ \ A)` is harmonic outside
the balls and tends to `1` at the balls, and it is the limit of the solutions of Dirichlet
problems in bounded domains. This shows that `UB.harmonicMeasure` is the harmonic measure of the
paper, and it is used in the comparison with Brownian motion.

## Implementation notes

The boundary data of the Dirichlet problem is a Urysohn function on `ℝᵈ` (`1` on the balls, `0`
outside the large ball). The private structure `IsExhaustion` collects what is used of the
exhaustion: `F j` is the union of the balls that meet `closedBall 0 j`, and the radii are given by
the explicit formula `R j = j + 1 + ∑ (‖cₙ‖ + rₙ)`, over these balls.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r : ι → ℝ}

/-! ### The Dirichlet problem outside finitely many balls -/

/-- The exterior sphere condition at a boundary point `ξ` of a ball `B(a, s)`: outside the ball, `ξ`
is the unique nearest point to the midpoint of `a` and `ξ`. -/
private lemma dist_midpoint_lt {a x ξ : Space d} (hξ : ‖ξ - a‖ ≤ ‖x - a‖) (hne : x ≠ ξ) :
    dist ξ (midpoint ℝ a ξ) < dist x (midpoint ℝ a ξ) := by
  have hmid : ‖ξ - midpoint ℝ a ξ‖ = ‖ξ - a‖ / 2 := by
    rw [← dist_eq_norm, dist_right_midpoint, dist_comm, dist_eq_norm, Real.norm_two,
      inv_mul_eq_div]
  have hpar := parallelogram_law_with_norm ℝ (x - a) (x - ξ)
  have h1 : (x - a) + (x - ξ) = (2 : ℝ) • (x - midpoint ℝ a ξ) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have h2 : (x - a) - (x - ξ) = ξ - a := by abel
  rw [h1, h2, norm_smul, Real.norm_two] at hpar
  have h3 : 0 < ‖x - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [dist_eq_norm, dist_eq_norm, hmid]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  nlinarith [mul_self_le_mul_self (norm_nonneg _) hξ, mul_pos h3 h3]

/-- The exterior sphere condition at a boundary point `ξ` of a ball around the origin, from inside
the ball: `ξ` is the unique point of the closed ball that is nearest to `2ξ`. -/
private lemma dist_two_smul_lt {x ξ : Space d} (hx : ‖x‖ ≤ ‖ξ‖) (hne : x ≠ ξ) :
    dist ξ ((2 : ℝ) • ξ) < dist x ((2 : ℝ) • ξ) := by
  have hsub : ξ - (2 : ℝ) • ξ = -ξ := by module
  have hpar := parallelogram_law_with_norm ℝ (x - (2 : ℝ) • ξ) x
  have h1 : (x - (2 : ℝ) • ξ) + x = (2 : ℝ) • (x - ξ) := by module
  have h2 : (x - (2 : ℝ) • ξ) - x = -((2 : ℝ) • ξ) := by abel
  rw [h1, h2, norm_neg, norm_smul, norm_smul, Real.norm_two] at hpar
  have h3 : 0 < ‖x - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_neg]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  nlinarith [mul_self_le_mul_self (norm_nonneg x) hx, mul_pos h3 h3]

/-- For finitely many closed balls in `B(0, R)` there is a continuous function that is `1`
on the balls, `0` outside `B(0, R)` and harmonic in between. -/
theorem exists_dirichlet_solution (hd : 3 ≤ d) (I : Finset ι) (hr : ∀ n ∈ I, 0 < r n)
    {R : ℝ} (hR : 0 < R) (hI : ∀ n ∈ I, closedBall (c n) (r n) ⊆ ball 0 R) :
    ∃ s : Space d → ℝ, Continuous s ∧ (∀ x, 0 ≤ s x) ∧ (∀ x, s x ≤ 1) ∧
      (∀ n ∈ I, ∀ x ∈ closedBall (c n) (r n), s x = 1) ∧ (∀ x ∉ ball 0 R, s x = 0) ∧
      HarmonicOnNhd s (ball 0 R \ ⋃ n ∈ I, closedBall (c n) (r n)) := by
  set F : Set (Space d) := ⋃ n ∈ I, closedBall (c n) (r n)
  set U : Set (Space d) := ball 0 R \ F
  have hF : IsClosed F :=
    (I.finite_toSet.isCompact_biUnion fun n _ ↦ isCompact_closedBall (c n) (r n)).isClosed
  have hFR : F ⊆ ball 0 R := iUnion₂_subset hI
  have hU : IsOpen U := isOpen_ball.sdiff hF
  have hb : Bornology.IsBounded U := isBounded_ball.subset sdiff_subset
  have hclos : closure U ⊆ closedBall 0 R :=
    (closure_mono sdiff_subset).trans closure_ball_subset_closedBall
  -- the exterior sphere condition
  have hext : ∀ ξ ∈ frontier U, ∃ y ≠ ξ, ∀ x ∈ closure U, x ≠ ξ → dist ξ y < dist x y := by
    intro ξ hξ
    rw [hU.frontier_eq] at hξ
    by_cases hξF : ξ ∈ F
    · obtain ⟨n, hn, hξn⟩ := mem_iUnion₂.1 hξF
      have hout : ∀ x ∈ closure U, r n ≤ ‖x - c n‖ := by
        have hsub : closure U ⊆ (ball (c n) (r n))ᶜ := by
          refine closure_minimal (fun x hx hxn ↦ hx.2 ?_) isOpen_ball.isClosed_compl
          exact mem_iUnion₂.2 ⟨n, hn, ball_subset_closedBall hxn⟩
        intro x hx
        simpa [mem_ball, dist_eq_norm] using hsub hx
      refine ⟨midpoint ℝ (c n) ξ, fun h ↦ ?_, fun x hx ↦
        dist_midpoint_lt ((mem_closedBall_iff_norm.1 hξn).trans (hout x hx))⟩
      have h1 := hout ξ hξ.1
      rw [(midpoint_eq_right_iff ℝ).1 h, sub_self, norm_zero] at h1
      exact h1.not_gt (hr n hn)
    · have hξR : ‖ξ‖ = R := by
        refine le_antisymm (by simpa using hclos hξ.1) (not_lt.1 fun h ↦ hξ.2 ?_)
        exact ⟨by simpa using h, hξF⟩
      refine ⟨(2 : ℝ) • ξ, fun h ↦ ?_, fun x hx ↦ dist_two_smul_lt ?_⟩
      · rw [two_smul, add_eq_left] at h
        rw [h, norm_zero] at hξR
        exact hR.ne hξR
      · rw [hξR]
        simpa using hclos hx
  obtain ⟨g, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_ball.isClosed_compl (s := ball (0 : Space d) R)) hF
    (disjoint_compl_left_iff_subset.2 hFR)
  obtain ⟨u, hu, huc, hug⟩ :=
    TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_of_exterior_sphere hU hb hext
      g.continuous.continuousOn
  classical
  set s : Space d → ℝ := U.piecewise u g
  have hsU : EqOn s u U := piecewise_eqOn U u g
  have hsg : ∀ x ∉ U, s x = g x := fun x hx ↦ piecewise_eq_of_notMem U u g hx
  have hbd : ∀ x ∈ U, 0 ≤ u x ∧ u x ≤ 1 := by
    have huc' : ∀ z ∈ frontier U, ContinuousWithinAt u U z := fun z hz ↦
      (huc z (frontier_subset_closure hz)).mono subset_closure
    refine fun x hx ↦ ⟨?_, ?_⟩
    · refine hu.superharmonicOn.le_of_frontier_of_continuousWithinAt (h := fun _ ↦ 0)
        (by omega) hU hb (harmonicOnNhd_const 0) (fun _ _ ↦ continuousWithinAt_const) huc'
        (fun z hz ↦ ?_) x hx
      rw [hug hz]
      exact (hg01 z).1
    · refine (superharmonicOn_const 1 U).le_of_frontier_of_continuousWithinAt (by omega) hU
        hb hu huc' (fun _ _ ↦ continuousWithinAt_const) (fun z hz ↦ ?_) x hx
      rw [hug hz]
      exact (hg01 z).2
  have hs01 : ∀ x, 0 ≤ s x ∧ s x ≤ 1 := by
    intro x
    by_cases hx : x ∈ U
    · rw [hsU hx]
      exact hbd x hx
    · rw [hsg x hx]
      exact hg01 x
  refine ⟨s, ?_, fun x ↦ (hs01 x).1, fun x ↦ (hs01 x).2, fun n hn x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · exact continuous_piecewise (fun z hz ↦ hug hz) huc g.continuous.continuousOn
  · have hxF : x ∈ F := mem_iUnion₂.2 ⟨n, hn, hx⟩
    rw [hsg x fun h ↦ h.2 hxF]
    exact hg1 hxF
  · rw [hsg x fun h ↦ hx h.1]
    exact hg0 hx
  · intro x hx
    exact (harmonicAt_congr_nhds (hsU.eventuallyEq_of_mem (hU.mem_nhds hx))).2 (hu x hx)

/-! ### The exhaustion -/

/-- Increasing closed sets `F j` that exhaust `A`, with solutions `s j` of the Dirichlet problems in
`B(0, R j) \ F j`, for radii `R j → ∞`: the function `s j` is `1` on `F j` and `0` outside
`B(0, R j)`. -/
private structure IsExhaustion (A : Set (Space d)) (F : ℕ → Set (Space d)) (R : ℕ → ℝ)
    (s : ℕ → Space d → ℝ) : Prop where
  monotone_set : Monotone F
  monotone_radius : Monotone R
  tendsto_radius : Tendsto R atTop atTop
  exists_mem : ∀ x ∈ A, ∃ j, x ∈ F j
  sets : ∀ j, IsClosed (F j) ∧ F j ⊆ A ∧ F j ⊆ ball 0 (R j) ∧ 0 < R j
  continuous : ∀ j, Continuous (s j)
  nonneg : ∀ j x, 0 ≤ s j x
  le_one : ∀ j x, s j x ≤ 1
  eq_one : ∀ j, ∀ x ∈ F j, s j x = 1
  eq_zero : ∀ j, ∀ x ∉ ball 0 (R j), s j x = 0
  harmonicOnNhd : ∀ j, HarmonicOnNhd (s j) (ball 0 (R j) \ F j)

/-- A locally finite family of closed balls has an exhaustion by unions of finitely many balls. -/
private lemma exists_isExhaustion (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    ∃ F R s, IsExhaustion (ballUnion c r) F R s := by
  -- the finitely many balls that meet `closedBall 0 j`
  have hI : ∀ j : ℕ, {n | (closedBall (c n) (r n) ∩ closedBall 0 (j : ℝ)).Nonempty}.Finite :=
    fun j ↦ hfin.finite_nonempty_inter_compact (isCompact_closedBall _ _)
  set I : ℕ → Finset ι := fun j ↦ (hI j).toFinset
  have hImem : ∀ j n, n ∈ I j ↔ (closedBall (c n) (r n) ∩ closedBall 0 (j : ℝ)).Nonempty :=
    fun j n ↦ (hI j).mem_toFinset
  have hImono : Monotone I := by
    intro i j hij n hn
    rw [hImem] at hn ⊢
    exact hn.mono
      (inter_subset_inter_right _ (closedBall_subset_closedBall (by exact_mod_cast hij)))
  have hpos : ∀ n, 0 ≤ ‖c n‖ + r n := fun n ↦ add_nonneg (norm_nonneg _) (hr n).le
  set R : ℕ → ℝ := fun j ↦ (j : ℝ) + 1 + ∑ n ∈ I j, (‖c n‖ + r n) with hRdef
  have hRj : ∀ j : ℕ, (j : ℝ) + 1 ≤ R j := fun j ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun n _ ↦ hpos n)
  have hR0 : ∀ j, 0 < R j := fun j ↦ lt_of_lt_of_le (by positivity) (hRj j)
  have hball : ∀ j, ∀ n ∈ I j, closedBall (c n) (r n) ⊆ ball 0 (R j) := by
    intro j n hn x hx
    have h1 := Finset.single_le_sum (f := fun n ↦ ‖c n‖ + r n) (fun n _ ↦ hpos n) hn
    have h2 := norm_le_norm_add_norm_sub' x (c n)
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    simp only [hRdef]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  choose s hsc hs0 hs1 hsF hsR hsh using fun j ↦
    exists_dirichlet_solution hd (I j) (fun n _ ↦ hr n) (hR0 j) (hball j)
  refine ⟨fun j ↦ ⋃ n ∈ I j, closedBall (c n) (r n), R, s,
    fun i j hij ↦ biUnion_subset_biUnion_left (hImono hij), fun i j hij ↦ ?_,
    tendsto_atTop_mono (fun j ↦ (lt_add_one _).le.trans (hRj j)) tendsto_natCast_atTop_atTop,
    fun x hx ↦ ?_, fun j ↦ ⟨?_, iUnion₂_subset fun n _ ↦ closedBall_subset_ballUnion c r n,
      iUnion₂_subset (hball j), hR0 j⟩, hsc, hs0, hs1, fun j x hx ↦ ?_, hsR, hsh⟩
  · have h1 : (i : ℝ) ≤ j := by exact_mod_cast hij
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n ↦ ‖c n‖ + r n)
      (hImono hij) fun n _ _ ↦ hpos n
    simp only [hRdef]
    linarith
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := exists_nat_ge ‖x‖
    exact ⟨j, mem_iUnion₂.2 ⟨n, (hImem j n).2 ⟨x, hn, by simpa using hj⟩, hn⟩⟩
  · exact ((I j).finite_toSet.isCompact_biUnion fun n _ ↦
      isCompact_closedBall (c n) (r n)).isClosed
  · obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 hx
    exact hsF j n hn x hxn

section IsExhaustion

variable {A : Set (Space d)} {F : ℕ → Set (Space d)} {R : ℕ → ℝ} {s : ℕ → Space d → ℝ}

/-- The solutions of the Dirichlet problems increase. -/
private lemma IsExhaustion.monotone (h : IsExhaustion A F R s) (hd : d ≠ 0) (x : Space d) :
    Monotone fun j ↦ s j x := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  by_cases hxR : x ∈ ball 0 (R j)
  swap
  · rw [h.eq_zero j x hxR]
    exact h.nonneg _ _
  by_cases hxF : x ∈ F (j + 1)
  · rw [h.eq_one (j + 1) x hxF]
    exact h.le_one _ _
  set U := ball (0 : Space d) (R j) \ F (j + 1)
  have hU : IsOpen U := isOpen_ball.sdiff (h.sets _).1
  refine SuperharmonicOn.le_of_frontier_of_continuousWithinAt hd hU
    (isBounded_ball.subset sdiff_subset)
    (HarmonicOnNhd.superharmonicOn fun y hy ↦ h.harmonicOnNhd (j + 1) y
      ⟨ball_subset_ball (h.monotone_radius (Nat.le_succ j)) hy.1, hy.2⟩)
    (fun y hy ↦ h.harmonicOnNhd j y ⟨hy.1, fun hyF ↦ hy.2 (h.monotone_set (Nat.le_succ j) hyF)⟩)
    (fun z _ ↦ (h.continuous j).continuousWithinAt)
    (fun z _ ↦ (h.continuous (j + 1)).continuousWithinAt) (fun z hz ↦ ?_) x ⟨hxR, hxF⟩
  rw [hU.frontier_eq] at hz
  by_cases hzF : z ∈ F (j + 1)
  · rw [h.eq_one (j + 1) z hzF]
    exact h.le_one _ _
  · rw [h.eq_zero j z fun hzR ↦ hz.2 ⟨hzR, hzF⟩]
    exact h.nonneg _ _

/-- The solutions of the Dirichlet problems are bounded. -/
private lemma IsExhaustion.bddAbove (h : IsExhaustion A F R s) (x : Space d) :
    BddAbove (range fun j ↦ s j x) :=
  ⟨1, forall_mem_range.2 fun j ↦ h.le_one j x⟩

/-- The limit of the solutions of the Dirichlet problems is harmonic outside `A`. -/
private lemma IsExhaustion.harmonicOnNhd_iSup (h : IsExhaustion A F R s) (hd : d ≠ 0)
    (hA : IsClosed A) : HarmonicOnNhd (fun x ↦ ⨆ j, s j x) Aᶜ := by
  intro x hx
  obtain ⟨t, ht, htA⟩ := Metric.isOpen_iff.1 hA.isOpen_compl x hx
  obtain ⟨j₀, hj₀⟩ := (h.tendsto_radius.eventually_ge_atTop (‖x‖ + t)).exists
  have hsub : ∀ i, ball x t ⊆ ball 0 (R (j₀ + i)) := by
    intro i
    refine ball_subset_ball' ?_
    rw [dist_zero_right, add_comm]
    exact hj₀.trans (h.monotone_radius (Nat.le_add_right j₀ i))
  have hharm := TauCeti.harmonicOnNhd_iSup_of_monotone (F := fun i ↦ s (j₀ + i)) isOpen_ball
    (convex_ball x t).isPreconnected
    (fun i y hy ↦ h.harmonicOnNhd (j₀ + i) y ⟨hsub i hy, fun hyF ↦ htA hy ((h.sets _).2.1 hyF)⟩)
    (fun y _ i k hik ↦ h.monotone hd y (Nat.add_le_add_left hik j₀)) (mem_ball_self ht)
    ⟨1, forall_mem_range.2 fun i ↦ h.le_one (j₀ + i) x⟩
  have heq : (fun y ↦ ⨆ i, s (j₀ + i) y) = fun y ↦ ⨆ j, s j y := by
    funext y
    have := (h.monotone hd y).ciSup_comp_tendsto_atTop (h.bddAbove y)
      (tendsto_add_atTop_nat j₀)
    simpa only [Function.comp_apply, add_comm] using this
  rw [← heq]
  exact hharm x (mem_ball_self ht)

/-- The limit of the solutions of the Dirichlet problems is the harmonic measure of `A`. -/
private lemma IsExhaustion.iSup_eq (h : IsExhaustion A F R s) (hd : d ≠ 0) (hA : IsClosed A) :
    (fun x ↦ ⨆ j, s j x) = harmonicMeasure univ A := by
  have hle : ∀ j x, s j x ≤ ⨆ j, s j x := fun j x ↦ le_ciSup (h.bddAbove x) j
  funext x
  by_cases hx : x ∈ A
  · obtain ⟨j, hj⟩ := h.exists_mem x hx
    rw [harmonicMeasure_of_mem hx]
    exact le_antisymm (ciSup_le fun j ↦ h.le_one j x) ((h.eq_one j x hj).symm.trans_le (hle j x))
  refine le_antisymm (le_harmonicMeasure ⟨trivial, hx⟩ fun v hv ↦ ciSup_le fun j ↦ ?_)
    (harmonicMeasure_le ⟨?_, fun x _ ↦ (h.nonneg 0 x).trans (hle 0 x), fun ξ hξ δ hδ ↦ ?_⟩
      ⟨trivial, hx⟩)
  · -- each solution is below every upper function
    by_cases hxR : x ∈ ball 0 (R j)
    swap
    · rw [h.eq_zero j x hxR]
      exact hv.nonneg x ⟨trivial, hx⟩
    refine hv.le_of_frontier hd hA isOpen_ball isBounded_ball (subset_univ _)
      (fun y hy ↦ h.harmonicOnNhd j y ⟨hy.1, fun hyF ↦ hy.2 ((h.sets j).2.1 hyF)⟩)
      (fun z _ _ δ hδ ↦ Eventually.of_forall fun y ↦ (h.le_one j y).trans
        (le_add_of_nonneg_right hδ.le)) (fun z hz _ δ hδ ↦ ?_) x ⟨hxR, hx⟩
    rw [isOpen_ball.frontier_eq] at hz
    filter_upwards [nhdsWithin_le_nhds ((h.continuous j).continuousAt.eventually_lt_const
      (show s j z < δ by rwa [h.eq_zero j z hz.2])), self_mem_nhdsWithin] with y hy hyA
    linarith [hv.nonneg y ⟨trivial, hyA.2⟩]
  · rw [← compl_eq_univ_sdiff]
    exact (h.harmonicOnNhd_iSup hd hA).superharmonicOn
  · obtain ⟨j, hj⟩ := h.exists_mem ξ hξ
    have h1 : 1 - δ < s j ξ := by
      rw [h.eq_one j ξ hj]
      linarith
    filter_upwards [nhdsWithin_le_nhds ((h.continuous j).continuousAt.eventually_const_lt h1)]
      with x hx
    exact hx.le.trans (hle j x)

/-- The solutions of the Dirichlet problems converge to the harmonic measure of `A`. -/
private lemma IsExhaustion.tendsto (h : IsExhaustion A F R s) (hd : d ≠ 0) (hA : IsClosed A)
    (x : Space d) : Tendsto (fun j ↦ s j x) atTop (𝓝 (harmonicMeasure univ A x)) := by
  rw [← h.iSup_eq hd hA]
  exact tendsto_atTop_ciSup (h.monotone hd x) (h.bddAbove x)

end IsExhaustion

/-- **Exhaustion.** The harmonic measure of the balls is the pointwise limit of continuous functions
`s j` with values in `[0, 1]` that are `1` on a closed subset `F j` of the union of the balls, `0`
outside a ball `B(0, R j)`, and harmonic in `B(0, R j) \ F j`. In the proof `F j` is the union of
finitely many of the balls. -/
theorem exists_exhaustion (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    ∃ (F : ℕ → Set (Space d)) (R : ℕ → ℝ) (s : ℕ → Space d → ℝ),
      (∀ j, IsClosed (F j) ∧ F j ⊆ ballUnion c r ∧ F j ⊆ ball 0 (R j) ∧ 0 < R j) ∧
      (∀ j, Continuous (s j) ∧ (∀ x, 0 ≤ s j x) ∧ (∀ x, s j x ≤ 1) ∧ (∀ x ∈ F j, s j x = 1) ∧
        (∀ x ∉ ball 0 (R j), s j x = 0) ∧ HarmonicOnNhd (s j) (ball 0 (R j) \ F j)) ∧
      ∀ x, Tendsto (fun j ↦ s j x) atTop (𝓝 (harmonicMeasure univ (ballUnion c r) x)) := by
  obtain ⟨F, R, s, h⟩ := exists_isExhaustion hd hr hfin
  exact ⟨F, R, s, h.sets, fun j ↦ ⟨h.continuous j, h.nonneg j, h.le_one j, h.eq_one j, h.eq_zero j,
    h.harmonicOnNhd j⟩, h.tendsto (by omega) (isClosed_ballUnion hfin)⟩

/-- The harmonic measure of the balls is a harmonic function outside the balls. -/
theorem harmonicOnNhd_harmonicMeasure (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    HarmonicOnNhd (harmonicMeasure univ (ballUnion c r)) (ballUnion c r)ᶜ := by
  obtain ⟨F, R, s, h⟩ := exists_isExhaustion hd hr hfin
  rw [← h.iSup_eq (by omega) (isClosed_ballUnion hfin)]
  exact h.harmonicOnNhd_iSup (by omega) (isClosed_ballUnion hfin)

/-- The harmonic measure of the balls is a continuous function on `ℝᵈ`: it has boundary values `1`
at the balls. -/
theorem continuous_harmonicMeasure (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    Continuous (harmonicMeasure univ (ballUnion c r)) := by
  obtain ⟨F, R, s, h⟩ := exists_isExhaustion hd hr hfin
  refine continuous_iff_continuousAt.2 fun ξ ↦ ?_
  by_cases hξ : ξ ∈ ballUnion c r
  swap
  · exact (harmonicOnNhd_harmonicMeasure hd hr hfin ξ hξ).1.continuousAt
  obtain ⟨j, hj⟩ := h.exists_mem ξ hξ
  have h1 : Tendsto (s j) (𝓝 ξ) (𝓝 1) := by
    rw [← h.eq_one j ξ hj]
    exact (h.continuous j).continuousAt
  rw [ContinuousAt, harmonicMeasure_of_mem hξ]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun x ↦ (h.monotone (by omega) x).ge_of_tendsto
      (h.tendsto (by omega) (isClosed_ballUnion hfin) x) j)
    fun x ↦ harmonicMeasure_le_one (Or.inl trivial)

/-- The balls are avoidable from `p` if and only if infinity has positive harmonic measure (p. 223):
there is a harmonic function `u` with values in `[0, 1]` outside the balls that vanishes at the
balls and is positive at `p`. -/
theorem avoidableFrom_iff_exists_harmonic (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) {p : Space d} :
    AvoidableFrom (ballUnion c r) p ↔
      ∃ u : Space d → ℝ, Continuous u ∧ HarmonicOnNhd u (ballUnion c r)ᶜ ∧ (∀ x, 0 ≤ u x) ∧
        (∀ x, u x ≤ 1) ∧ (∀ x ∈ ballUnion c r, u x = 0) ∧ 0 < u p := by
  unfold AvoidableFrom
  constructor
  · intro hp
    refine ⟨fun x ↦ 1 - harmonicMeasure univ (ballUnion c r) x,
      continuous_const.sub (continuous_harmonicMeasure hd hr hfin),
      (harmonicOnNhd_const 1).sub (harmonicOnNhd_harmonicMeasure hd hr hfin),
      fun x ↦ sub_nonneg.2 (harmonicMeasure_le_one (Or.inl trivial)),
      fun x ↦ sub_le_self _ (harmonicMeasure_nonneg (Or.inl trivial)),
      fun x hx ↦ ?_, sub_pos.2 hp⟩
    simp only [harmonicMeasure_of_mem hx, sub_self]
  · rintro ⟨u, huc, huh, -, hu1, huA, hup⟩
    have hpA : p ∉ ballUnion c r := fun h ↦ hup.ne' (huA p h)
    have hv : IsSupersolution univ (ballUnion c r) (fun x ↦ 1 - u x) := by
      refine ⟨?_, fun x _ ↦ sub_nonneg.2 (hu1 x), fun ξ hξ δ hδ ↦ ?_⟩
      · rw [← compl_eq_univ_sdiff]
        exact HarmonicOnNhd.superharmonicOn ((harmonicOnNhd_const 1).sub huh)
      · have h1 : u ξ < δ := by rwa [huA ξ hξ]
        filter_upwards [nhdsWithin_le_nhds (huc.continuousAt.eventually_lt_const h1)] with x hx
        linarith
    refine (harmonicMeasure_le hv ⟨trivial, hpA⟩).trans_lt ?_
    linarith

end UB
