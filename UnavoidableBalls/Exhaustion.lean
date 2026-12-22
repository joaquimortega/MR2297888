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
outside the large ball). The radii of the exhaustion are given by the explicit formula
`R j = j + 1 + ∑ (‖cₙ‖ + rₙ)`, over the balls that meet `closedBall 0 j`.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r : ι → ℝ}

/-- Comparison of a harmonic and a superharmonic function on a bounded open set, when both are
continuous at the points of the boundary, from inside the set. -/
private lemma le_of_frontier_of_continuousWithinAt (hd : 3 ≤ d) {U : Set (Space d)}
    {h v : Space d → ℝ} (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : SuperharmonicOn v U)
    (hh : HarmonicOnNhd h U) (hhc : ∀ z ∈ frontier U, ContinuousWithinAt h U z)
    (hvc : ∀ z ∈ frontier U, ContinuousWithinAt v U z) (hle : ∀ z ∈ frontier U, h z ≤ v z) :
    ∀ x ∈ U, h x ≤ v x := by
  refine SuperharmonicOn.le_of_frontier (by omega) hU hb hv hh fun z hz δ hδ ↦ ?_
  have hlim := (hhc z hz).sub (hvc z hz)
  have hlt : h z - v z < δ := by linarith [hle z hz]
  filter_upwards [hlim.eventually_lt_const hlt] with x hx
  simp only [Pi.sub_apply] at hx
  linarith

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
      have hξr : ‖ξ - c n‖ = r n := by
        refine le_antisymm ?_ (hout ξ hξ.1)
        simpa [mem_closedBall, dist_eq_norm] using hξn
      have hmid : ‖ξ - midpoint ℝ (c n) ξ‖ = r n / 2 := by
        rw [← dist_eq_norm, dist_right_midpoint, dist_comm, dist_eq_norm, hξr]
        norm_num
        ring
      refine ⟨midpoint ℝ (c n) ξ, fun h ↦ ?_, fun x hx hxξ ↦ ?_⟩
      · rw [h, sub_self, norm_zero] at hmid
        linarith [hr n hn]
      have hpar := parallelogram_law_with_norm ℝ (x - c n) (x - ξ)
      have h1 : (x - c n) + (x - ξ) = (2 : ℝ) • (x - midpoint ℝ (c n) ξ) := by
        rw [midpoint_eq_smul_add, invOf_eq_inv]
        module
      have h2 : (x - c n) - (x - ξ) = ξ - c n := by abel
      rw [h1, h2, norm_smul, Real.norm_two, hξr] at hpar
      have h3 : 0 < ‖x - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 hxξ)
      have h4 := hout x hx
      have h5 := (hr n hn).le
      rw [dist_eq_norm, dist_eq_norm, hmid]
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      nlinarith [mul_self_le_mul_self h5 h4, mul_pos h3 h3]
    · have hξR : ‖ξ‖ = R := by
        refine le_antisymm (by simpa using hclos hξ.1) (not_lt.1 fun h ↦ hξ.2 ?_)
        exact ⟨by simpa using h, hξF⟩
      have hsub : ξ - (2 : ℝ) • ξ = -ξ := by module
      refine ⟨(2 : ℝ) • ξ, fun h ↦ ?_, fun x hx hxξ ↦ ?_⟩
      · rw [h, sub_self, eq_comm, neg_eq_zero] at hsub
        rw [hsub, norm_zero] at hξR
        linarith
      have hxR : ‖x‖ ≤ R := by simpa using hclos hx
      have hpar := parallelogram_law_with_norm ℝ (x - (2 : ℝ) • ξ) x
      have h1 : (x - (2 : ℝ) • ξ) + x = (2 : ℝ) • (x - ξ) := by module
      have h2 : (x - (2 : ℝ) • ξ) - x = -((2 : ℝ) • ξ) := by abel
      rw [h1, h2, norm_neg, norm_smul, norm_smul, Real.norm_two, hξR] at hpar
      have h3 : 0 < ‖x - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 hxξ)
      rw [dist_eq_norm, dist_eq_norm, hsub, norm_neg, hξR]
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      nlinarith [mul_self_le_mul_self (norm_nonneg x) hxR, mul_pos h3 h3]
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
    · refine le_of_frontier_of_continuousWithinAt (h := fun _ ↦ 0) hd hU hb hu.superharmonicOn
        (harmonicOnNhd_const 0) (fun _ _ ↦ continuousWithinAt_const) huc' (fun z hz ↦ ?_) x hx
      rw [hug hz]
      exact (hg01 z).1
    · refine le_of_frontier_of_continuousWithinAt (v := fun _ ↦ 1) hd hU hb
        (harmonicOnNhd_const 1).superharmonicOn hu huc' (fun _ _ ↦ continuousWithinAt_const)
        (fun z hz ↦ ?_) x hx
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

/-- The exhaustion of `exists_exhaustion`, together with the properties of the construction that
are used afterwards. -/
private lemma exists_exhaustion_aux (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    ∃ (F : ℕ → Set (Space d)) (R : ℕ → ℝ) (s : ℕ → Space d → ℝ),
      (∀ j, IsClosed (F j) ∧ F j ⊆ ballUnion c r ∧ F j ⊆ ball 0 (R j) ∧ 0 < R j) ∧
      (∀ j, Continuous (s j) ∧ (∀ x, 0 ≤ s j x) ∧ (∀ x, s j x ≤ 1) ∧ (∀ x ∈ F j, s j x = 1) ∧
        (∀ x ∉ ball 0 (R j), s j x = 0) ∧ HarmonicOnNhd (s j) (ball 0 (R j) \ F j)) ∧
      (∀ x, Tendsto (fun j ↦ s j x) atTop (𝓝 (harmonicMeasure univ (ballUnion c r) x))) ∧
      (∀ x, Monotone fun j ↦ s j x) ∧ (∀ x ∈ ballUnion c r, ∃ j, x ∈ F j) ∧
      HarmonicOnNhd (harmonicMeasure univ (ballUnion c r)) (ballUnion c r)ᶜ := by
  set A := ballUnion c r
  have hA : IsClosed A := isClosed_ballUnion hfin
  -- the finitely many balls that meet `closedBall 0 j`
  have hI : ∀ j : ℕ, {n | (closedBall (c n) (r n) ∩ closedBall 0 (j : ℝ)).Nonempty}.Finite :=
    fun j ↦ hfin.finite_nonempty_inter_compact (isCompact_closedBall _ _)
  set I : ℕ → Finset ι := fun j ↦ (hI j).toFinset
  have hImem : ∀ j n, n ∈ I j ↔ (closedBall (c n) (r n) ∩ closedBall 0 (j : ℝ)).Nonempty :=
    fun j n ↦ (hI j).mem_toFinset
  have hImono : ∀ i j, i ≤ j → I i ⊆ I j := by
    intro i j hij n hn
    rw [hImem] at hn ⊢
    exact hn.mono
      (inter_subset_inter_right _ (closedBall_subset_closedBall (by exact_mod_cast hij)))
  have hpos : ∀ n, 0 ≤ ‖c n‖ + r n := fun n ↦ add_nonneg (norm_nonneg _) (hr n).le
  set R : ℕ → ℝ := fun j ↦ (j : ℝ) + 1 + ∑ n ∈ I j, (‖c n‖ + r n) with hRdef
  have hRj : ∀ j : ℕ, (j : ℝ) + 1 ≤ R j := fun j ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun n _ ↦ hpos n)
  have hR0 : ∀ j, 0 < R j := fun j ↦ lt_of_lt_of_le (by positivity) (hRj j)
  have hRmono : ∀ i j, i ≤ j → R i ≤ R j := by
    intro i j hij
    have h1 : (i : ℝ) ≤ j := by exact_mod_cast hij
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n ↦ ‖c n‖ + r n)
      (hImono i j hij) fun n _ _ ↦ hpos n
    simp only [hRdef]
    linarith
  have hball : ∀ j, ∀ n ∈ I j, closedBall (c n) (r n) ⊆ ball 0 (R j) := by
    intro j n hn x hx
    have h1 := Finset.single_le_sum (f := fun n ↦ ‖c n‖ + r n) (fun n _ ↦ hpos n) hn
    have h2 := norm_le_norm_add_norm_sub' x (c n)
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    simp only [hRdef]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  set F : ℕ → Set (Space d) := fun j ↦ ⋃ n ∈ I j, closedBall (c n) (r n)
  have hF : ∀ j, IsClosed (F j) := fun j ↦
    ((I j).finite_toSet.isCompact_biUnion fun n _ ↦ isCompact_closedBall (c n) (r n)).isClosed
  have hFA : ∀ j, F j ⊆ A := fun j ↦
    iUnion₂_subset fun n _ ↦ subset_iUnion (fun n ↦ closedBall (c n) (r n)) n
  have hFR : ∀ j, F j ⊆ ball 0 (R j) := fun j ↦ iUnion₂_subset (hball j)
  have hAF : ∀ x ∈ A, ∀ᶠ j in atTop, x ∈ F j := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with j hj
    refine mem_iUnion₂.2 ⟨n, (hImem j n).2 ⟨x, hn, ?_⟩, hn⟩
    simpa using hj
  have hsol : ∀ j, ∃ s : Space d → ℝ, Continuous s ∧ (∀ x, 0 ≤ s x) ∧ (∀ x, s x ≤ 1) ∧
      (∀ x ∈ F j, s x = 1) ∧ (∀ x ∉ ball 0 (R j), s x = 0) ∧
      HarmonicOnNhd s (ball 0 (R j) \ F j) := by
    intro j
    obtain ⟨s, h1, h2, h3, h4, h5, h6⟩ :=
      exists_dirichlet_solution hd (I j) (fun n _ ↦ hr n) (hR0 j) (hball j)
    refine ⟨s, h1, h2, h3, fun x hx ↦ ?_, h5, h6⟩
    obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 hx
    exact h4 n hn x hxn
  choose s hsc hs0 hs1 hsF hsR hsh using hsol
  have hmono : ∀ x, Monotone fun j ↦ s j x := by
    refine fun x ↦ monotone_nat_of_le_succ fun j ↦ ?_
    by_cases hxR : x ∈ ball 0 (R j)
    swap
    · rw [hsR j x hxR]
      exact hs0 _ _
    by_cases hxF : x ∈ F (j + 1)
    · rw [hsF (j + 1) x hxF]
      exact hs1 _ _
    have hFF : F j ⊆ F (j + 1) := biUnion_subset_biUnion_left (hImono j (j + 1) (Nat.le_succ j))
    set U := ball (0 : Space d) (R j) \ F (j + 1)
    have hU : IsOpen U := isOpen_ball.sdiff (hF _)
    refine le_of_frontier_of_continuousWithinAt hd hU (isBounded_ball.subset sdiff_subset)
      (HarmonicOnNhd.superharmonicOn fun y hy ↦ hsh (j + 1) y
        ⟨ball_subset_ball (hRmono j (j + 1) (Nat.le_succ j)) hy.1, hy.2⟩)
      (fun y hy ↦ hsh j y ⟨hy.1, fun h ↦ hy.2 (hFF h)⟩)
      (fun z _ ↦ (hsc j).continuousWithinAt) (fun z _ ↦ (hsc (j + 1)).continuousWithinAt)
      (fun z hz ↦ ?_) x ⟨hxR, hxF⟩
    rw [hU.frontier_eq] at hz
    by_cases hzF : z ∈ F (j + 1)
    · rw [hsF (j + 1) z hzF]
      exact hs1 _ _
    · rw [hsR j z fun h ↦ hz.2 ⟨h, hzF⟩]
      exact hs0 _ _
  set S : Space d → ℝ := fun x ↦ ⨆ j, s j x
  have hbdd : ∀ x, BddAbove (range fun j ↦ s j x) := fun x ↦
    ⟨1, forall_mem_range.2 fun j ↦ hs1 j x⟩
  have hsS : ∀ j x, s j x ≤ S x := fun j x ↦ le_ciSup (hbdd x) j
  have hlim : ∀ x, Tendsto (fun j ↦ s j x) atTop (𝓝 (S x)) := fun x ↦
    tendsto_atTop_ciSup (hmono x) (hbdd x)
  have hSA : ∀ x ∈ A, S x = 1 := by
    intro x hx
    refine tendsto_nhds_unique (hlim x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hAF x hx] with j hj
    exact (hsF j x hj).symm
  have hSh : HarmonicOnNhd S Aᶜ := by
    intro x hx
    obtain ⟨t, ht, htA⟩ := Metric.isOpen_iff.1 hA.isOpen_compl x hx
    obtain ⟨j₀, hj₀⟩ := exists_nat_ge (‖x‖ + t)
    have hsub : ∀ i, ball x t ⊆ ball 0 (R (j₀ + i)) := by
      intro i
      refine ball_subset_ball' ?_
      have h1 := hRj (j₀ + i)
      have h2 : (j₀ : ℝ) ≤ (j₀ + i : ℕ) := by exact_mod_cast Nat.le_add_right j₀ i
      rw [dist_zero_right]
      linarith
    have hharm := TauCeti.harmonicOnNhd_iSup_of_monotone (F := fun i ↦ s (j₀ + i)) isOpen_ball
      (convex_ball x t).isPreconnected
      (fun i y hy ↦ hsh (j₀ + i) y ⟨hsub i hy, fun h ↦ htA hy (hFA _ h)⟩)
      (fun y _ i k hik ↦ hmono y (Nat.add_le_add_left hik j₀)) (mem_ball_self ht)
      ⟨1, forall_mem_range.2 fun i ↦ hs1 (j₀ + i) x⟩
    have heq : (fun y ↦ ⨆ i, s (j₀ + i) y) = S := by
      funext y
      refine le_antisymm (ciSup_le fun i ↦ hsS _ _) (ciSup_le fun j ↦ ?_)
      refine (hmono y (Nat.le_add_left j j₀)).trans ?_
      exact le_ciSup (f := fun i ↦ s (j₀ + i) y)
        ⟨1, forall_mem_range.2 fun i ↦ hs1 (j₀ + i) y⟩ j
    rw [← heq]
    exact hharm x (mem_ball_self ht)
  have hcompl : univ \ A = Aᶜ := (compl_eq_univ_sdiff A).symm
  -- `S` is an upper function
  have hSsup : IsSupersolution univ A S := by
    refine ⟨?_, fun x _ ↦ (hs0 0 x).trans (hsS 0 x), fun ξ hξ δ hδ ↦ ?_⟩
    · rw [hcompl]
      exact hSh.superharmonicOn
    · obtain ⟨j, hj⟩ := (hAF ξ hξ).exists
      have h1 : 1 - δ < s j ξ := by
        rw [hsF j ξ hj]
        linarith
      filter_upwards [nhdsWithin_le_nhds ((hsc j).continuousAt.eventually_const_lt h1)] with x hx
      exact hx.le.trans (hsS j x)
  -- `S` is below every upper function
  have hle : ∀ v, IsSupersolution univ A v → ∀ j, ∀ x ∉ A, s j x ≤ v x := by
    intro v hv j x hxA
    by_cases hxR : x ∈ ball 0 (R j)
    swap
    · rw [hsR j x hxR]
      exact hv.nonneg x ⟨trivial, hxA⟩
    set U := ball (0 : Space d) (R j) \ A
    have hU : IsOpen U := isOpen_ball.sdiff hA
    have hUA : U ⊆ univ \ A := sdiff_subset_sdiff_left (subset_univ _)
    refine SuperharmonicOn.le_of_frontier (by omega) hU (isBounded_ball.subset sdiff_subset)
      (hv.superharmonicOn.mono hUA) (fun y hy ↦ hsh j y ⟨hy.1, fun h ↦ hy.2 (hFA j h)⟩)
      (fun z hz δ hδ ↦ ?_) x ⟨hxR, hxA⟩
    rw [hU.frontier_eq] at hz
    by_cases hzA : z ∈ A
    · filter_upwards [nhdsWithin_mono z hUA (hv.boundary z hzA δ hδ)] with y hy
      linarith [hs1 j y]
    · have hsz : s j z = 0 := hsR j z fun h ↦ hz.2 ⟨h, hzA⟩
      have hvc : ContinuousAt v z := by
        have h := hv.superharmonicOn.continuousOn
        rw [hcompl] at h
        exact h.continuousAt (hA.isOpen_compl.mem_nhds hzA)
      have h1 : s j z - v z < δ := by
        have h2 := hv.nonneg z ⟨trivial, hzA⟩
        linarith
      filter_upwards [nhdsWithin_le_nhds
        (((hsc j).continuousAt.sub hvc).eventually_lt_const h1)] with y hy
      simp only [Pi.sub_apply] at hy
      linarith
  have hSω : S = harmonicMeasure univ A := by
    funext x
    by_cases hx : x ∈ A
    · rw [hSA x hx, harmonicMeasure_of_mem hx]
    · refine le_antisymm (le_harmonicMeasure ⟨trivial, hx⟩ fun v hv ↦ ?_)
        (harmonicMeasure_le hSsup ⟨trivial, hx⟩)
      exact ciSup_le fun j ↦ hle v hv j x hx
  rw [hSω] at hlim hSh
  exact ⟨F, R, s, fun j ↦ ⟨hF j, hFA j, hFR j, hR0 j⟩,
    fun j ↦ ⟨hsc j, hs0 j, hs1 j, hsF j, hsR j, hsh j⟩, hlim, hmono,
    fun x hx ↦ (hAF x hx).exists, hSh⟩

/-- **Exhaustion.** The harmonic measure of the balls is the limit of the harmonic measures of
finitely many of them in large balls. -/
theorem exists_exhaustion (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    ∃ (F : ℕ → Set (Space d)) (R : ℕ → ℝ) (s : ℕ → Space d → ℝ),
      (∀ j, IsClosed (F j) ∧ F j ⊆ ballUnion c r ∧ F j ⊆ ball 0 (R j) ∧ 0 < R j) ∧
      (∀ j, Continuous (s j) ∧ (∀ x, 0 ≤ s j x) ∧ (∀ x, s j x ≤ 1) ∧ (∀ x ∈ F j, s j x = 1) ∧
        (∀ x ∉ ball 0 (R j), s j x = 0) ∧ HarmonicOnNhd (s j) (ball 0 (R j) \ F j)) ∧
      ∀ x, Tendsto (fun j ↦ s j x) atTop (𝓝 (harmonicMeasure univ (ballUnion c r) x)) := by
  obtain ⟨F, R, s, hF, hs, hlim, -⟩ := exists_exhaustion_aux hd hr hfin
  exact ⟨F, R, s, hF, hs, hlim⟩

/-- The harmonic measure of the balls is a harmonic function outside the balls. -/
theorem harmonicOnNhd_harmonicMeasure (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    HarmonicOnNhd (harmonicMeasure univ (ballUnion c r)) (ballUnion c r)ᶜ := by
  obtain ⟨-, -, -, -, -, -, -, -, h⟩ := exists_exhaustion_aux hd hr hfin
  exact h

/-- The harmonic measure of the balls is a continuous function on `ℝᵈ`: it has boundary values `1`
at the balls. -/
theorem continuous_harmonicMeasure (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    Continuous (harmonicMeasure univ (ballUnion c r)) := by
  obtain ⟨F, R, s, -, hs, hlim, hmono, hAF, hh⟩ := exists_exhaustion_aux hd hr hfin
  refine continuous_iff_continuousAt.2 fun ξ ↦ ?_
  by_cases hξ : ξ ∈ ballUnion c r
  swap
  · exact (hh ξ hξ).1.continuousAt
  obtain ⟨j, hj⟩ := hAF ξ hξ
  have h1 : Tendsto (s j) (𝓝 ξ) (𝓝 1) := by
    rw [← (hs j).2.2.2.1 ξ hj]
    exact (hs j).1.continuousAt
  rw [ContinuousAt, harmonicMeasure_of_mem hξ]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun x ↦ (hmono x).ge_of_tendsto (hlim x) j)
    fun x ↦ harmonicMeasure_le_one (Or.inl trivial)

/-- The balls are avoidable from `p` if and only if infinity has positive harmonic measure (p. 223):
there is a harmonic function `u` with values in `[0, 1]` outside the balls that vanishes at the
balls and is positive at `p`. -/
theorem avoidableFrom_iff_exists_harmonic (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) {p : Space d} :
    AvoidableFrom (ballUnion c r) p ↔
      ∃ u : Space d → ℝ, Continuous u ∧ HarmonicOnNhd u (ballUnion c r)ᶜ ∧ (∀ x, 0 ≤ u x) ∧
        (∀ x, u x ≤ 1) ∧ (∀ x ∈ ballUnion c r, u x = 0) ∧ 0 < u p := by
  have hcompl : univ \ ballUnion c r = (ballUnion c r)ᶜ := (compl_eq_univ_sdiff _).symm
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
      · rw [hcompl]
        exact HarmonicOnNhd.superharmonicOn ((harmonicOnNhd_const 1).sub huh)
      · have h1 : u ξ < δ := by rwa [huA ξ hξ]
        filter_upwards [nhdsWithin_le_nhds (huc.continuousAt.eventually_lt_const h1)] with x hx
        linarith
    refine (harmonicMeasure_le hv ⟨trivial, hpA⟩).trans_lt ?_
    linarith

end UB
