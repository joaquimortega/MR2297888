/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Superharmonic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm

/-!
# The functions `∑ (rₙ / |x - cₙ|)^(d-2)`

These sums are harmonic away from the centres, also for infinitely many balls, and give upper
functions for unions of balls. For one ball they are the harmonic measure (p. 224).

## Implementation notes

The lower bounds in `harmonicMeasure_closedBall` and `harmonicMeasure_closedBall_two` share one
comparison on the annulus between the spheres of radii `s` and `T` (private lemma
`le_of_annulus`).
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r ρ b : ι → ℝ} {U : Set (Space d)}
  {a p x : Space d}

/-- The finite sum `∑_{n ∈ I} (ρₙ / |x - cₙ|)^(d-2)`, the function `u` of the paper. -/
def potential (I : Finset ι) (c : ι → Space d) (ρ : ι → ℝ) (x : Space d) : ℝ :=
  ∑ n ∈ I, (ρ n / ‖x - c n‖) ^ (d - 2)

/-- `(ρ / |x - a|)^(d-2)` is harmonic off `a`. -/
theorem harmonicOnNhd_div_norm_sub_pow (hd : 2 ≤ d) (a : Space d) (s : ℝ) :
    HarmonicOnNhd (fun x : Space d ↦ (s / ‖x - a‖) ^ (d - 2)) {a}ᶜ := by
  have h := (TauCeti.harmonicOnNhd_norm_sub_rpow_two_sub_finrank a).const_smul
    (c := s ^ (d - 2))
  have heq : (fun x : Space d ↦ (s / ‖x - a‖) ^ (d - 2)) =
      s ^ (d - 2) • fun x : Space d ↦ ‖x - a‖ ^ (2 - Module.finrank ℝ (Space d) : ℝ) := by
    funext y
    have he : (2 - d : ℝ) = -((d - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hd]
      push_cast
      ring
    rw [Pi.smul_apply, finrank_euclideanSpace_fin, he, Real.rpow_neg (norm_nonneg _),
      Real.rpow_natCast, div_pow, smul_eq_mul, div_eq_mul_inv]
  rw [heq]
  exact h

theorem harmonicOnNhd_potential (hd : 2 ≤ d) (I : Finset ι) (hU : ∀ n ∈ I, c n ∉ U) :
    HarmonicOnNhd (potential I c ρ) U := by
  exact HarmonicOnNhd.sum fun n hn ↦ (harmonicOnNhd_div_norm_sub_pow hd (c n) (ρ n)).mono
    fun x hx (h : x = c n) ↦ hU n hn (h ▸ hx)

/-- Comparison of the terms at two points: `x` stays at distance at least `η` from the centre `a`,
and at distance at most `M` from `p`. -/
private lemma div_norm_sub_pow_le {a p x : Space d} {η M β : ℝ} (hη : 0 < η) (hx : η ≤ ‖x - a‖)
    (hM : ‖p - x‖ ≤ M) (hp : p ≠ a) (hβ : 0 ≤ β) (k : ℕ) :
    β / ‖x - a‖ ^ k ≤ (1 + M / η) ^ k * (β / ‖p - a‖ ^ k) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hpa : 0 < ‖p - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
  have hxa : 0 < ‖x - a‖ := hη.trans_le hx
  have h1 : ‖p - a‖ ≤ (1 + M / η) * ‖x - a‖ := by
    have h2 : M ≤ M / η * ‖x - a‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      exact mul_le_mul_of_nonneg_left hx hM0
    have h3 := norm_sub_le_norm_sub_add_norm_sub p x a
    linarith
  rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hxa k) (pow_pos hpa k), mul_right_comm,
    ← mul_pow, mul_comm β]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpa.le h1 k) hβ

/-- If `∑ bₙ |p - cₙ|^(2-d)` converges at one point, then `∑ bₙ |x - cₙ|^(2-d)` converges at every
point of an open set without centres. -/
theorem summable_div_norm_sub_pow (hU : IsOpen U) (hc : ∀ n, c n ∉ U) (hb : ∀ n, 0 ≤ b n)
    (hp : ∀ n, p ≠ c n) (hs : Summable fun n ↦ b n / ‖p - c n‖ ^ (d - 2)) (hx : x ∈ U) :
    Summable fun n ↦ b n / ‖x - c n‖ ^ (d - 2) := by
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.1 hU x hx
  have hfar : ∀ n, η ≤ ‖x - c n‖ := fun n ↦ by
    rw [← dist_eq_norm, dist_comm]
    exact not_lt.1 fun h ↦ hc n (hηU h)
  exact Summable.of_nonneg_of_le (fun n ↦ div_nonneg (hb n) (pow_nonneg (norm_nonneg _) _))
    (fun n ↦ div_norm_sub_pow_le hη (hfar n) le_rfl (hp n) (hb n) _)
    (hs.mul_left ((1 + ‖p - x‖ / η) ^ (d - 2)))

/-- The sum of such a series is harmonic. -/
theorem harmonicOnNhd_tsum_div_norm_sub_pow (hd : 2 ≤ d) (hU : IsOpen U) (hc : ∀ n, c n ∉ U)
    (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, p ≠ c n)
    (hs : Summable fun n ↦ b n / ‖p - c n‖ ^ (d - 2)) :
    HarmonicOnNhd (fun x ↦ ∑' n, b n / ‖x - c n‖ ^ (d - 2)) U := by
  refine TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn
    (g := fun (I : Finset ι) x ↦ ∑ n ∈ I, b n / ‖x - c n‖ ^ (d - 2)) (p := atTop) hU
    (Eventually.of_forall fun I ↦ HarmonicOnNhd.sum fun n _ ↦ ?_) fun u hu x₀ hx₀ ↦ ?_
  · have h := ((harmonicOnNhd_div_norm_sub_pow hd (c n) 1).mono
      fun x hx (h : x = c n) ↦ hc n (h ▸ hx)).const_smul (c := b n)
    have heq : (fun x ↦ b n / ‖x - c n‖ ^ (d - 2)) =
        b n • fun x : Space d ↦ (1 / ‖x - c n‖) ^ (d - 2) := by
      funext y
      rw [Pi.smul_apply, smul_eq_mul, div_pow, one_pow, mul_one_div]
    rw [heq]
    exact h
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  set η := ε / 2 with hη
  have hη0 : 0 < η := half_pos hε
  have hfar : ∀ x ∈ ball x₀ η, ∀ n, η ≤ ‖x - c n‖ := fun x hx n ↦ by
    have h1 : ε ≤ dist (c n) x₀ := not_lt.1 fun h ↦ hc n (hεU h)
    have h2 := dist_triangle (c n) x x₀
    rw [dist_comm (c n) x, dist_eq_norm x (c n)] at h2
    rw [mem_ball] at hx
    linarith
  have hnear : ∀ x ∈ ball x₀ η, ‖p - x‖ ≤ ‖p - x₀‖ + η := fun x hx ↦ by
    have h1 := norm_sub_le_norm_sub_add_norm_sub p x₀ x
    rw [mem_ball, dist_comm, dist_eq_norm] at hx
    linarith
  have hunif := tendstoUniformlyOn_tsum (hs.mul_left ((1 + (‖p - x₀‖ + η) / η) ^ (d - 2)))
    (f := fun n x ↦ b n / ‖x - c n‖ ^ (d - 2)) (s := ball x₀ η) fun n x hx ↦ by
      rw [Real.norm_of_nonneg (div_nonneg (hb n) (pow_nonneg (norm_nonneg _) _))]
      exact div_norm_sub_pow_le hη0 (hfar x hx n) (hnear x hx) (hp n) (hb n) _
  exact ⟨ball x₀ η, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hη0), hunif u hu⟩

/-- Comparison in the annulus `s < |y - a| < T`: a harmonic function that is at most `1` outside the
ball of radius `s` and vanishes on the sphere of radius `T` lies below every upper function. -/
private lemma le_of_annulus (hd : d ≠ 0) {s T : ℝ} {h v : Space d → ℝ}
    (hv : IsSupersolution univ (closedBall a s) v) (hh : HarmonicOnNhd h (closedBall a s)ᶜ)
    (h1 : ∀ y ∉ closedBall a s, h y ≤ 1) (h0 : ∀ y, ‖y - a‖ = T → h y = 0)
    (hx : x ∈ ball a T \ closedBall a s) : h x ≤ v x := by
  set V := ball a T \ closedBall a s
  have hVo : IsOpen V := isOpen_ball.sdiff isClosed_closedBall
  have hVsub : V ⊆ univ \ closedBall a s := sdiff_subset_sdiff_left (subset_univ _)
  refine (hv.superharmonicOn.mono hVsub).le_of_frontier hd hVo (isBounded_ball.subset sdiff_subset)
    (hh.mono fun y hy ↦ hy.2) (fun z hz δ hδ ↦ ?_) x hx
  rw [hVo.frontier_eq] at hz
  by_cases hzA : z ∈ closedBall a s
  · filter_upwards [(hv.boundary z hzA δ hδ).filter_mono (nhdsWithin_mono z hVsub),
      self_mem_nhdsWithin] with y hy hyV
    linarith [h1 y hyV.2]
  have hzT : ‖z - a‖ = T := by
    have h2 : z ∈ closedBall a T :=
      closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall hz.1
    rw [← dist_eq_norm]
    exact le_antisymm h2 (not_lt.1 fun h ↦ hz.2 ⟨h, hzA⟩)
  have hcont : ContinuousAt h z := (hh z hzA).1.continuousAt
  have hev : ∀ᶠ y in 𝓝 z, h y < δ := hcont.eventually (gt_mem_nhds (by rwa [h0 z hzT]))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with y hy hyV
  linarith [hv.nonneg y (hVsub hyV)]

/-- For `d ≥ 3` the harmonic measure of the sphere `S(a, s)` at `x` in `ℝᵈ \ B(a, s)` is
`(s / |x - a|)^(d-2)` (p. 224). -/
theorem harmonicMeasure_closedBall (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (hx : x ∉ closedBall a s) :
    harmonicMeasure univ (closedBall a s) x = (s / ‖x - a‖) ^ (d - 2) := by
  have hxa : s < ‖x - a‖ := by rwa [mem_closedBall, not_le, dist_eq_norm] at hx
  have hk : d - 2 ≠ 0 := by omega
  have hfar : ∀ y ∉ closedBall a s, s < ‖y - a‖ := fun y hy ↦ by
    rwa [mem_closedBall, not_le, dist_eq_norm] at hy
  have hharm : HarmonicOnNhd (fun y : Space d ↦ (s / ‖y - a‖) ^ (d - 2)) (closedBall a s)ᶜ :=
    (harmonicOnNhd_div_norm_sub_pow (by omega) a s).mono
      fun y hy (h : y = a) ↦ hy (h ▸ mem_closedBall_self hs.le)
  have hxA : x ∈ univ \ closedBall a s := ⟨mem_univ _, hx⟩
  have hsup : IsSupersolution univ (closedBall a s) fun y ↦ (s / ‖y - a‖) ^ (d - 2) := by
    refine ⟨(hharm.mono fun y (hy : y ∈ univ \ closedBall a s) ↦ hy.2).superharmonicOn,
      fun y _ ↦ pow_nonneg (div_nonneg hs.le (norm_nonneg _)) _, fun ξ hξ δ hδ ↦ ?_⟩
    by_cases hξa : ξ = a
    · subst hξa
      filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds ξ hs),
        self_mem_nhdsWithin] with y h1 h2
      exact absurd h1 h2.2
    have hpos : 0 < ‖ξ - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hξa)
    have hcont : ContinuousAt (fun y : Space d ↦ (s / ‖y - a‖) ^ (d - 2)) ξ :=
      (continuousAt_const.div (continuous_sub_right a).norm.continuousAt hpos.ne').pow _
    have h1 : 1 ≤ (s / ‖ξ - a‖) ^ (d - 2) := by
      rw [mem_closedBall, dist_eq_norm] at hξ
      exact one_le_pow₀ ((one_le_div hpos).2 hξ)
    refine mem_nhdsWithin_of_mem_nhds ?_
    exact hcont.eventually (le_mem_nhds (by linarith))
  refine le_antisymm (harmonicMeasure_le hsup hxA) (le_harmonicMeasure hxA fun v hv ↦ ?_)
  have hlim : Tendsto (fun T : ℝ ↦ (s / ‖x - a‖) ^ (d - 2) - (s / T) ^ (d - 2)) atTop
      (𝓝 ((s / ‖x - a‖) ^ (d - 2) - 0 ^ (d - 2))) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.div_atTop tendsto_id).pow _)
  rw [zero_pow hk, sub_zero] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop ‖x - a‖] with T hT
  have hsT : s < T := hxa.trans hT
  refine le_of_annulus (h := fun y ↦ (s / ‖y - a‖) ^ (d - 2) - (s / T) ^ (d - 2)) (by omega)
    hv (hharm.sub (harmonicOnNhd_const _)) (fun y hy ↦ ?_) 
    (fun y (hy : ‖y - a‖ = T) ↦ by rw [hy, sub_self])
    ⟨by rwa [mem_ball, dist_eq_norm], hx⟩
  have h1 : (s / ‖y - a‖) ^ (d - 2) ≤ 1 :=
    pow_le_one₀ (div_nonneg hs.le (norm_nonneg _))
      (div_le_one_of_le₀ (hfar y hy).le (norm_nonneg _))
  have h2 : 0 ≤ (s / T) ^ (d - 2) := pow_nonneg (div_nonneg hs.le (hs.trans hsT).le) _
  linarith

/-- In the plane a single disk hides infinity (p. 223). -/
theorem harmonicMeasure_closedBall_two {a x : Space 2} {s : ℝ} (hs : 0 < s) :
    harmonicMeasure univ (closedBall a s) x = 1 := by
  by_cases hx : x ∈ closedBall a s
  · exact harmonicMeasure_of_mem hx
  have hxa : s < ‖x - a‖ := by rwa [mem_closedBall, not_le, dist_eq_norm] at hx
  have hxA : x ∈ univ \ closedBall a s := ⟨mem_univ _, hx⟩
  refine le_antisymm (harmonicMeasure_le_one (Or.inl (mem_univ _)))
    (le_harmonicMeasure hxA fun v hv ↦ ?_)
  have hlim : Tendsto (fun T : ℝ ↦ 1 - Real.log (‖x - a‖ / s) / Real.log (T / s)) atTop
      (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hs)))
  rw [sub_zero] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop ‖x - a‖] with T hT
  have hsT : s < T := hxa.trans hT
  have hlog : 0 < Real.log (T / s) := Real.log_pos ((one_lt_div hs).2 hsT)
  have hharm : HarmonicOnNhd (fun y : Space 2 ↦ 1 - Real.log (‖y - a‖ / s) / Real.log (T / s))
      (closedBall a s)ᶜ := by
    intro y hy
    have hya : y ≠ a := fun h ↦ hy (h ▸ mem_closedBall_self hs.le)
    have h := (harmonicAt_const (x := y) (1 + Real.log s / Real.log (T / s))).sub
      ((TauCeti.harmonicAt_log_norm_sub_of_finrank_eq_two
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) hya).const_smul
          (c := (Real.log (T / s))⁻¹))
    refine (harmonicAt_congr_nhds ?_).1 h
    filter_upwards [eventually_ne_nhds hya] with z hz
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hz)) hs.ne']
    ring
  refine le_of_annulus (h := fun y ↦ 1 - Real.log (‖y - a‖ / s) / Real.log (T / s))
    two_ne_zero hv hharm (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    ⟨by rwa [mem_ball, dist_eq_norm], hx⟩
  · rw [mem_closedBall, not_le, dist_eq_norm] at hy
    exact sub_le_self _ (div_nonneg (Real.log_nonneg ((one_le_div hs).2 hy.le)) hlog.le)
  · rw [hy, div_self hlog.ne', sub_self]

end UB
