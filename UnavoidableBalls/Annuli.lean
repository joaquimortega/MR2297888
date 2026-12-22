/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.Kernel

/-!
# Balls in one annulus, and the iteration over the annuli

`UB.le_harmonicMeasure_ball` is the comparison at the heart of Lemmas 1 and 2 of the paper: it
bounds from below the probability of hitting the balls with centres in an annulus of radius `R`
before leaving the ball of radius `16 R`. `UB.one_sub_le_of_annulus` inserts it in the iteration
`P_{j+1} ≤ Q_j P_j`, and `UB.not_avoidableFrom_of_not_summable` is the resulting criterion, from
which Theorems 1 and 2 follow.

## Implementation notes

`UB.half_pow_mul_sum_le_potential_sub` is the lower bound on `B(0, R)` used both in the iteration
here and in the proof of Lemma 1.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ} {ι : Type*} {c : ι → Space d} {r ρ : ι → ℝ} {A : Set (Space d)} {x : Space d}
  {R K : ℝ}

/-- The values of `∑ (ρₙ / |x - cₙ|)^(d-2)` on `B(0, R)`, for centres with `R ≤ |cₙ| ≤ 2R`,
corrected by the terms `(ρₙ / 14R)^(d-2)`. -/
theorem half_pow_mul_sum_le_potential_sub (hd : 3 ≤ d) (I : Finset ι) (hR : 0 < R)
    (hρ : ∀ n ∈ I, 0 < ρ n) (hlo : ∀ n ∈ I, R ≤ ‖c n‖) (hhi : ∀ n ∈ I, ‖c n‖ ≤ 2 * R)
    (hx : ‖x‖ ≤ R) (hne : ∀ n ∈ I, x ≠ c n) :
    (1 / 2) ^ (d - 1) * ∑ n ∈ I, (ρ n / ‖c n‖) ^ (d - 2) ≤
      potential I c ρ x - ∑ n ∈ I, (ρ n / (14 * R)) ^ (d - 2) := by
  obtain ⟨κ, rfl⟩ : ∃ κ, d = κ + 2 := ⟨d - 2, by omega⟩
  rw [show κ + 2 - 1 = κ + 1 by omega, Nat.add_sub_cancel, potential, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rw [Nat.add_sub_cancel]
  have hcn : 0 < ‖c n‖ := hR.trans_le (hlo n hn)
  set a := ρ n / ‖c n‖ with ha
  have ha0 : 0 ≤ a := div_nonneg (hρ n hn).le hcn.le
  have h1 : a / 2 ≤ ρ n / ‖x - c n‖ := by
    rw [ha, div_div]
    refine div_le_div_of_nonneg_left (hρ n hn).le (norm_pos_iff.2 (sub_ne_zero.2 (hne n hn))) ?_
    linarith [norm_sub_le x (c n), hlo n hn]
  have h2 : ρ n / (14 * R) ≤ a / 4 := by
    rw [ha, div_div]
    exact div_le_div_of_nonneg_left (hρ n hn).le (by positivity) (by linarith [hhi n hn])
  have h3 : (a / 2) ^ κ ≤ (ρ n / ‖x - c n‖) ^ κ := pow_le_pow_left₀ (by positivity) h1 _
  have h4 : (ρ n / (14 * R)) ^ κ ≤ (a / 4) ^ κ :=
    pow_le_pow_left₀ (div_nonneg (hρ n hn).le (by positivity)) h2 _
  have h5 : (1 / 2 : ℝ) ^ κ ≤ 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have h6 : (a / 2) ^ κ = a ^ κ * (1 / 2) ^ κ := by rw [← mul_pow, mul_one_div]
  have h7 : (a / 4) ^ κ = a ^ κ * (1 / 2) ^ κ * (1 / 2) ^ κ := by
    rw [← mul_pow, ← mul_pow]
    ring_nf
  have h8 : 0 ≤ a ^ κ * (1 / 2) ^ κ := by positivity
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left h5 h8]

/-- The comparison of Lemma 1. Let the closed set `A` contain the closed balls `B(cₙ, ρₙ)`, `n ∈ I`,
with `|cₙ| ≤ 2R`, and let `u = ∑ (ρₙ / |x - cₙ|)^(d-2)` be at most `K` on the boundary of `A`. Then
the harmonic measure of `A` in `B(0, 16R)` is at least `(u - ∑ (ρₙ / 14R)^(d-2)) / K`. -/
theorem le_harmonicMeasure_ball (hd : 3 ≤ d) (hA : IsClosed A) (I : Finset ι) (hR : 0 < R)
    (hρ : ∀ n ∈ I, 0 < ρ n) (hsub : ∀ n ∈ I, closedBall (c n) (ρ n) ⊆ A)
    (hc : ∀ n ∈ I, ‖c n‖ ≤ 2 * R) (hK : 0 < K)
    (hu : ∀ ξ ∈ frontier A, ‖ξ‖ ≤ 16 * R → potential I c ρ ξ ≤ K)
    (hx : x ∈ ball 0 (16 * R) \ A) :
    (potential I c ρ x - ∑ n ∈ I, (ρ n / (14 * R)) ^ (d - 2)) / K ≤
      harmonicMeasure (ball 0 (16 * R)) A x := by
  refine le_harmonicMeasure hx fun v hv ↦ ?_
  set U := ball (0 : Space d) (16 * R) \ A
  set b := ∑ n ∈ I, (ρ n / (14 * R)) ^ (d - 2)
  have hU : IsOpen U := isOpen_ball.sdiff hA
  have hcA : ∀ n ∈ I, c n ∈ interior A := fun n hn ↦
    interior_maximal (ball_subset_closedBall.trans (hsub n hn)) isOpen_ball
      (mem_ball_self (hρ n hn))
  have hharm : HarmonicOnNhd (potential I c ρ) U :=
    harmonicOnNhd_potential (by omega) I fun n hn h ↦ h.2 (interior_subset (hcA n hn))
  set g : Space d → ℝ := fun y ↦ (potential I c ρ y - b) / K with hgdef
  have hg : HarmonicOnNhd g U := by
    have : g = K⁻¹ • (potential I c ρ - fun _ ↦ b) := by
      funext y
      simp [hgdef, div_eq_inv_mul]
    rw [this]
    exact fun y hy ↦ ((hharm y hy).sub (harmonicAt_const b)).const_smul
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun n hn ↦
    pow_nonneg (div_nonneg (hρ n hn).le (by positivity)) _
  have key : ∀ y ∈ U, g y ≤ v y := by
    refine hv.superharmonicOn.le_of_frontier (by omega) hU
      (isBounded_ball.subset sdiff_subset) hg fun z hz δ hδ ↦ ?_
    have hzR : ‖z‖ ≤ 16 * R := by
      simpa using closure_ball_subset_closedBall (closure_mono sdiff_subset hz.1)
    have hzA : z ∉ interior A := by
      have : z ∈ closure Aᶜ := closure_mono (show U ⊆ Aᶜ from fun _ hy ↦ hy.2) hz.1
      rwa [closure_compl] at this
    have hcont : ContinuousAt (potential I c ρ) z :=
      ((harmonicOnNhd_potential (U := {z}) (by omega) I fun n hn h ↦
        hzA (mem_singleton_iff.1 h ▸ hcA n hn)) z rfl).1.continuousAt
    have hcont' : ContinuousAt g z := (hcont.sub continuousAt_const).div_const K
    by_cases hzmem : z ∈ A
    · have hle : (potential I c ρ z - b) / K ≤ 1 := by
        rw [div_le_one hK]
        have := hu z ⟨subset_closure hzmem, hzA⟩ hzR
        linarith
      have h1 : ∀ᶠ y in 𝓝 z, g y < 1 + δ / 2 :=
        hcont'.eventually_lt_const (show (potential I c ρ z - b) / K < _ by linarith)
      filter_upwards [nhdsWithin_le_nhds h1, hv.boundary z hzmem (δ / 2) (half_pos hδ)]
        with y hy1 hy2
      linarith
    · have hznorm : ‖z‖ = 16 * R := by
        refine le_antisymm hzR (not_lt.1 fun hlt ↦ ?_)
        rw [hU.frontier_eq] at hz
        exact hz.2 ⟨mem_ball_zero_iff.2 hlt, hzmem⟩
      have hle : potential I c ρ z ≤ b := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hdist : 14 * R ≤ ‖z - c n‖ := by
          have h1 := norm_sub_norm_le z (c n)
          have h2 := hc n hn
          linarith
        exact pow_le_pow_left₀ (div_nonneg (hρ n hn).le (norm_nonneg _))
          (div_le_div_of_nonneg_left (hρ n hn).le (by positivity) hdist) _
      have h1 : ∀ᶠ y in 𝓝 z, g y < δ :=
        hcont'.eventually_lt_const (show (potential I c ρ z - b) / K < δ from
          lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg (by linarith) hK.le) hδ)
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy1 hy2
      have := hv.nonneg y hy2
      linarith
  exact key x hx

/-- One step of the iteration (`P_{j+1} ≤ Q_j P_j`): let `v` be an upper function for the harmonic
measure of `A` in `ℝᵈ \ A`. If `1 - v ≤ m` on `B(0, 16R)` and the harmonic measure of `A` in
`B(0, 16R)` is at least `δ` on `B(0, R)`, then `1 - v ≤ m (1 - δ)` on `B(0, R)`. -/
theorem one_sub_le_of_annulus (hA : IsClosed A) {v : Space d → ℝ}
    (hv : IsSupersolution univ A v) (hR : 0 < R) {m δ : ℝ} (hm : 0 ≤ m)
    (hvm : ∀ x ∈ closedBall 0 (16 * R) \ A, 1 - v x ≤ m)
    (hδ : ∀ x ∈ closedBall 0 R \ A, δ ≤ harmonicMeasure (ball 0 (16 * R)) A x) :
    ∀ x ∈ closedBall 0 R \ A, 1 - v x ≤ m * (1 - δ) := by
  intro x hx
  have hxR : ‖x‖ ≤ R := by simpa using hx.1
  rcases hm.eq_or_lt with rfl | hm'
  · rw [zero_mul]
    exact hvm x ⟨mem_closedBall_zero_iff.2 (by linarith), hx.2⟩
  have hsubset : ball (0 : Space d) (16 * R) \ A ⊆ univ \ A :=
    sdiff_subset_sdiff_left (subset_univ _)
  have hopen : IsOpen (ball (0 : Space d) (16 * R) \ A) := isOpen_ball.sdiff hA
  have hv' : IsSupersolution (ball 0 (16 * R)) A (fun y ↦ m⁻¹ * (v y + (m - 1))) := by
    refine ⟨((hv.superharmonicOn.mono hsubset).add_const hopen (m - 1)).const_mul
      (inv_nonneg.2 hm), fun y hy ↦ ?_, fun ξ hξ ε hε ↦ ?_⟩
    · have := hvm y ⟨ball_subset_closedBall hy.1, hy.2⟩
      exact mul_nonneg (inv_nonneg.2 hm) (by linarith)
    · filter_upwards [nhdsWithin_mono ξ hsubset (hv.boundary ξ hξ (m * ε) (mul_pos hm' hε))]
        with y hy
      rw [le_inv_mul_iff₀ hm']
      linarith
  have h1 := (hδ x hx).trans
    (harmonicMeasure_le hv' ⟨mem_ball_zero_iff.2 (by linarith [norm_nonneg x]), hx.2⟩)
  rw [le_inv_mul_iff₀ hm'] at h1
  linarith

/-- **The criterion for unavoidable sets.** Let `A` be closed, `0 ∉ A`, `lam > 0`, and for each `k`
let `I k` be a finite set of indices with `lam 2ᵏ ≤ |cₙ| ≤ lam 2ᵏ⁺¹` and `B(cₙ, ρ k n) ⊆ A`. If
`u_k = ∑_{n ∈ I k} (ρ k n / |x - cₙ|)^(d-2) ≤ K k` on the boundary of `A` in `B(0, 16 lam 2ᵏ)` and
`∑_k (1 / K k) ∑_{n ∈ I k} (ρ k n / |cₙ|)^(d-2) = ∞`, then `A` is unavoidable. -/
theorem not_avoidableFrom_of_not_summable (hd : 3 ≤ d) (hA : IsClosed A)
    (h0 : (0 : Space d) ∉ A) {lam : ℝ} (hlam : 0 < lam) (I : ℕ → Finset ι) (ρ : ℕ → ι → ℝ)
    (K : ℕ → ℝ) (hρ : ∀ k, ∀ n ∈ I k, 0 < ρ k n)
    (hsub : ∀ k, ∀ n ∈ I k, closedBall (c n) (ρ k n) ⊆ A)
    (hlo : ∀ k, ∀ n ∈ I k, lam * 2 ^ k ≤ ‖c n‖)
    (hhi : ∀ k, ∀ n ∈ I k, ‖c n‖ ≤ lam * 2 ^ (k + 1)) (hK : ∀ k, 0 < K k)
    (hu : ∀ k, ∀ ξ ∈ frontier A, ‖ξ‖ ≤ 16 * (lam * 2 ^ k) → potential (I k) c (ρ k) ξ ≤ K k)
    (hdiv : ¬ Summable fun k ↦ (∑ n ∈ I k, (ρ k n / ‖c n‖) ^ (d - 2)) / K k) :
    ¬ AvoidableFrom A 0 := by
  intro hav
  set R : ℕ → ℝ := fun k ↦ lam * 2 ^ k with hRdef
  set δ : ℕ → ℝ := fun k ↦
    (1 / 2) ^ (d - 1) * ((∑ n ∈ I k, (ρ k n / ‖c n‖) ^ (d - 2)) / K k) with hδdef
  have hR : ∀ k, 0 < R k := fun k ↦ mul_pos hlam (by positivity)
  have hstep : ∀ k, ∀ x ∈ closedBall 0 (R k) \ A,
      δ k ≤ harmonicMeasure (ball 0 (16 * R k)) A x := by
    intro k x hx
    have hxR : ‖x‖ ≤ R k := by simpa using hx.1
    have h2 : ∀ n ∈ I k, ‖c n‖ ≤ 2 * R k := fun n hn ↦
      (hhi k n hn).trans_eq (by simp only [hRdef, pow_succ]; ring)
    have hxD : x ∈ ball (0 : Space d) (16 * R k) \ A :=
      ⟨mem_ball_zero_iff.2 (by linarith [norm_nonneg x, hR k]), hx.2⟩
    refine le_trans ?_ (le_harmonicMeasure_ball hd hA (I k) (hR k) (hρ k) (hsub k) h2 (hK k)
      (hu k) hxD)
    simp only [hδdef]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hK k).le
    exact half_pow_mul_sum_le_potential_sub hd (I k) (hR k) (hρ k) (hlo k) h2 hxR
      fun n hn h ↦ hx.2 (hsub k n hn (h ▸ mem_closedBall_self (hρ k n hn).le))
  have h0mem : ∀ k, (0 : Space d) ∈ closedBall 0 (R k) \ A := fun k ↦
    ⟨mem_closedBall_self (hR k).le, h0⟩
  have hδ0 : ∀ k, 0 ≤ δ k := fun k ↦ mul_nonneg (by positivity)
    (div_nonneg (Finset.sum_nonneg fun n hn ↦
      pow_nonneg (div_nonneg (hρ k n hn).le (norm_nonneg _)) _) (hK k).le)
  have hδ1 : ∀ k, δ k ≤ 1 := fun k ↦
    (hstep k 0 (h0mem k)).trans (harmonicMeasure_le_one
      (Or.inl (mem_ball_self (by linarith [hR k]))))
  have hδns : ¬ Summable δ := fun h ↦
    hdiv ((summable_mul_left_iff (pow_ne_zero _ (by norm_num))).1 h)
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, ¬ Summable fun j : ℕ ↦ δ (i + 4 * j) := by
    by_contra! hc
    refine hδns ((((Equiv.prodComm (Fin 4) ℕ).trans (Nat.divModEquiv 4).symm).summable_iff).1 ?_)
    refine (summable_prod_of_nonneg fun _ ↦ hδ0 _).2
      ⟨fun i ↦ (hc i).congr fun j ↦ ?_, Summable.of_finite⟩
    simp [Nat.divModEquiv, add_comm, mul_comm]
  obtain ⟨v, hv, hv0⟩ := exists_isSupersolution_lt (D := univ) (x := (0 : Space d))
    ⟨mem_univ _, h0⟩ hav
  have hiter : ∀ N j : ℕ, ∀ x ∈ closedBall 0 (R (i + 4 * j)) \ A,
      1 - v x ≤ ∏ l ∈ Finset.range N, (1 - δ (i + 4 * (j + l))) := by
    intro N
    induction N with
    | zero =>
      intro j x hx
      have := hv.nonneg x ⟨mem_univ _, hx.2⟩
      simpa using this
    | succ N ih =>
      intro j x hx
      have h16 : R (i + 4 * (j + 1)) = 16 * R (i + 4 * j) := by
        simp only [hRdef, mul_add, ← add_assoc, pow_add]
        ring
      have hprod : ∏ l ∈ Finset.range (N + 1), (1 - δ (i + 4 * (j + l))) =
          (∏ l ∈ Finset.range N, (1 - δ (i + 4 * (j + 1 + l)))) * (1 - δ (i + 4 * j)) := by
        rw [Finset.prod_range_succ', add_zero]
        simp only [add_assoc, add_comm 1]
      rw [hprod]
      exact one_sub_le_of_annulus hA hv (hR _)
        (Finset.prod_nonneg fun l _ ↦ sub_nonneg.2 (hδ1 _)) (h16 ▸ ih (j + 1)) (hstep _) x hx
  have htend : Tendsto (fun N ↦ Real.exp (-∑ l ∈ Finset.range N, δ (i + 4 * l))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ hδ0 _).1 hi)
  have hle : 1 - v 0 ≤ 0 := by
    refine ge_of_tendsto' htend fun N ↦ (hiter N 0 0 (h0mem _)).trans ?_
    simp only [zero_add]
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun l _ ↦ sub_nonneg.2 (hδ1 _))
      fun l _ ↦ Real.one_sub_le_exp_neg _
  linarith

end UB
