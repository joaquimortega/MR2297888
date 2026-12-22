/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.ExamplesLattice
public import UnavoidableBalls.Summable
public import UnavoidableBalls.TheoremOne

/-!
# Examples: Akeroyd's question, Proposition 2 and Theorem 3

Clusters of small balls contribute less to the harmonic measure than the balls would one by one.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ}

/-! ### The theorems -/

/-- **Akeroyd's question in space** (p. 224): there are unavoidable, separated balls that satisfy
(1.2) and whose solid angles, comparable to `(rₙ / |cₙ|)^(d-1)`, have an arbitrarily small sum. -/
theorem exists_unavoidable_small_solid_angle (hd : 3 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ (c : ℕ → Space d) (r : ℕ → ℝ), IsBallConfiguration c r ∧ IsSeparated c ∧
      (∃ M, ∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ M) ∧ ¬ AvoidableFrom (ballUnion c r) 0 ∧
      (Summable fun n ↦ (r n / ‖c n‖) ^ (d - 1)) ∧ ∑' n, (r n / ‖c n‖) ^ (d - 1) < η := by
  have hκ : d - 2 ≠ 0 := by omega
  have hκR : (0 : ℝ) < (d - 2 : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hκ)
  set α : ℝ := 2 / (d - 2 : ℕ) with hα
  have hα0 : 0 < α := div_pos two_pos hκR
  -- the solid angles are summable over the whole lattice
  set s : ℝ := (1 + α) * (d - 1 : ℕ)
  have hs : (d : ℝ) < s := by
    have h1 : α * (d - 2 : ℕ) = 2 := div_mul_cancel₀ _ hκR.ne'
    have h2 : ((d - 1 : ℕ) : ℝ) = (d - 2 : ℕ) + 1 := by
      exact_mod_cast (show d - 1 = d - 2 + 1 by omega)
    have h3 : (d : ℝ) = (d - 2 : ℕ) + 2 := by
      exact_mod_cast (show d = d - 2 + 2 by omega)
    simp only [s, h2]
    nlinarith
  have hf := summable_norm_lat_rpow (d := d) hs
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin d → ℤ),
      ∑' z : {z // z ∉ S}, ‖lat z.val‖ ^ (-s) < η :=
    ((tendsto_tsum_compl_atTop_zero fun z : Fin d → ℤ ↦ ‖lat z‖ ^ (-s)).eventually
      (gt_mem_nhds hη)).exists
  set m₀ : ℝ := 1 + ∑ z ∈ S, ‖lat z‖
  have hm₀ : 1 ≤ m₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hnotS : ∀ z : Far d m₀, z.val ∉ S := by
    intro z hz
    have h1 : ‖lat z.val‖ ≤ ∑ z ∈ S, ‖lat z‖ :=
      Finset.single_le_sum (f := fun z ↦ ‖lat z‖) (fun _ _ ↦ norm_nonneg _) hz
    have h2 : 1 + ∑ z ∈ S, ‖lat z‖ ≤ ‖lat z.val‖ := z.property
    linarith
  set c : Far d m₀ → Space d := fun z ↦ lat z.val
  set r : Far d m₀ → ℝ := fun z ↦ 1 / 4 * ‖c z‖ ^ (-α) with hr
  have h1 : ∀ z : Far d m₀, 1 ≤ ‖c z‖ := fun z ↦ hm₀.trans z.property
  have h0 : ∀ z : Far d m₀, 0 < ‖c z‖ := fun z ↦ zero_lt_one.trans_le (h1 z)
  have hr0 : ∀ z, 0 < r z := fun z ↦
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (h0 z) _)
  have hr4 : ∀ z, r z ≤ 1 / 4 := fun z ↦
    mul_le_of_le_one_right (by norm_num)
      (Real.rpow_le_one_of_one_le_of_nonpos (h1 z) (neg_nonpos.2 hα0.le))
  obtain ⟨hconf, hsep⟩ : IsBallConfiguration c r ∧ IsSeparated c :=
    lattice_config Subtype.val_injective hr0 hr4 h1
  -- the growth condition
  have hgrowth : ∀ z, r z ^ (d - 2) * ‖c z‖ ^ 2 = (1 / 4) ^ (d - 2) := by
    intro z
    have h2 : (‖c z‖ ^ (-α)) ^ (d - 2) = (‖c z‖ ^ 2)⁻¹ := by
      rw [← Real.rpow_mul_natCast (norm_nonneg _), neg_mul,
        show α * (d - 2 : ℕ) = (2 : ℕ) by simp only [hα, Nat.cast_ofNat]; field_simp,
        Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
    have := (h0 z).ne'
    simp only [hr, mul_pow (1 / 4 : ℝ), h2]
    field_simp
  -- the balls are unavoidable
  obtain ⟨φ, hφ, δ, hδ, hcube⟩ := exists_far_cubes hd m₀
  have hdiv : ¬ Summable fun z ↦ (r z / ‖c z‖) ^ (d - 2) := by
    have hterm : ∀ z, (r z / ‖c z‖) ^ (d - 2) = (1 / 4) ^ (d - 2) * (1 / ‖c z‖ ^ d) := by
      intro z
      have := (h0 z).ne'
      have h2 : ‖c z‖ ^ d = ‖c z‖ ^ (d - 2) * ‖c z‖ ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ d)]
      rw [← hgrowth z, h2, div_pow]
      field_simp
    intro h
    refine not_summable_sigma (κ := fun k ↦ Fin d → Fin (2 ^ k))
      (g := fun n ↦ (r (φ n) / ‖c (φ n)‖) ^ (d - 2))
      (fun n ↦ pow_nonneg (div_nonneg (hr0 _).le (norm_nonneg _)) _)
      (u := fun _ ↦ (1 / 4) ^ (d - 2) * δ) (fun _ ↦ by positivity)
      (by simp [summable_const_iff, hδ.ne']) (fun k ↦ ?_) (h.comp_injective hφ)
    simp only [hterm, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcube k) (by positivity)
  have hunav : ¬ AvoidableFrom (ballUnion c r) 0 := fun hav ↦
    hdiv (theorem1 hd hconf hsep ⟨_, fun z ↦ (hgrowth z).le⟩ hav)
  -- the solid angles
  have hle : ∀ z, (r z / ‖c z‖) ^ (d - 1) ≤ ‖c z‖ ^ (-s) := by
    intro z
    have h2 : r z / ‖c z‖ ≤ ‖c z‖ ^ (-(1 + α)) := by
      rw [neg_add, Real.rpow_add (h0 z), Real.rpow_neg_one, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num))
        (norm_nonneg _)
    refine (pow_le_pow_left₀ (div_nonneg (hr0 z).le (norm_nonneg _)) h2 _).trans_eq ?_
    rw [← Real.rpow_mul_natCast (norm_nonneg _), neg_mul]
  have hpos : ∀ z, 0 ≤ (r z / ‖c z‖) ^ (d - 1) := fun z ↦
    pow_nonneg (div_nonneg (hr0 z).le (norm_nonneg _)) _
  have hfar : Summable fun z : Far d m₀ ↦ ‖c z‖ ^ (-s) :=
    hf.comp_injective Subtype.val_injective
  have hsum : Summable fun z ↦ (r z / ‖c z‖) ^ (d - 1) := hfar.of_nonneg_of_le hpos hle
  have hlt : ∑' z, (r z / ‖c z‖) ^ (d - 1) < η := by
    refine (hsum.tsum_le_tsum hle hfar).trans_lt (lt_of_le_of_lt ?_ hS)
    exact Summable.tsum_le_tsum_of_inj
      (g := fun z : {z // z ∉ S} ↦ ‖lat z.val‖ ^ (-s))
      (fun z : Far d m₀ ↦ (⟨z.val, hnotS z⟩ : {z // z ∉ S}))
      (fun a b h ↦ Subtype.ext (congrArg (fun w : {z // z ∉ S} ↦ w.val) h))
      (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun _ ↦ le_rfl) hfar (hf.subtype _)
  -- reindexing
  have : Infinite (Far d m₀) := by
    refine Infinite.of_injective (fun k : ℕ ↦ φ ⟨k, fun _ ↦ ⟨0, pow_pos two_pos _⟩⟩)
      fun a b h ↦ congrArg Sigma.fst (hφ h)
  obtain ⟨e⟩ : Nonempty (ℕ ≃ Far d m₀) := nonempty_equiv_of_countable
  refine ⟨c ∘ e, r ∘ e, hconf.comp_equiv e, hsep.comp_equiv e,
    ⟨_, fun n ↦ (hgrowth (e n)).le⟩, ?_, e.summable_iff.2 hsum, ?_⟩
  · rwa [ballUnion_comp_equiv]
  · exact (e.tsum_eq fun z ↦ (r z / ‖c z‖) ^ (d - 1)).trans_lt hlt


/-- A sequence of clusters: if the balls of the cluster `j` (a nonempty finite set of indices) have
centres at distance at least `a j` from the origin, and
`∑_{i} |x - cᵢ|^(2-d) ≥ L j > 0` on the balls of the cluster, then the harmonic measure at `0` of
all the balls is at most `∑_j (#cluster j) a_j^(2-d) / L_j`. -/
theorem harmonicMeasure_clusters_le (hd : 3 ≤ d) {κ : ℕ → Type*} [∀ j, Fintype (κ j)]
    {c : (Σ j, κ j) → Space d} {r : (Σ j, κ j) → ℝ} (hr : ∀ n, 0 < r n)
    (hcl : IsClosed (ballUnion c r)) (h0 : (0 : Space d) ∉ ballUnion c r) {a L : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (hac : ∀ j i, a j ≤ ‖c ⟨j, i⟩‖) (hL : ∀ j, 0 < L j)
    (hcL : ∀ j i, ∀ x ∈ closedBall (c ⟨j, i⟩) (r ⟨j, i⟩), (∀ i', x ≠ c ⟨j, i'⟩) →
      L j ≤ ∑ i', 1 / ‖x - c ⟨j, i'⟩‖ ^ (d - 2))
    (hs : Summable fun j ↦ Fintype.card (κ j) / (a j ^ (d - 2) * L j)) :
    harmonicMeasure univ (ballUnion c r) 0 ≤
      ∑' j, Fintype.card (κ j) / (a j ^ (d - 2) * L j) := by
  set b : (Σ j, κ j) → ℝ := fun n ↦ 1 / L n.1 with hbdef
  have hb : ∀ n, 0 ≤ b n := fun n ↦ one_div_nonneg.2 (hL n.1).le
  have hcA : ∀ n, c n ∈ ballUnion c r := fun n ↦
    mem_iUnion.2 ⟨n, mem_closedBall_self (hr n).le⟩
  have hp : ∀ n, (0 : Space d) ≠ c n := fun n h ↦ h0 (h ▸ hcA n)
  have hU : IsOpen (ballUnion c r)ᶜ := hcl.isOpen_compl
  have hc : ∀ n, c n ∉ (ballUnion c r)ᶜ := fun n h ↦ h (hcA n)
  set g : (Σ j, κ j) → ℝ := fun n ↦ b n / ‖0 - c n‖ ^ (d - 2) with hgdef
  have hg : ∀ n, 0 ≤ g n := fun n ↦ div_nonneg (hb n) (by positivity)
  have hfib : ∀ j, ∑ i, g ⟨j, i⟩ ≤ Fintype.card (κ j) / (a j ^ (d - 2) * L j) := by
    intro j
    have hle : ∀ i, g ⟨j, i⟩ ≤ 1 / (a j ^ (d - 2) * L j) := by
      intro i
      have haj := ha j
      have hLj := hL j
      simp only [hgdef, hbdef, zero_sub, norm_neg]
      rw [div_div, mul_comm]
      gcongr
      exact hac j i
    refine (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  have houter : Summable fun j ↦ ∑' i, g ⟨j, i⟩ := by
    refine hs.of_nonneg_of_le (fun j ↦ tsum_nonneg fun i ↦ hg _) fun j ↦ ?_
    rw [tsum_fintype]
    exact hfib j
  have hgs : Summable g :=
    (summable_sigma_of_nonneg hg).2 ⟨fun _ ↦ Summable.of_finite, houter⟩
  set v : Space d → ℝ := fun x ↦ ∑' n, b n / ‖x - c n‖ ^ (d - 2)
  have hv : IsSupersolution univ (ballUnion c r) v := by
    refine ⟨?_, fun x _ ↦ tsum_nonneg fun n ↦ div_nonneg (hb n) (by positivity),
      fun ξ hξ δ hδ ↦ ?_⟩
    · rw [← compl_eq_univ_sdiff]
      exact (harmonicOnNhd_tsum_div_norm_sub_pow (by omega) hU hc hb hp hgs).superharmonicOn
    rw [← compl_eq_univ_sdiff]
    obtain ⟨⟨j, i⟩, hξi⟩ := mem_iUnion.1 hξ
    by_cases hcen : ∃ i', ξ = c ⟨j, i'⟩
    · obtain ⟨i', rfl⟩ := hcen
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (hr ⟨j, i'⟩)),
        self_mem_nhdsWithin] with x hx hxA
      have h' : x ∈ ballUnion c r := by
        rw [ballUnion, mem_iUnion]
        exact ⟨Sigma.mk j i', ball_subset_closedBall hx⟩
      exact (hxA h').elim
    rw [not_exists] at hcen
    set w : Space d → ℝ := fun x ↦ ∑ i', b ⟨j, i'⟩ / ‖x - c ⟨j, i'⟩‖ ^ (d - 2)
    have hw : ContinuousAt w ξ := by
      refine tendsto_finsetSum _ fun i' _ ↦ ?_
      refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hcen i')))
    have hw1 : 1 ≤ w ξ := by
      have h := hcL j i ξ hξi hcen
      have heq : w ξ = (∑ i', 1 / ‖ξ - c ⟨j, i'⟩‖ ^ (d - 2)) / L j := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i' _ ↦ by
          simp only [hbdef, div_right_comm]
      rw [heq, one_le_div (hL j)]
      exact h
    have hev : ∀ᶠ x in 𝓝 ξ, 1 - δ < w x :=
      hw.eventually (lt_mem_nhds (by linarith))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with x hx hxA
    have hsx := summable_div_norm_sub_pow hU hc hb hp hgs hxA
    have hwv : w x ≤ v x := by
      have h := hsx.sum_le_tsum (Finset.univ.map ⟨Sigma.mk j, sigma_mk_injective⟩)
        fun n _ ↦ div_nonneg (hb n) (by positivity)
      rwa [Finset.sum_map] at h
    exact hx.le.trans hwv
  refine (harmonicMeasure_le hv ⟨mem_univ _, h0⟩).trans ?_
  change ∑' n, g n ≤ _
  rw [hgs.tsum_sigma]
  refine houter.tsum_le_tsum (fun j ↦ ?_) hs
  rw [tsum_fintype]
  exact hfib j


/-- **Proposition 2.** There is an avoidable, separated configuration of balls in `ℝ³`, all of
radius `1/4` and with centres on a line through the origin, for which `∑ rₙ / |cₙ| = ∞`. -/
theorem proposition2 :
    ∃ (c : ℕ → Space 3) (r : ℕ → ℝ), IsBallConfiguration c r ∧ IsSeparated c ∧
      (∀ n, r n = 1 / 4) ∧ (∀ n, ∃ t : ℝ, c n = EuclideanSpace.single 0 t) ∧
      AvoidableFrom (ballUnion c r) 0 ∧ ¬ Summable fun n ↦ r n / ‖c n‖ := by
  have hd : (3 : ℕ) ≤ 3 := le_rfl
  set k : ℕ → ℕ := fun j ↦ 2 ^ (j + 5) ^ 2 with hk
  set m : ℕ → ℕ := fun j ↦ (j + 5) * k j
  have hk0 : ∀ j, 0 < k j := fun j ↦ pow_pos two_pos _
  have hmstep : ∀ j j', j < j' → m j + 2 * k j ≤ m j' := by
    have hmono : Monotone m := fun a b h ↦ Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (by omega) 2))
    intro j j' h
    refine le_trans ?_ (hmono (Nat.succ_le_of_lt h))
    have h2 : 2 * k j ≤ k (j + 1) := by
      simp only [hk, ← pow_succ']
      refine Nat.pow_le_pow_right two_pos ?_
      nlinarith
    calc m j + 2 * k j = (j + 7) * k j := by simp only [m]; ring
      _ ≤ (j + 6) * (2 * k j) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ m (j + 1) := Nat.mul_le_mul_left _ h2
  set t : (Σ j, Fin (2 * k j)) → ℕ := fun n ↦ m n.1 + n.2 + 1
  have htinj : Function.Injective t := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    simp only [t] at h
    have hjj : j = j' := by
      rcases lt_trichotomy j j' with hlt | heq | hlt
      · have := hmstep j j' hlt
        have := i.isLt
        omega
      · exact heq
      · have := hmstep j' j hlt
        have := i'.isLt
        omega
    subst hjj
    have : i = i' := Fin.ext (by omega)
    rw [this]
  set z : (Σ j, Fin (2 * k j)) → Fin 3 → ℤ := fun n ↦ Pi.single 0 (t n : ℤ)
  have hzinj : Function.Injective z := fun a b h ↦
    htinj (by exact_mod_cast Pi.single_injective (M := fun _ : Fin 3 ↦ ℤ) 0 h)
  set c : (Σ j, Fin (2 * k j)) → Space 3 := fun n ↦ lat (z n) with hc
  set r : (Σ j, Fin (2 * k j)) → ℝ := fun _ ↦ 1 / 4 with hr
  have hcsingle : ∀ n, c n = EuclideanSpace.single 0 (t n : ℝ) := by
    intro n
    ext i
    simp only [hc, lat_apply, z, PiLp.single_apply, Pi.single_apply]
    split <;> simp
  have hnorm : ∀ n, ‖c n‖ = t n := fun n ↦ by
    rw [hcsingle, PiLp.norm_single, Real.norm_natCast]
  have h1 : ∀ n, 1 ≤ ‖lat (z n)‖ := fun n ↦ by
    change 1 ≤ ‖c n‖
    rw [hnorm]
    exact Nat.one_le_cast.2 (Nat.succ_pos _)
  obtain ⟨hconf, hsep⟩ : IsBallConfiguration c r ∧ IsSeparated c :=
    lattice_config hzinj (r := r) (fun _ ↦ by norm_num [hr]) (fun _ ↦ le_rfl) h1
  have hcl : IsClosed (ballUnion c r) := isClosed_ballUnion (hconf.locallyFinite hsep)
  -- avoidability
  have hlog : 0.69 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  set L : ℕ → ℝ := fun j ↦ ((j : ℝ) + 5) ^ 2 * Real.log 2 / 2 with hLdef
  have hL : ∀ j, 0 < L j := fun j ↦ by
    have : 0 < Real.log 2 := by linarith
    positivity
  have hcL : ∀ j i, ∀ x ∈ closedBall (c ⟨j, i⟩) (r ⟨j, i⟩), (∀ i', x ≠ c ⟨j, i'⟩) →
      L j ≤ ∑ i', 1 / ‖x - c ⟨j, i'⟩‖ ^ (3 - 2) := by
    intro j i x hx hne
    have hdist : ∀ i' : Fin (2 * k j), ∀ l : ℕ, 1 ≤ l →
        ((i' : ℕ) = i + l ∨ (i : ℕ) = i' + l) → 1 / 2 * (l : ℝ)⁻¹ ≤ 1 / ‖x - c ⟨j, i'⟩‖ := by
      intro i' l hl hil
      have h2 : dist (c ⟨j, i⟩) (c ⟨j, i'⟩) = l := by
        rw [hcsingle, hcsingle, PiLp.dist_single_same, Real.dist_eq]
        rcases hil with h | h
        · rw [abs_sub_comm, show t ⟨j, i'⟩ = t ⟨j, i⟩ + l by simp only [t]; omega]
          simp
        · rw [show t ⟨j, i⟩ = t ⟨j, i'⟩ + l by simp only [t]; omega]
          simp
      have h3 : dist x (c ⟨j, i⟩) ≤ 1 / 4 := mem_closedBall.1 hx
      have h4 : ‖x - c ⟨j, i'⟩‖ ≤ 2 * l := by
        have : (1 : ℝ) ≤ l := Nat.one_le_cast.2 hl
        rw [← dist_eq_norm]
        linarith [dist_triangle x (c ⟨j, i⟩) (c ⟨j, i'⟩)]
      rw [← one_div, div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le (norm_pos_iff.2 (sub_ne_zero.2 (hne i'))) h4
    -- the `k j` balls on one side of the ball `i`
    obtain ⟨φ, hφinj, hφ⟩ : ∃ φ : Fin (k j) → Fin (2 * k j), Function.Injective φ ∧
        ∀ l, (φ l : ℕ) = i + (l + 1) ∨ (i : ℕ) = φ l + (l + 1) := by
      have hi := i.isLt
      by_cases h : (i : ℕ) < k j
      · refine ⟨fun l ↦ ⟨i + (l + 1), by omega⟩, fun a b hab ↦ ?_, fun l ↦ Or.inl rfl⟩
        have := congrArg Fin.val hab
        exact Fin.ext (by simpa using this)
      · refine ⟨fun l ↦ ⟨i - (l + 1), by omega⟩, fun a b hab ↦ ?_,
          fun l ↦ Or.inr (by dsimp only; omega)⟩
        have := congrArg Fin.val hab
        dsimp only at this
        exact Fin.ext (by omega)
    have hharm : ((j : ℝ) + 5) ^ 2 * Real.log 2 ≤ ∑ l : Fin (k j), (((l : ℕ) + 1 : ℕ) : ℝ)⁻¹ := by
      have h2 : Real.log (k j) ≤ Real.log ((k j + 1 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.2 (hk0 j)) (Nat.cast_le.2 (Nat.le_succ _))
      have h3 : Real.log (k j) = ((j : ℝ) + 5) ^ 2 * Real.log 2 := by
        simp only [hk, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add]
      rw [← h3, Fin.sum_univ_eq_sum_range fun l ↦ (((l + 1 : ℕ)) : ℝ)⁻¹]
      refine h2.trans ((log_add_one_le_harmonic (k j)).trans_eq ?_)
      simp [harmonic]
    have h5 : ∑ l : Fin (k j), 1 / 2 * (((l : ℕ) + 1 : ℕ) : ℝ)⁻¹ ≤
        ∑ i', 1 / ‖x - c ⟨j, i'⟩‖ := by
      refine (Finset.sum_le_sum fun l _ ↦ hdist (φ l) (l + 1) (Nat.succ_pos _) (hφ l)).trans ?_
      have h6 := Finset.sum_map Finset.univ ⟨φ, hφinj⟩ fun i' ↦ 1 / ‖x - c ⟨j, i'⟩‖
      exact h6.symm.le.trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
    rw [← Finset.mul_sum] at h5
    simp only [show 3 - 2 = 1 from rfl, pow_one, hLdef]
    linarith
  set g : ℕ → ℝ := fun j ↦ (Fintype.card (Fin (2 * k j)) : ℝ) / ((m j : ℝ) ^ (3 - 2) * L j)
    with hgdef
  set C : ℝ := 4 / (5 * Real.log 2) with hC
  have hC0 : 0 ≤ C := by
    have : 0 < Real.log 2 := by linarith
    positivity
  have hg0 : ∀ j, 0 ≤ g j := fun j ↦ by
    have := hL j
    positivity
  have hgle : ∀ j : ℕ, g j ≤ C * (1 / ((j : ℝ) + 4) - 1 / (((j + 1 : ℕ) : ℝ) + 4)) := by
    intro j
    have : 0 < Real.log 2 := by linarith
    have hkj : (k j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hk0 j).ne'
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h2 : g j = 4 / Real.log 2 * (1 / ((j : ℝ) + 5) ^ 3) := by
      simp only [hgdef, m, hLdef, Fintype.card_fin, show 3 - 2 = 1 from rfl, pow_one,
        Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      field_simp
      ring
    have h3 : C * (1 / ((j : ℝ) + 4) - 1 / (((j + 1 : ℕ) : ℝ) + 4)) =
        4 / Real.log 2 * (1 / (5 * ((j : ℝ) + 4) * ((j : ℝ) + 5))) := by
      have : (j : ℝ) + 1 + 4 = j + 5 := by ring
      rw [Nat.cast_add, Nat.cast_one, this, hC]
      field_simp
      ring
    rw [h2, h3]
    refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) (by positivity)
    have : 5 * ((j : ℝ) + 4) ≤ ((j : ℝ) + 5) ^ 2 := by nlinarith
    calc 5 * ((j : ℝ) + 4) * ((j : ℝ) + 5) ≤ ((j : ℝ) + 5) ^ 2 * ((j : ℝ) + 5) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = ((j : ℝ) + 5) ^ 3 := by ring
  have hpartial : ∀ n, ∑ j ∈ Finset.range n, g j ≤ C / 4 := by
    intro n
    refine (Finset.sum_le_sum fun j _ ↦ hgle j).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub' fun j : ℕ ↦ 1 / ((j : ℝ) + 4), div_eq_mul_one_div C]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [Nat.cast_zero, zero_add]
    exact sub_le_self _ (by positivity)
  have hgs : Summable g := summable_of_sum_range_le hg0 hpartial
  have hav : AvoidableFrom (ballUnion c r) 0 := by
    have h := harmonicMeasure_clusters_le hd (c := c) (r := r) (a := fun j ↦ (m j : ℝ)) (L := L)
      (fun _ ↦ by norm_num [hr]) hcl hconf.zero_notMem_ballUnion
      (fun j ↦ Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos _) (hk0 j)))
      (fun j i ↦ by
        rw [hnorm]
        exact Nat.cast_le.2 (by simp only [t]; omega)) hL hcL hgs
    refine h.trans_lt ((Real.tsum_le_of_sum_range_le hg0 hpartial).trans_lt ?_)
    rw [hC, div_div, div_lt_one (by positivity)]
    linarith
  -- divergence
  have hdiv : ¬ Summable fun n ↦ r n / ‖c n‖ := by
    refine not_summable_sigma (fun n ↦ div_nonneg (by norm_num [hr]) (norm_nonneg _))
      (u := fun j ↦ 1 / 2 * (((j + 7 : ℕ) : ℝ))⁻¹) (fun _ ↦ by positivity) (fun h ↦ ?_)
      fun j ↦ ?_
    · rw [summable_mul_left_iff (by norm_num : (1 / 2 : ℝ) ≠ 0),
        summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹)] at h
      exact Real.not_summable_natCast_inv h
    have hkj : (0 : ℝ) < k j := Nat.cast_pos.2 (hk0 j)
    have hterm : ∀ i : Fin (2 * k j),
        1 / 4 / (((j : ℝ) + 7) * k j) ≤ r ⟨j, i⟩ / ‖c ⟨j, i⟩‖ := by
      intro i
      rw [hnorm]
      refine div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.2 (Nat.succ_pos _)) ?_
      have h2 : t ⟨j, i⟩ ≤ (j + 7) * k j := by
        have := i.isLt
        have : (j + 7) * k j = m j + 2 * k j := by simp only [m]; ring
        simp only [t]
        omega
      exact_mod_cast h2
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ ↦ hterm i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  -- reindexing
  obtain ⟨e⟩ := nonempty_nat_equiv_sigma (κ := fun j ↦ Fin (2 * k j))
    fun j ↦ ⟨⟨0, Nat.mul_pos two_pos (hk0 j)⟩⟩
  refine ⟨c ∘ e, r ∘ e, hconf.comp_equiv e, hsep.comp_equiv e, fun _ ↦ rfl,
    fun n ↦ ⟨t (e n), hcsingle (e n)⟩, ?_, fun h ↦ hdiv (e.summable_iff.1 h)⟩
  rwa [ballUnion_comp_equiv]


/-- **Theorem 3.** Let `d ≥ 3` and let `f` be an increasing unbounded function on `[0, ∞)`. There is
a separated and avoidable collection of balls for which `rₙ^(d-2) |cₙ|² ≤ f(|cₙ|)` and
`∑ (rₙ / |cₙ|)^(d-2) = ∞`. -/
theorem theorem3 (hd : 3 ≤ d) {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0))
    (hunb : ¬ BddAbove (f '' Ici 0)) :
    ∃ (c : ℕ → Space d) (r : ℕ → ℝ), IsBallConfiguration c r ∧ IsSeparated c ∧
      AvoidableFrom (ballUnion c r) 0 ∧ (∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ f ‖c n‖) ∧
      ¬ Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2) := by
  have hκ : d - 2 ≠ 0 := by omega
  set i0 : Fin d := ⟨0, by omega⟩
  set q : ℕ := 2 * (2 * d) ^ (d - 2) + d + 1
  set Q : ℕ → ℕ := fun j ↦ q * 2 ^ j with hQdef
  have hQ : ∀ j, q ≤ Q j := fun j ↦ Nat.le_mul_of_pos_right _ (by positivity)
  have hQ0 : ∀ j, 0 < Q j := fun j ↦ (show 0 < q by omega).trans_le (hQ j)
  obtain ⟨N, hN0, hNmono, hN1, hN2⟩ := exists_cluster_sizes (d := d) hf hunb hQ0
  set m : ℕ → ℕ := fun j ↦ Q j * N j with hmdef
  have hm0 : ∀ j, 0 < m j := fun j ↦ Nat.mul_pos (hQ0 j) (hN0 j)
  have hmstep : ∀ j j', j < j' → m j + N j ≤ m j' := by
    intro j j' h
    have h1 : Q j + 1 ≤ Q j' := by
      have h2 : Q j * 2 ≤ Q j' := by
        simp only [hQdef, mul_assoc, ← pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h)
      have := hQ0 j
      omega
    calc m j + N j = (Q j + 1) * N j := by simp only [hmdef]; ring
      _ ≤ m j' := Nat.mul_le_mul h1 (hNmono h.le)
  -- the centres and the radii
  set z : (Σ j, Fin d → Fin (N j)) → Fin d → ℤ :=
    fun n i ↦ (n.2 i : ℕ) + if i = i0 then (m n.1 : ℤ) else 0 with hzdef
  have hz0 : ∀ n, z n i0 = (m n.1 + (n.2 i0 : ℕ) : ℕ) := fun n ↦ by
    simp only [hzdef, ite_true]
    push_cast
    ring
  have hzinj : Function.Injective z := by
    rintro ⟨j, w⟩ ⟨j', w'⟩ h
    have h0 : m j + (w i0 : ℕ) = m j' + (w' i0 : ℕ) := by
      have := congrFun h i0
      rw [hz0, hz0] at this
      exact_mod_cast this
    have hjj : j = j' := by
      rcases lt_trichotomy j j' with hlt | heq | hlt
      · have := hmstep j j' hlt
        have := (w i0).isLt
        omega
      · exact heq
      · have := hmstep j' j hlt
        have := (w' i0).isLt
        omega
    subst hjj
    have : w = w' := funext fun i ↦ by
      have := congrFun h i
      simp only [hzdef, add_left_inj] at this
      exact Fin.val_injective (by exact_mod_cast this)
    rw [this]
  set ρ : ℕ → ℝ :=
    fun j ↦ min (1 / 4) ((f (m j) / (4 * (m j : ℝ) ^ 2)) ^ (((d - 2 : ℕ) : ℝ)⁻¹))
  have hfm : ∀ j, 0 < f (m j) := fun j ↦ by
    refine lt_of_lt_of_le ?_ (hN2 j)
    have : (0 : ℝ) < Q j := Nat.cast_pos.2 (hQ0 j)
    positivity
  have hbase : ∀ j, 0 < f (m j) / (4 * (m j : ℝ) ^ 2) := fun j ↦ by
    have : (0 : ℝ) < m j := Nat.cast_pos.2 (hm0 j)
    exact div_pos (hfm j) (by positivity)
  have hρ0 : ∀ j, 0 < ρ j := fun j ↦
    lt_min (by norm_num) (Real.rpow_pos_of_pos (hbase j) _)
  have hρ4 : ∀ j, ρ j ≤ 1 / 4 := fun j ↦ min_le_left _ _
  have hρpow : ∀ j, ((f (m j) / (4 * (m j : ℝ) ^ 2)) ^ (((d - 2 : ℕ) : ℝ)⁻¹)) ^ (d - 2) =
      f (m j) / (4 * (m j : ℝ) ^ 2) := fun j ↦ Real.rpow_inv_natCast_pow (hbase j).le hκ
  have hlow : ∀ n, (m n.1 : ℝ) ≤ ‖lat (z n)‖ := fun n ↦ by
    refine le_trans ?_ (abs_le_norm_lat (z n) i0)
    rw [hz0, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast Nat.le_add_right _ _
  have hupp : ∀ n, ‖lat (z n)‖ ≤ 2 * m n.1 := by
    intro n
    have hdN : d * N n.1 ≤ m n.1 := Nat.mul_le_mul_right _ (le_trans (by omega) (hQ n.1))
    have hle : ∀ i, |lat (z n) i| ≤ N n.1 + if i = i0 then (m n.1 : ℝ) else 0 := by
      intro i
      have h1 : ((n.2 i : ℕ) : ℝ) ≤ N n.1 := Nat.cast_le.2 (n.2 i).isLt.le
      rw [lat_apply]
      simp only [hzdef]
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact add_le_add h1 le_rfl
    refine (norm_le_sum_abs _).trans ((Finset.sum_le_sum fun i _ ↦ hle i).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, two_mul]
    simp only [Finset.mem_univ, ite_true]
    exact add_le_add (by exact_mod_cast hdN) le_rfl
  have h1 : ∀ n, 1 ≤ ‖lat (z n)‖ := fun n ↦
    le_trans (by exact_mod_cast hm0 n.1) (hlow n)
  set c : (Σ j, Fin d → Fin (N j)) → Space d := fun n ↦ lat (z n)
  set r : (Σ j, Fin d → Fin (N j)) → ℝ := fun n ↦ ρ n.1
  obtain ⟨hconf, hsep⟩ : IsBallConfiguration c r ∧ IsSeparated c :=
    lattice_config hzinj (fun n ↦ hρ0 n.1) (fun n ↦ hρ4 n.1) h1
  have hcl : IsClosed (ballUnion c r) := isClosed_ballUnion (hconf.locallyFinite hsep)
  have hcard : ∀ j, (Fintype.card (Fin d → Fin (N j)) : ℝ) = (N j : ℝ) ^ (d - 2) * N j ^ 2 :=
    fun j ↦ card_cube (by omega) (N j)
  -- avoidability
  set L : ℕ → ℝ := fun j ↦ (N j : ℝ) ^ 2 / (2 * d) ^ (d - 2) with hLdef
  have : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hL : ∀ j, 0 < L j := fun j ↦ by
    have : (0 : ℝ) < N j := Nat.cast_pos.2 (hN0 j)
    positivity
  have hcL : ∀ j w, ∀ x ∈ closedBall (c ⟨j, w⟩) (r ⟨j, w⟩), (∀ w', x ≠ c ⟨j, w'⟩) →
      L j ≤ ∑ w', 1 / ‖x - c ⟨j, w'⟩‖ ^ (d - 2) := fun j w x hx hne ↦
    cube_lower_bound hd (hN0 j) (fun i ↦ if i = i0 then (m j : ℤ) else 0) w
      ((mem_closedBall.1 hx).trans (hρ4 j)) hne
  have hterm : ∀ j, (Fintype.card (Fin d → Fin (N j)) : ℝ) / ((m j : ℝ) ^ (d - 2) * L j) =
      (2 * d) ^ (d - 2) / (Q j : ℝ) ^ (d - 2) := by
    intro j
    have : (N j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hN0 j).ne'
    have : (Q j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hQ0 j).ne'
    rw [hcard]
    simp only [hLdef, hmdef, Nat.cast_mul, mul_pow (Q j : ℝ)]
    field_simp
  set C : ℝ := (2 * d) ^ (d - 2) with hCdef
  have hC : 0 < C := by positivity
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hle : ∀ j, C / (Q j : ℝ) ^ (d - 2) ≤ C / q * (1 / 2) ^ j := by
    intro j
    have h2 : (Q j : ℝ) ≤ (Q j : ℝ) ^ (d - 2) :=
      le_self_pow₀ (Nat.one_le_cast.2 (hQ0 j)) hκ
    refine (div_le_div_of_nonneg_left hC.le (Nat.cast_pos.2 (hQ0 j)) h2).trans_eq ?_
    simp only [hQdef, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
    rw [← div_eq_mul_inv, div_div]
  have hgeo : Summable fun j : ℕ ↦ C / q * (1 / 2) ^ j := summable_geometric_two.mul_left _
  have hsum : Summable fun j ↦ C / (Q j : ℝ) ^ (d - 2) :=
    hgeo.of_nonneg_of_le (fun j ↦ by positivity) hle
  have hsum1 : ∑' j, C / (Q j : ℝ) ^ (d - 2) < 1 := by
    refine (hsum.tsum_le_tsum hle hgeo).trans_lt ?_
    rw [tsum_mul_left, tsum_geometric_two, div_mul_eq_mul_div, div_lt_one hq0]
    have h2 : C * 2 = ((2 * (2 * d) ^ (d - 2) : ℕ) : ℝ) := by
      rw [hCdef]
      push_cast
      ring
    rw [h2, Nat.cast_lt]
    omega
  have hav : AvoidableFrom (ballUnion c r) 0 := by
    have h := harmonicMeasure_clusters_le hd (c := c) (r := r) (a := fun j ↦ (m j : ℝ)) (L := L)
      (fun n ↦ hρ0 n.1) hcl hconf.zero_notMem_ballUnion (fun j ↦ Nat.cast_pos.2 (hm0 j))
      (fun j w ↦ hlow ⟨j, w⟩) hL hcL (by simpa only [hterm] using hsum)
    simp only [hterm] at h
    exact h.trans_lt hsum1
  -- growth of the radii
  have hgrowth : ∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ f ‖c n‖ := by
    intro n
    have hmn : (0 : ℝ) < m n.1 := Nat.cast_pos.2 (hm0 n.1)
    have h2 : r n ^ (d - 2) ≤ f (m n.1) / (4 * (m n.1 : ℝ) ^ 2) :=
      (pow_le_pow_left₀ (hρ0 _).le (min_le_right _ _) _).trans_eq (hρpow _)
    have h3 : ‖c n‖ ^ 2 ≤ (2 * (m n.1 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hupp n) _
    refine (mul_le_mul h2 h3 (by positivity) (hbase _).le).trans
      (le_trans (le_of_eq ?_) (hf hmn.le (norm_nonneg _) (hlow n)))
    field_simp
    ring
  -- divergence
  have hdiv : ¬ Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2) := by
    refine not_summable_sigma (fun n ↦ pow_nonneg (div_nonneg (hρ0 _).le (norm_nonneg _)) _)
      (u := fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (by simp [summable_const_iff]) fun j ↦ ?_
    have : (0 : ℝ) < m j := Nat.cast_pos.2 (hm0 j)
    have : (0 : ℝ) < N j := Nat.cast_pos.2 (hN0 j)
    have : (0 : ℝ) < Q j := Nat.cast_pos.2 (hQ0 j)
    have hmQ : (m j : ℝ) = Q j * N j := by simp only [hmdef, Nat.cast_mul]
    have hterm : ∀ w : Fin d → Fin (N j),
        (ρ j / (2 * m j)) ^ (d - 2) ≤ (r ⟨j, w⟩ / ‖c ⟨j, w⟩‖) ^ (d - 2) := by
      intro w
      refine pow_le_pow_left₀ (div_nonneg (hρ0 _).le (by positivity)) ?_ _
      exact div_le_div_of_nonneg_left (hρ0 _).le (zero_lt_one.trans_le (h1 ⟨j, w⟩))
        (hupp ⟨j, w⟩)
    refine le_trans ?_ (Finset.sum_le_sum fun w _ ↦ hterm w)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, div_pow, ← mul_div_assoc,
      one_le_div (by positivity)]
    rcases min_choice (1 / 4 : ℝ) ((f (m j) / (4 * (m j : ℝ) ^ 2)) ^ (((d - 2 : ℕ) : ℝ)⁻¹))
      with h | h
    · have hρj : ρ j = 1 / 4 := h
      have h8 : ((8 : ℝ) * Q j) ^ (d - 2) ≤ N j := by exact_mod_cast hN1 j
      have h9 : (2 * (m j : ℝ)) ^ (d - 2) = (8 * Q j) ^ (d - 2) * N j ^ (d - 2) *
          (1 / 4) ^ (d - 2) := by
        rw [← mul_pow, ← mul_pow, hmQ]
        congr 1
        ring
      rw [hρj, h9]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [mul_comm ((N j : ℝ) ^ (d - 2))]
      refine mul_le_mul_of_nonneg_right (h8.trans ?_) (by positivity)
      exact le_self_pow₀ (Nat.one_le_cast.2 (hN0 j)) two_ne_zero
    · have hρj : ρ j ^ (d - 2) = f (m j) / (4 * (m j : ℝ) ^ 2) := by
        rw [← hρpow j]
        exact congrArg (· ^ (d - 2)) h
      have hmd : (m j : ℝ) ^ (d - 2) * m j ^ 2 = (Q j : ℝ) ^ d * (N j ^ (d - 2) * N j ^ 2) := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ d), hmQ, mul_pow]
      rw [hρj, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_pow (2 : ℝ)]
      calc 2 ^ (d - 2) * (m j : ℝ) ^ (d - 2) * (4 * m j ^ 2)
          = 4 * 2 ^ (d - 2) * ((m j : ℝ) ^ (d - 2) * m j ^ 2) := by ring
        _ = 4 * 2 ^ (d - 2) * (Q j : ℝ) ^ d * (N j ^ (d - 2) * N j ^ 2) := by
          rw [hmd]; ring
        _ ≤ f (m j) * (N j ^ (d - 2) * N j ^ 2) :=
          mul_le_mul_of_nonneg_right (hN2 j) (by positivity)
        _ = _ := by ring
  -- reindexing
  obtain ⟨e⟩ := nonempty_nat_equiv_sigma (κ := fun j ↦ Fin d → Fin (N j))
    fun j ↦ ⟨fun _ ↦ ⟨0, hN0 j⟩⟩
  refine ⟨c ∘ e, r ∘ e, hconf.comp_equiv e, hsep.comp_equiv e, ?_, fun n ↦ hgrowth (e n), ?_⟩
  · rwa [ballUnion_comp_equiv]
  · exact fun h ↦ hdiv (e.summable_iff.1 h)


end UB
