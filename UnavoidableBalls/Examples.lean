/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import UnavoidableBalls.ExamplesLattice
public import UnavoidableBalls.TheoremOne

/-!
# Examples: Akeroyd's question, Proposition 2 and Theorem 3

Clusters of small balls contribute less to the harmonic measure than the balls would one by one.

## Implementation notes

The balls are centred at lattice points (`UnavoidableBalls.ExamplesLattice`). Proposition 2 uses
segments of `2 kⱼ` consecutive integers, with `kⱼ = 2^((j+5)²)`, and Theorem 3 uses cubes with
`Nⱼᵈ` points. The estimates for one segment and for one cube are separate lemmas; the theorems
combine them with `UB.harmonicMeasure_clusters_le`.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace UB

variable {d : ℕ}

/-! ### Akeroyd's question -/

/-- **Akeroyd's question in space** (p. 224): there are unavoidable, separated balls that satisfy
(1.2) and for which the sum of `(rₙ / |cₙ|)^(d-1)` is arbitrarily small. The paper speaks of the sum
of the solid angles; that they are comparable to these quantities is not formalized. -/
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
  have hf := summable_norm_latticePoint_rpow (d := d) hs
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin d → ℤ),
      ∑' z : {z // z ∉ S}, ‖latticePoint z.val‖ ^ (-s) < η :=
    ((tendsto_tsum_compl_atTop_zero fun z : Fin d → ℤ ↦ ‖latticePoint z‖ ^ (-s)).eventually
      (gt_mem_nhds hη)).exists
  set m₀ : ℝ := 1 + ∑ z ∈ S, ‖latticePoint z‖
  have hm₀ : 1 ≤ m₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hnotS : ∀ z : FarLattice d m₀, z.val ∉ S := by
    intro z hz
    have h1 : ‖latticePoint z.val‖ ≤ ∑ z ∈ S, ‖latticePoint z‖ :=
      Finset.single_le_sum (f := fun z ↦ ‖latticePoint z‖) (fun _ _ ↦ norm_nonneg _) hz
    have h2 : 1 + ∑ z ∈ S, ‖latticePoint z‖ ≤ ‖latticePoint z.val‖ := z.property
    linarith
  set c : FarLattice d m₀ → Space d := fun z ↦ latticePoint z.val
  set r : FarLattice d m₀ → ℝ := fun z ↦ 1 / 4 * ‖c z‖ ^ (-α) with hr
  have h1 : ∀ z : FarLattice d m₀, 1 ≤ ‖c z‖ := fun z ↦ hm₀.trans z.property
  have h0 : ∀ z : FarLattice d m₀, 0 < ‖c z‖ := fun z ↦ zero_lt_one.trans_le (h1 z)
  have hr0 : ∀ z, 0 < r z := fun z ↦
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (h0 z) _)
  have hr4 : ∀ z, r z ≤ 1 / 4 := fun z ↦
    mul_le_of_le_one_right (by norm_num)
      (Real.rpow_le_one_of_one_le_of_nonpos (h1 z) (neg_nonpos.2 hα0.le))
  have hconf : IsBallConfiguration c r :=
    isBallConfiguration_latticePoint Subtype.val_injective hr0 hr4 h1
  have hsep : IsSeparated c := isSeparated_latticePoint Subtype.val_injective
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
  have hdiv : ¬ Summable fun z ↦ (r z / ‖c z‖) ^ (d - 2) := by
    have hterm : ∀ z, (r z / ‖c z‖) ^ (d - 2) = (1 / 4) ^ (d - 2) * (1 / ‖c z‖ ^ d) := by
      intro z
      have := (h0 z).ne'
      have h2 : ‖c z‖ ^ d = ‖c z‖ ^ (d - 2) * ‖c z‖ ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ d)]
      rw [← hgrowth z, h2, div_pow]
      field_simp
    simp only [hterm]
    rw [summable_mul_left_iff (by positivity)]
    exact not_summable_one_div_norm_farLattice_pow (by omega) m₀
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
  have hfar : Summable fun z : FarLattice d m₀ ↦ ‖c z‖ ^ (-s) :=
    hf.comp_injective Subtype.val_injective
  have hsum : Summable fun z ↦ (r z / ‖c z‖) ^ (d - 1) := hfar.of_nonneg_of_le hpos hle
  have hlt : ∑' z, (r z / ‖c z‖) ^ (d - 1) < η := by
    refine (hsum.tsum_le_tsum hle hfar).trans_lt (lt_of_le_of_lt ?_ hS)
    exact Summable.tsum_le_tsum_of_inj
      (g := fun z : {z // z ∉ S} ↦ ‖latticePoint z.val‖ ^ (-s))
      (fun z : FarLattice d m₀ ↦ (⟨z.val, hnotS z⟩ : {z // z ∉ S}))
      (fun a b h ↦ Subtype.ext (congrArg (fun w : {z // z ∉ S} ↦ w.val) h))
      (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun _ ↦ le_rfl) hfar (hf.subtype _)
  -- reindexing
  have := infinite_farLattice (d := d) (by omega) m₀
  obtain ⟨e⟩ : Nonempty (ℕ ≃ FarLattice d m₀) := nonempty_equiv_of_countable
  refine ⟨c ∘ e, r ∘ e, hconf.comp_equiv e, hsep.comp_equiv e,
    ⟨_, fun n ↦ (hgrowth (e n)).le⟩, ?_, e.summable_iff.2 hsum, ?_⟩
  · rwa [ballUnion_comp_equiv]
  · exact (e.tsum_eq fun z ↦ (r z / ‖c z‖) ^ (d - 1)).trans_lt hlt

/-! ### Clusters -/

/-- A sequence of clusters: if the balls of the cluster `j` (a finite set of indices) have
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
  set g : (Σ j, κ j) → ℝ := fun n ↦ b n / ‖0 - c n‖ ^ (d - 2) with hgdef
  have hg : ∀ n, 0 ≤ g n := fun n ↦ div_nonneg (hb n) (by positivity)
  have hfib : ∀ j, ∑' i, g ⟨j, i⟩ ≤ Fintype.card (κ j) / (a j ^ (d - 2) * L j) := by
    intro j
    have hle : ∀ i, g ⟨j, i⟩ ≤ 1 / (a j ^ (d - 2) * L j) := by
      intro i
      have haj := ha j
      have hLj := hL j
      simp only [hgdef, hbdef, zero_sub, norm_neg]
      rw [div_div, mul_comm]
      gcongr
      exact hac j i
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  have houter : Summable fun j ↦ ∑' i, g ⟨j, i⟩ :=
    hs.of_nonneg_of_le (fun j ↦ tsum_nonneg fun i ↦ hg _) hfib
  have hgs : Summable g :=
    (summable_sigma_of_nonneg hg).2 ⟨fun _ ↦ Summable.of_finite, houter⟩
  have hv := isSupersolution_tsum_div_norm_sub_pow (b := b) (by omega) hcl
    (center_mem_interior_ballUnion hr) hb h0 hgs fun ξ hξ hne ↦ ?_
  · refine (harmonicMeasure_le hv ⟨mem_univ _, h0⟩).trans ?_
    change ∑' n, g n ≤ _
    rw [hgs.tsum_sigma]
    exact houter.tsum_le_tsum hfib hs
  · -- the partial sum over the cluster of the ball that contains `ξ`
    obtain ⟨⟨j, i⟩, hξi⟩ := mem_iUnion.1 hξ
    refine ⟨Finset.univ.map ⟨Sigma.mk j, sigma_mk_injective⟩, ?_⟩
    have h := hcL j i ξ hξi fun i' ↦ hne ⟨j, i'⟩
    rw [← one_le_div (hL j), Finset.sum_div] at h
    rw [Finset.sum_map]
    refine h.trans_eq (Finset.sum_congr rfl fun i' _ ↦ ?_)
    exact div_right_comm _ _ _

/-! ### Proposition 2: segments of a line -/

/-- The segments of Proposition 2, of `2 kⱼ` consecutive integers after `(j + 5) kⱼ` with
`kⱼ = 2^((j+5)²)`, are disjoint. -/
private lemma segment_add_le {j j' : ℕ} (h : j < j') :
    (j + 5) * 2 ^ (j + 5) ^ 2 + 2 * 2 ^ (j + 5) ^ 2 ≤ (j' + 5) * 2 ^ (j' + 5) ^ 2 := by
  have h2 : 2 * 2 ^ (j + 5) ^ 2 ≤ 2 ^ (j' + 5) ^ 2 := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  calc (j + 5) * 2 ^ (j + 5) ^ 2 + 2 * 2 ^ (j + 5) ^ 2
      ≤ (j + 6) * (2 * 2 ^ (j + 5) ^ 2) := by nlinarith [Nat.zero_le (2 ^ (j + 5) ^ 2)]
    _ ≤ (j' + 5) * 2 ^ (j' + 5) ^ 2 := Nat.mul_le_mul (by omega) h2

/-- The lower bound for the potential of `2k` consecutive integer points of a coordinate axis of
`ℝ³`, near one of them. -/
private lemma log_le_sum_one_div_norm_sub_segment {k : ℕ} (hk : 0 < k) (m : ℕ)
    {c : Fin (2 * k) → Space 3} (hc : ∀ i, c i = EuclideanSpace.single 0 ((m + i + 1 : ℕ) : ℝ))
    (i : Fin (2 * k)) {x : Space 3} (hx : dist x (c i) ≤ 1 / 4) (hne : ∀ i', x ≠ c i') :
    Real.log k / 2 ≤ ∑ i', 1 / ‖x - c i'‖ := by
  have hdist : ∀ i' : Fin (2 * k), ∀ l : ℕ, 1 ≤ l →
      ((i' : ℕ) = i + l ∨ (i : ℕ) = i' + l) → 1 / 2 * (l : ℝ)⁻¹ ≤ 1 / ‖x - c i'‖ := by
    intro i' l hl hil
    have h2 : dist (c i) (c i') = l := by
      rw [hc, hc, PiLp.dist_single_same, Real.dist_eq]
      rcases hil with h | h
      · rw [abs_sub_comm, h, show m + (i + l) + 1 = m + i + 1 + l by ring]
        simp
      · rw [h, show m + (i' + l) + 1 = m + i' + 1 + l by ring]
        simp
    have h4 : ‖x - c i'‖ ≤ 2 * l := by
      have : (1 : ℝ) ≤ l := Nat.one_le_cast.2 hl
      rw [← dist_eq_norm]
      linarith [dist_triangle x (c i) (c i')]
    rw [← one_div, div_mul_div_comm, one_mul]
    exact one_div_le_one_div_of_le (norm_pos_iff.2 (sub_ne_zero.2 (hne i'))) h4
  -- the `k` points on one side of the point `i`
  obtain ⟨φ, hφinj, hφ⟩ : ∃ φ : Fin k → Fin (2 * k), Function.Injective φ ∧
      ∀ l, (φ l : ℕ) = i + (l + 1) ∨ (i : ℕ) = φ l + (l + 1) := by
    have hi := i.isLt
    by_cases h : (i : ℕ) < k
    · refine ⟨fun l ↦ ⟨i + (l + 1), by omega⟩, fun a b hab ↦ ?_, fun l ↦ Or.inl rfl⟩
      have := congrArg Fin.val hab
      exact Fin.ext (by simpa using this)
    · refine ⟨fun l ↦ ⟨i - (l + 1), by omega⟩, fun a b hab ↦ ?_,
        fun l ↦ Or.inr (by dsimp only; omega)⟩
      have := congrArg Fin.val hab
      dsimp only at this
      exact Fin.ext (by omega)
  have hharm : Real.log k ≤ ∑ l : Fin k, (((l : ℕ) + 1 : ℕ) : ℝ)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range fun l ↦ (((l + 1 : ℕ)) : ℝ)⁻¹]
    refine (Real.log_le_log (Nat.cast_pos.2 hk) (Nat.cast_le.2 (Nat.le_succ _))).trans
      ((log_add_one_le_harmonic k).trans_eq ?_)
    simp [harmonic]
  have h5 : ∑ l : Fin k, 1 / 2 * (((l : ℕ) + 1 : ℕ) : ℝ)⁻¹ ≤ ∑ i', 1 / ‖x - c i'‖ := by
    refine (Finset.sum_le_sum fun l _ ↦ hdist (φ l) (l + 1) (Nat.succ_pos _) (hφ l)).trans ?_
    have h6 := Finset.sum_map Finset.univ ⟨φ, hφinj⟩ fun i' ↦ 1 / ‖x - c i'‖
    exact h6.symm.le.trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
  rw [← Finset.mul_sum] at h5
  linarith

/-- The series `∑ (j + 5)^(-3)` that bounds the harmonic measure in Proposition 2. -/
private lemma summable_and_tsum_one_div_pow_three_le :
    (Summable fun j : ℕ ↦ 1 / ((j : ℝ) + 5) ^ 3) ∧ ∑' j : ℕ, 1 / ((j : ℝ) + 5) ^ 3 ≤ 1 / 20 := by
  have hle : ∀ j : ℕ, 1 / ((j : ℝ) + 5) ^ 3 ≤
      1 / 5 * (1 / ((j : ℝ) + 4) - 1 / (((j + 1 : ℕ) : ℝ) + 4)) := by
    intro j
    have h3 : 1 / 5 * (1 / ((j : ℝ) + 4) - 1 / (((j + 1 : ℕ) : ℝ) + 4)) =
        1 / (5 * ((j : ℝ) + 4) * ((j : ℝ) + 5)) := by
      have : (j : ℝ) + 1 + 4 = j + 5 := by ring
      rw [Nat.cast_add, Nat.cast_one, this]
      field_simp
      ring
    rw [h3]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [pow_succ ((j : ℝ) + 5) 2]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (j : ℝ)]) (by positivity)
  have hpartial : ∀ n, ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 5) ^ 3 ≤ 1 / 20 := by
    intro n
    refine (Finset.sum_le_sum fun j _ ↦ hle j).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub' fun j : ℕ ↦ 1 / ((j : ℝ) + 4), Nat.cast_zero]
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 4) := by positivity
    linarith
  exact ⟨summable_of_sum_range_le (fun _ ↦ by positivity) hpartial,
    Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) hpartial⟩

/-- **Proposition 2.** There is an avoidable, separated configuration of balls in `ℝ³`, all of
radius `1/4` and with centres on a line through the origin, for which `∑ rₙ / |cₙ| = ∞`. -/
theorem proposition2 :
    ∃ (c : ℕ → Space 3) (r : ℕ → ℝ), IsBallConfiguration c r ∧ IsSeparated c ∧
      (∀ n, r n = 1 / 4) ∧ (∀ n, ∃ t : ℝ, c n = EuclideanSpace.single 0 t) ∧
      AvoidableFrom (ballUnion c r) 0 ∧ ¬ Summable fun n ↦ r n / ‖c n‖ := by
  -- segments of `2 k j` consecutive integers after `m j`
  set k : ℕ → ℕ := fun j ↦ 2 ^ (j + 5) ^ 2 with hk
  set m : ℕ → ℕ := fun j ↦ (j + 5) * k j
  have hk0 : ∀ j, 0 < k j := fun j ↦ pow_pos two_pos _
  have hmk : ∀ j, m j + 2 * k j = (j + 7) * k j := fun j ↦ by simp only [m]; ring
  set t : (Σ j, Fin (2 * k j)) → ℕ := fun n ↦ m n.1 + n.2 + 1
  have htinj : Function.Injective t := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    have h' : m j + i = m j' + i' := Nat.succ_injective h
    obtain rfl := eq_of_add_eq_add_of_lt (fun _ _ ↦ segment_add_le) i.isLt i'.isLt h'
    rw [Fin.ext (Nat.add_left_cancel h')]
  set z : (Σ j, Fin (2 * k j)) → Fin 3 → ℤ := fun n ↦ Pi.single 0 (t n : ℤ)
  have hzinj : Function.Injective z := fun a b h ↦
    htinj (by exact_mod_cast Pi.single_injective (M := fun _ : Fin 3 ↦ ℤ) 0 h)
  set c : (Σ j, Fin (2 * k j)) → Space 3 := fun n ↦ latticePoint (z n) with hc
  set r : (Σ j, Fin (2 * k j)) → ℝ := fun _ ↦ 1 / 4 with hr
  have hcsingle : ∀ n, c n = EuclideanSpace.single 0 (t n : ℝ) := by
    intro n
    ext i
    simp only [hc, latticePoint_apply, z, PiLp.single_apply, Pi.single_apply]
    split <;> simp
  have hnorm : ∀ n, ‖c n‖ = t n := fun n ↦ by
    rw [hcsingle, PiLp.norm_single, Real.norm_natCast]
  have hconf : IsBallConfiguration c r :=
    isBallConfiguration_latticePoint hzinj (fun _ ↦ by norm_num [hr]) (fun _ ↦ le_rfl) fun n ↦ by
      change 1 ≤ ‖c n‖
      rw [hnorm]
      exact Nat.one_le_cast.2 (Nat.succ_pos _)
  have hsep : IsSeparated c := isSeparated_latticePoint hzinj
  -- avoidability
  have hlog : 0.69 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  set L : ℕ → ℝ := fun j ↦ ((j : ℝ) + 5) ^ 2 * Real.log 2 / 2 with hLdef
  have hlogk : ∀ j, Real.log (k j) / 2 = L j := fun j ↦ by
    simp only [hk, hLdef, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add]
  have hg : ∀ j, (Fintype.card (Fin (2 * k j)) : ℝ) / ((m j : ℝ) ^ (3 - 2) * L j) =
      4 / Real.log 2 * (1 / ((j : ℝ) + 5) ^ 3) := by
    intro j
    have hkj : (k j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hk0 j).ne'
    simp only [m, hLdef, Fintype.card_fin, show 3 - 2 = 1 from rfl, pow_one, Nat.cast_mul,
      Nat.cast_add, Nat.cast_ofNat]
    field_simp
    ring
  obtain ⟨hs3, hs3le⟩ := summable_and_tsum_one_div_pow_three_le
  have hav : AvoidableFrom (ballUnion c r) 0 := by
    have h := harmonicMeasure_clusters_le le_rfl (c := c) (r := r) (a := fun j ↦ (m j : ℝ))
      (L := L) (fun _ ↦ by norm_num [hr]) (isClosed_ballUnion (hconf.locallyFinite hsep))
      hconf.zero_notMem_ballUnion
      (fun j ↦ Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos _) (hk0 j)))
      (fun j i ↦ by
        rw [hnorm]
        exact Nat.cast_le.2 (by simp only [t]; omega))
      (fun j ↦ by positivity)
      (fun j i x hx hne ↦ by
        rw [← hlogk]
        simpa only [show 3 - 2 = 1 from rfl, pow_one] using
          log_le_sum_one_div_norm_sub_segment (hk0 j) (m j) (fun i ↦ hcsingle ⟨j, i⟩) i
            (mem_closedBall.1 hx) hne)
      (by simpa only [hg] using hs3.mul_left _)
    simp only [hg, tsum_mul_left] at h
    refine h.trans_lt ((mul_le_mul_of_nonneg_left hs3le (by positivity)).trans_lt ?_)
    rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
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
        rw [← hmk]
        exact Nat.add_le_add_left i.isLt _
      exact_mod_cast h2
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ ↦ hterm i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  -- reindexing
  have (j : ℕ) : Nonempty (Fin (2 * k j)) := ⟨⟨0, Nat.mul_pos two_pos (hk0 j)⟩⟩
  obtain ⟨e⟩ : Nonempty (ℕ ≃ Σ j, Fin (2 * k j)) := nonempty_equiv_of_countable
  refine ⟨c ∘ e, r ∘ e, hconf.comp_equiv e, hsep.comp_equiv e, fun _ ↦ rfl,
    fun n ↦ ⟨t (e n), hcsingle (e n)⟩, ?_, fun h ↦ hdiv (e.summable_iff.1 h)⟩
  rwa [ballUnion_comp_equiv]

/-! ### Theorem 3: cubes -/

/-- The radius of the balls of a cluster of Theorem 3: the largest one with `ρ ≤ 1/4` and
`ρᵏ ≤ F`. -/
private lemma exists_radius {k : ℕ} (hk : k ≠ 0) {F : ℝ} (hF : 0 < F) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ ρ ^ k ≤ F ∧ (ρ = 1 / 4 ∨ ρ ^ k = F) := by
  have hpow : (F ^ ((k : ℝ)⁻¹)) ^ k = F := Real.rpow_inv_natCast_pow hF.le hk
  have hpos : 0 < F ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hF _
  refine ⟨min (1 / 4) (F ^ ((k : ℝ)⁻¹)), lt_min (by norm_num) hpos, min_le_left _ _,
    (pow_le_pow_left₀ (le_min (by norm_num) hpos.le) (min_le_right _ _) _).trans_eq hpow, ?_⟩
  rcases min_choice (1 / 4 : ℝ) (F ^ ((k : ℝ)⁻¹)) with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [h, hpow])

/-- A cluster of Theorem 3 contributes at least `1` to the sum `∑ (rₙ / |cₙ|)^(d-2)`: it has
`Nᵈ` balls of radius `ρ` with centres at distance at most `2QN` from the origin. -/
private lemma one_le_card_mul_div_pow (hd : 3 ≤ d) {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N) {F ρ : ℝ}
    (hN1 : (8 * Q) ^ (d - 2) ≤ N) (hF : 4 * 2 ^ (d - 2) * (Q : ℝ) ^ d ≤ F)
    (hρ : ρ = 1 / 4 ∨ ρ ^ (d - 2) = F / (4 * (Q * N : ℝ) ^ 2)) :
    1 ≤ (N : ℝ) ^ (d - 2) * N ^ 2 * (ρ / (2 * (Q * N))) ^ (d - 2) := by
  rw [div_pow, ← mul_div_assoc, one_le_div (by positivity)]
  rcases hρ with rfl | hρ
  · have h8 : ((8 : ℝ) * Q) ^ (d - 2) ≤ N := by exact_mod_cast hN1
    have h9 : (2 * (Q * N) : ℝ) ^ (d - 2) = (8 * Q) ^ (d - 2) * N ^ (d - 2) *
        (1 / 4) ^ (d - 2) := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring
    rw [h9]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_comm ((N : ℝ) ^ (d - 2))]
    refine mul_le_mul_of_nonneg_right (h8.trans ?_) (by positivity)
    exact le_self_pow₀ (Nat.one_le_cast.2 hN) two_ne_zero
  · have hmd : (Q * N : ℝ) ^ (d - 2) * (Q * N) ^ 2 = (Q : ℝ) ^ d * (N ^ (d - 2) * N ^ 2) := by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ d), mul_pow]
    rw [hρ, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_pow (2 : ℝ)]
    calc 2 ^ (d - 2) * (Q * N : ℝ) ^ (d - 2) * (4 * (Q * N) ^ 2)
        = 4 * 2 ^ (d - 2) * ((Q * N : ℝ) ^ (d - 2) * (Q * N) ^ 2) := by ring
      _ = 4 * 2 ^ (d - 2) * (Q : ℝ) ^ d * (N ^ (d - 2) * N ^ 2) := by
        rw [hmd]
        ring
      _ ≤ F * (N ^ (d - 2) * N ^ 2) := mul_le_mul_of_nonneg_right hF (by positivity)
      _ = _ := by ring

/-- The series that bounds the harmonic measure in Theorem 3. -/
private lemma summable_and_tsum_div_pow_lt_one {k : ℕ} (hk : k ≠ 0) {C : ℝ} (hC : 0 < C) {q : ℕ}
    (hq : C * 2 < q) : (Summable fun j : ℕ ↦ C / ((q * 2 ^ j : ℕ) : ℝ) ^ k) ∧
      ∑' j : ℕ, C / ((q * 2 ^ j : ℕ) : ℝ) ^ k < 1 := by
  have hq0 : (0 : ℝ) < q := lt_trans (by positivity) hq
  have hq1 : 0 < q := Nat.cast_pos.1 hq0
  have hle : ∀ j : ℕ, C / ((q * 2 ^ j : ℕ) : ℝ) ^ k ≤ C / q * (1 / 2) ^ j := by
    intro j
    have hQ : 0 < q * 2 ^ j := by positivity
    refine (div_le_div_of_nonneg_left hC.le (Nat.cast_pos.2 hQ)
      (le_self_pow₀ (Nat.one_le_cast.2 hQ) hk)).trans_eq ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_div_pow, mul_one_div, div_div]
  have hgeo : Summable fun j : ℕ ↦ C / q * (1 / 2) ^ j := summable_geometric_two.mul_left _
  have hsum := hgeo.of_nonneg_of_le (fun j ↦ by positivity) hle
  refine ⟨hsum, (hsum.tsum_le_tsum hle hgeo).trans_lt ?_⟩
  rwa [tsum_mul_left, tsum_geometric_two, div_mul_eq_mul_div, div_lt_one hq0]

/-- **Theorem 3.** Let `d ≥ 3` and let `f` be an increasing unbounded function on `[0, ∞)`. There is
a separated and avoidable collection of balls for which `rₙ^(d-2) |cₙ|² ≤ f(|cₙ|)` and
`∑ (rₙ / |cₙ|)^(d-2) = ∞`. -/
theorem theorem3 (hd : 3 ≤ d) {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0))
    (hunb : ¬ BddAbove (f '' Ici 0)) :
    ∃ (c : ℕ → Space d) (r : ℕ → ℝ), IsBallConfiguration c r ∧ IsSeparated c ∧
      AvoidableFrom (ballUnion c r) 0 ∧ (∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ f ‖c n‖) ∧
      ¬ Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2) := by
  have hκ : d - 2 ≠ 0 := by omega
  set i₀ : Fin d := ⟨0, by omega⟩
  -- cubes with `(N j)ᵈ` points and corners at distances `m j = Q j N j`
  set q : ℕ := 2 * (2 * d) ^ (d - 2) + d + 1 with hq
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
  have hfm : ∀ j, 0 < f (m j) := fun j ↦ by
    refine lt_of_lt_of_le ?_ (hN2 j)
    positivity
  have hbase : ∀ j, 0 < f (m j) / (4 * (m j : ℝ) ^ 2) := fun j ↦ by
    have : (0 : ℝ) < m j := Nat.cast_pos.2 (hm0 j)
    exact div_pos (hfm j) (by positivity)
  choose ρ hρ0 hρ4 hρle hρ using fun j ↦ exists_radius hκ (hbase j)
  -- the centres and the radii
  set c : (Σ j, Fin d → Fin (N j)) → Space d := fun n ↦ latticePoint (cubePoint i₀ (m n.1) n.2)
  set r : (Σ j, Fin d → Fin (N j)) → ℝ := fun n ↦ ρ n.1
  have hlow : ∀ n, (m n.1 : ℝ) ≤ ‖c n‖ := fun n ↦ le_norm_cubePoint i₀ _ _
  have hupp : ∀ n, ‖c n‖ ≤ 2 * m n.1 := fun n ↦
    norm_cubePoint_le i₀ (Nat.mul_le_mul_right _ (le_trans (by omega) (hQ n.1))) _
  have h1 : ∀ n, 1 ≤ ‖c n‖ := fun n ↦ le_trans (by exact_mod_cast hm0 n.1) (hlow n)
  have hinj := cubePoint_injective i₀ hmstep
  have hconf : IsBallConfiguration c r :=
    isBallConfiguration_latticePoint hinj (fun n ↦ hρ0 n.1) (fun n ↦ hρ4 n.1) h1
  have hsep : IsSeparated c := isSeparated_latticePoint hinj
  have hcard : ∀ j, (Fintype.card (Fin d → Fin (N j)) : ℝ) = (N j : ℝ) ^ (d - 2) * N j ^ 2 :=
    fun j ↦ natCast_card_cube (by omega) (N j)
  -- avoidability
  have hterm : ∀ j, (Fintype.card (Fin d → Fin (N j)) : ℝ) /
      ((m j : ℝ) ^ (d - 2) * ((N j : ℝ) ^ 2 / (2 * d) ^ (d - 2))) =
        (2 * d) ^ (d - 2) / (Q j : ℝ) ^ (d - 2) := by
    intro j
    have : (N j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hN0 j).ne'
    rw [hcard]
    simp only [hmdef, Nat.cast_mul, mul_pow (Q j : ℝ)]
    field_simp
  obtain ⟨hsum, hsum1⟩ := summable_and_tsum_div_pow_lt_one (C := (2 * d : ℝ) ^ (d - 2)) (q := q) hκ
    (by positivity) (by rw [hq]; push_cast; linarith)
  have hav : AvoidableFrom (ballUnion c r) 0 := by
    have h := harmonicMeasure_clusters_le hd (c := c) (r := r) (a := fun j ↦ (m j : ℝ))
      (L := fun j ↦ (N j : ℝ) ^ 2 / (2 * d) ^ (d - 2)) (fun n ↦ hρ0 n.1)
      (isClosed_ballUnion (hconf.locallyFinite hsep)) hconf.zero_notMem_ballUnion
      (fun j ↦ Nat.cast_pos.2 (hm0 j)) (fun j w ↦ hlow ⟨j, w⟩)
      (fun j ↦ by
        have : (0 : ℝ) < N j := Nat.cast_pos.2 (hN0 j)
        positivity)
      (fun j w x hx hne ↦ le_sum_one_div_norm_sub_cubePoint hd i₀ (m j) (hN0 j) w
        ((mem_closedBall.1 hx).trans (hρ4 j)) hne)
      (by simpa only [hterm] using hsum)
    simp only [hterm] at h
    exact h.trans_lt hsum1
  -- growth of the radii
  have hgrowth : ∀ n, r n ^ (d - 2) * ‖c n‖ ^ 2 ≤ f ‖c n‖ := by
    intro n
    have hmn : (0 : ℝ) < m n.1 := Nat.cast_pos.2 (hm0 n.1)
    refine (mul_le_mul (hρle n.1) (pow_le_pow_left₀ (norm_nonneg _) (hupp n) 2) (by positivity)
      (hbase _).le).trans (le_trans (le_of_eq ?_) (hf hmn.le (norm_nonneg _) (hlow n)))
    field_simp
    ring
  -- divergence
  have hdiv : ¬ Summable fun n ↦ (r n / ‖c n‖) ^ (d - 2) := by
    refine not_summable_sigma (fun n ↦ pow_nonneg (div_nonneg (hρ0 _).le (norm_nonneg _)) _)
      (u := fun _ ↦ 1) (fun _ ↦ zero_le_one) (by simp [summable_const_iff]) fun j ↦ ?_
    have hle : ∀ w : Fin d → Fin (N j),
        (ρ j / (2 * m j)) ^ (d - 2) ≤ (r ⟨j, w⟩ / ‖c ⟨j, w⟩‖) ^ (d - 2) := fun w ↦
      pow_le_pow_left₀ (div_nonneg (hρ0 _).le (by positivity)) (div_le_div_of_nonneg_left
        (hρ0 _).le (zero_lt_one.trans_le (h1 ⟨j, w⟩)) (hupp ⟨j, w⟩)) _
    refine le_trans ?_ (Finset.sum_le_sum fun w _ ↦ hle w)
    have h := one_le_card_mul_div_pow hd (hQ0 j) (hN0 j) (hN1 j) (hN2 j)
      (by simpa only [hmdef, Nat.cast_mul] using hρ j)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    simpa only [hmdef, Nat.cast_mul] using h
  -- reindexing
  have (j : ℕ) : Nonempty (Fin d → Fin (N j)) := ⟨fun _ ↦ ⟨0, hN0 j⟩⟩
  obtain ⟨e⟩ : Nonempty (ℕ ≃ Σ j, Fin d → Fin (N j)) := nonempty_equiv_of_countable
  refine ⟨c ∘ e, r ∘ e, hconf.comp_equiv e, hsep.comp_equiv e, ?_, fun n ↦ hgrowth (e n), ?_⟩
  · rwa [ballUnion_comp_equiv]
  · exact fun h ↦ hdiv (e.summable_iff.1 h)

end UB
