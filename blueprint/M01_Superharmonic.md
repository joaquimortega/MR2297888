# M01 Superharmonic — superharmonic functions and the harmonic measure of a closed set

File `UnavoidableBalls/Superharmonic.lean`. Depends on: `Defs`; Tau Ceti `Harmonic.Subharmonic` (`SubharmonicOn`, comparison), `PoissonIntegral.Ball`
(Dirichlet problem on a ball), `Laplacian.StrongMaximumPrinciple`. Used by all modules. `μ` is Lebesgue measure; all averages are over open balls.

## 1. Calculus
```lean
theorem SuperharmonicOn.mono (hv : SuperharmonicOn v U) (h : V ⊆ U) : SuperharmonicOn v V

theorem SuperharmonicOn.congr (hv : SuperharmonicOn v U) (hU : IsOpen U) (h : EqOn w v U) :
    SuperharmonicOn w U

theorem SuperharmonicOn.union (hv : SuperharmonicOn v U) (hw : SuperharmonicOn v V)
    (hU : IsOpen U) (hV : IsOpen V) : SuperharmonicOn v (U ∪ V)

theorem SuperharmonicOn.add (hv : SuperharmonicOn v U) (hw : SuperharmonicOn w U)
    (hU : IsOpen U) : SuperharmonicOn (fun x ↦ v x + w x) U

theorem SuperharmonicOn.sum {ι : Type*} {f : ι → Space d → ℝ} (I : Finset ι)
    (hf : ∀ i ∈ I, SuperharmonicOn (f i) U) (hU : IsOpen U) :
    SuperharmonicOn (fun x ↦ ∑ i ∈ I, f i x) U

theorem SuperharmonicOn.const_mul (hv : SuperharmonicOn v U) {a : ℝ} (ha : 0 ≤ a) :
    SuperharmonicOn (fun x ↦ a * v x) U

theorem SuperharmonicOn.add_const (hv : SuperharmonicOn v U) (hU : IsOpen U) (a : ℝ) :
    SuperharmonicOn (fun x ↦ v x + a) U

theorem SuperharmonicOn.min (hv : SuperharmonicOn v U) (hw : SuperharmonicOn w U)
    (hU : IsOpen U) : SuperharmonicOn (fun x ↦ min (v x) (w x)) U
```

`mono`: trivial. `union`: both fields are local (`ContinuousOn.union_of_isOpen`, or `ContinuousAt` at each point). `sum`: `Finset.induction_on`, with `add` and `const_mul`/the constant `0`. For the others fix `x ∈ U`; `U` open gives `s₀` with `closedBall x s₀ ⊆ U`, and for `0 < s < s₀` the functions are continuous on the compact set
`closedBall x s`, hence integrable on `ball x s`. `congr`: the two averages over `ball x s ⊆ U` coincide (`setAverage_congr_fun` or `setIntegral_congr_fun`).
`add`, `const_mul`, `add_const`: linearity of the average (`setAverage_eq`, `integral_add`, average of a constant). `min`: `⨍ min v w ≤ min (⨍ v) (⨍ w) ≤ min (v x) (w x)`.

```lean
theorem _root_.InnerProductSpace.HarmonicOnNhd.superharmonicOn (hh : HarmonicOnNhd h U) :
    SuperharmonicOn h U

theorem SuperharmonicOn.subharmonicOn_neg (hv : SuperharmonicOn v U) :
    TauCeti.SubharmonicOn (-v) U
```

Harmonic: continuity from `ContDiffAt`; for `closedBall x s ⊆ U` the mean value property `InnerProductSpace.HarmonicOnNhd.setAverage_ball_eq` (in `Harmonic.MeanValue.Basic`). Second: `∀ᶠ` in `𝓝[>] 0` gives `∃ᶠ`
(the filter is `NeBot`), `⨍ (-v) = -⨍ v` (`integral_neg`).

## 2. Comparison
```lean
theorem SuperharmonicOn.le_of_frontier (hd : d ≠ 0) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hv : SuperharmonicOn v U) (hh : HarmonicOnNhd h U)
    (hle : ∀ z ∈ frontier U, ∀ δ > 0, ∀ᶠ x in 𝓝[U] z, h x ≤ v x + δ) : ∀ x ∈ U, h x ≤ v x
```

`TauCeti.SubharmonicOn.le_of_forall_frontier_eventually_le` with `u := h` (`HarmonicOnNhd.subharmonicOn`) and `w := v` (`subharmonicOn_neg`). It needs `Nontrivial (Space d)`, from `d ≠ 0`.

## 3. Poisson modification
```lean
theorem SuperharmonicOn.exists_lift (hd : d ≠ 0) (hU : IsOpen U) (hv : SuperharmonicOn v U)
    (hv1 : ∀ x ∈ U, v x ≤ 1) {s : ℝ} (hs : closedBall x s ⊆ U) (hp : p ∈ ball x s)
    (hvp : v p < 1) :
    ∃ w, SuperharmonicOn w U ∧ (∀ y ∈ U, w y ≤ v y) ∧ EqOn w v (ball x s)ᶜ ∧
      (∀ m : ℝ, (∀ y ∈ U, m ≤ v y) → ∀ y ∈ U, m ≤ w y) ∧ ∀ y ∈ ball x s, w y < 1
```

`v` is continuous on `sphere x s`; let `H` be harmonic on `ball x s`, continuous on `closedBall x s`, `H = v` on the sphere
(`TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere`). Put `w = H` on `ball x s` and `w = v` elsewhere (`Set.piecewise`).
1. *Continuity on `U`*: `ContinuousOn.piecewise`, as in the private lemma `continuousOn_ballLift` of `TauCeti/Analysis/PDE/Perron/Basic.lean` (copy it with attribution).
2. *`w ≤ v` on `U`*: in the ball, comparison of `H` (harmonic) with `v` (superharmonic) on `ball x s`: at `z` in the sphere, `H - v` is continuous on the closed ball and vanishes at `z`, so it is
   `≤ δ` near `z`. Apply `le_of_frontier`.
3. *Superharmonic*: for `y ∈ ball x s`, `w = H` near `y` and `⨍ H = H y` for small balls. For `y ∈ U`, `y ∉ ball x s`: for small `s'`, `⨍_{ball y s'} w ≤ ⨍_{ball y s'} v ≤ v y = w y`.
4. *Lower bounds*: if `m ≤ v` on `U`, then `m ≤ H` on the ball: comparison of the constant `m` (harmonic) with `H` (superharmonic on the open ball).
5. *`w < 1` on the ball*: `H ≤ 1` by 2. If `H y = 1` for some `y` in the ball, `H` has a maximum there, so `H ≡ 1` on the (preconnected) ball by the strong maximum principle
   (`TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen`, in `Laplacian.StrongMaximumPrinciple`). But `H p ≤ v p < 1`.

## 4. Upper functions
```lean
theorem isSupersolution_one (D A : Set (Space d)) :
    IsSupersolution D A (fun _ ↦ 1)

theorem IsSupersolution.min_one (hv : IsSupersolution D A v) (hU : IsOpen (D \ A)) :
    IsSupersolution D A (fun x ↦ min (v x) 1)

theorem IsSupersolution.add_union (hv : IsSupersolution D A v) (hw : IsSupersolution D B w)
    (hU : IsOpen (D \ (A ∪ B))) : IsSupersolution D (A ∪ B) (fun x ↦ v x + w x)
```

`min_one`: `SuperharmonicOn.min` with the constant `1`; the other two fields are immediate. `add_union`: `D \ (A ∪ B) ⊆ D \ A`, so both functions are superharmonic there (`mono`, `add`). At `ξ ∈ A` the
condition for `v` holds along `𝓝[D \ A] ξ ≥ 𝓝[D \ (A ∪ B)] ξ`, and `w ≥ 0`; the same for `ξ ∈ B`.

```lean
theorem harmonicMeasure_of_mem (hx : x ∈ A) : harmonicMeasure D A x = 1

theorem harmonicMeasure_nonneg (hx : x ∈ D ∪ A) : 0 ≤ harmonicMeasure D A x

theorem harmonicMeasure_le_one (hx : x ∈ D ∪ A) :
    harmonicMeasure D A x ≤ 1

theorem harmonicMeasure_le (hv : IsSupersolution D A v) (hx : x ∈ D \ A) :
    harmonicMeasure D A x ≤ v x

theorem le_harmonicMeasure (hx : x ∈ D \ A) {t : ℝ}
    (h : ∀ v, IsSupersolution D A v → t ≤ v x) : t ≤ harmonicMeasure D A x

theorem exists_isSupersolution_lt (hx : x ∈ D \ A) {t : ℝ}
    (h : harmonicMeasure D A x < t) : ∃ v, IsSupersolution D A v ∧ v x < t
```

For `x ∈ D \ A` the set in the definition is nonempty (it contains `1`) and bounded below by `0`. Use `csInf_le`, `le_csInf`, `exists_lt_of_csInf_lt`. (The average of the constant `1` over a ball is `1` for any `D \ A`: `setAverage_const`, `measure_ball_pos`.)

## 5. Independence of the base point
```lean
theorem harmonicMeasure_lt_one_of_isPreconnected (hd : d ≠ 0) (hU : IsOpen (D \ A))
    (hc : IsPreconnected (D \ A)) (hp : p ∈ D \ A) (hq : q ∈ D \ A)
    (h : harmonicMeasure D A p < 1) : harmonicMeasure D A q < 1
```

Let `Ω = D \ A` and `G = {x ∈ Ω | ∃ v, IsSupersolution D A v ∧ v x < 1}`; for `x ∈ Ω`, `x ∈ G` iff `harmonicMeasure D A x < 1` (`exists_isSupersolution_lt`, `harmonicMeasure_le`).
* `G` is open: `v` is continuous on the open set `Ω`.
* `Ω \ G` is open: let `x ∈ Ω \ G` and `closedBall x s ⊆ Ω`, `s > 0`. If some `p ∈ ball x s` were in `G`, take `v` with `v p < 1`, replace it by `min v 1`, and take `w` from `exists_lift`.
  `w` is an upper function: superharmonic; `w ≥ 0` (item 4 with `m = 0`); for `ξ ∈ A`, `ξ ∉ closedBall x s` (this ball is contained in `D \ A`), which is closed, so `w = min v 1` near `ξ`. As
  `x ∈ ball x s`, `w x < 1`, so `x ∈ G`, a contradiction. Hence `ball x s ⊆ Ω \ G`.
Since `Ω` is preconnected and `p ∈ G`, `G = Ω` (`IsPreconnected.subset_left_of_subset_union`).

## 6. The infimum is zero
```lean
theorem exists_harmonicMeasure_lt (hU : IsOpen (D \ A)) (hp : p ∈ D \ A)
    (h : harmonicMeasure D A p < 1) {η : ℝ} (hη : 0 < η) :
    ∃ q ∈ D \ A, harmonicMeasure D A q < η
```

Write `ω` for `harmonicMeasure D A` and `m = sInf (ω '' (D \ A)) ∈ [0, 1)`. If the claim fails, `ω ≥ η` on `D \ A`, so `m ≥ η > 0`. For every upper function `v`, `v ≥ ω ≥ m` on `D \ A`, so
`(v - m)/(1 - m)` is an upper function: superharmonic (`add_const`, `const_mul` with `1/(1-m) > 0`), nonnegative, and at `ξ ∈ A`: `v ≥ 1 - δ(1-m)` near `ξ` gives `(v-m)/(1-m) ≥ 1 - δ`.
Hence `(v x - m)/(1 - m) ≥ ω x`, that is `v x ≥ m + (1-m) ω x`, for every `v`; with `le_harmonicMeasure`, `ω x ≥ m + (1 - m) ω x`, so `m (ω x - 1) ≥ 0` and `ω x ≥ 1` for all `x ∈ D \ A`. This contradicts `ω p < 1`.

## Implementation notes

* Order of the declarations: `SuperharmonicOn.sum` comes after `add`, `superharmonicOn_const` before both, and `harmonicMeasure_le` before `harmonicMeasure_le_one`.
* Three general lemmas were added in the quality pass, since M02, M04, M05, M09 and M10 had their own versions: `SuperharmonicOn.le_of_frontier_of_continuousWithinAt` (comparison for functions continuous up to the boundary),
  `IsSupersolution.le_of_frontier` (comparison of a harmonic function on `W \ A` with an upper function, `W` open and bounded) and `exists_mem_sphere_forall_sum_le` (step 2 of the proof of Proposition 1 in M04, for any series of nonnegative superharmonic functions).
* `exists_lift`: the continuity of the modification follows `continuousOn_ballLift` of Tau Ceti; items 2 and 4 use one description (`hbdry`) of the boundary behaviour of `H`. In section 5 the set `Ω \ G` is shown to be open and `IsPreconnected.subset_left_of_subset_union` is applied to `G` and `Ω \ G`, as planned.
