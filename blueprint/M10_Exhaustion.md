# M10 Exhaustion — the harmonic measure of a family of balls

File `UnavoidableBalls/Exhaustion.lean`. Depends on: M01, M02, M03; Tau Ceti `PDE.Perron.Barrier` (Dirichlet problem under the exterior sphere condition), `PDE.Harnack.Convergence`. `A = ballUnion c r`, `Ω = Aᶜ`, `ω = harmonicMeasure univ A`.

```lean
theorem exists_dirichlet_solution (hd : 3 ≤ d) (I : Finset ι) (hr : ∀ n ∈ I, 0 < r n)
    {R : ℝ} (hR : 0 < R) (hI : ∀ n ∈ I, closedBall (c n) (r n) ⊆ ball 0 R) :
    ∃ s : Space d → ℝ, Continuous s ∧ (∀ x, 0 ≤ s x) ∧ (∀ x, s x ≤ 1) ∧
      (∀ n ∈ I, ∀ x ∈ closedBall (c n) (r n), s x = 1) ∧ (∀ x ∉ ball 0 R, s x = 0) ∧
      HarmonicOnNhd s (ball 0 R \ ⋃ n ∈ I, closedBall (c n) (r n))
```

`F = ⋃_{n∈I} closedBall cₙ rₙ` compact, `U = ball 0 R \ F` open and bounded. Boundary data `g = 1` on `F`, `0` off `ball 0 R`, continuous on `frontier U ⊆ F ∪ sphere 0 R` (disjoint closed sets). `TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_of_exterior_sphere`: the exterior sphere condition follows from the parallelogram law (`parallelogram_law_with_norm ℝ`):
* `‖ξ‖ = R`, `y = (2:ℝ) • ξ`: for `‖x‖ ≤ R`, `x ≠ ξ`, `‖x-2ξ‖² = 2‖x-ξ‖² + 2R² - ‖x‖² ≥ R² + 2‖x-ξ‖² > R² = ‖ξ-2ξ‖²`;
* `ξ ∈ F`: `ξ ∈ closedBall cₙ rₙ`, and `closure U` avoids `ball cₙ rₙ`, so `|ξ - cₙ| = rₙ`. Take `y = midpoint ℝ cₙ ξ`: for `‖x-cₙ‖ ≥ rₙ`, `x ≠ ξ`, `‖x-y‖² = ½‖x-cₙ‖² + ½‖x-ξ‖² - ¼rₙ² > ¼rₙ² = ‖ξ-y‖²`. The balls may overlap.

Define `s` = solution on `closure U`, `1` on `F`, `0` off `ball 0 R`; it is continuous (closed sets `closure U`, `F`, `(ball 0 R)ᶜ` cover the space, and the values agree on the intersections). `0 ≤ s ≤ 1`: comparison with constants.

```lean
theorem exists_exhaustion (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    ∃ (F : ℕ → Set (Space d)) (R : ℕ → ℝ) (s : ℕ → Space d → ℝ),
      (∀ j, IsClosed (F j) ∧ F j ⊆ ballUnion c r ∧ F j ⊆ ball 0 (R j) ∧ 0 < R j) ∧
      (∀ j, Continuous (s j) ∧ (∀ x, 0 ≤ s j x) ∧ (∀ x, s j x ≤ 1) ∧ (∀ x ∈ F j, s j x = 1) ∧
        (∀ x ∉ ball 0 (R j), s j x = 0) ∧ HarmonicOnNhd (s j) (ball 0 (R j) \ F j)) ∧
      ∀ x, Tendsto (fun j ↦ s j x) atTop (𝓝 (harmonicMeasure univ (ballUnion c r) x))
```

For `j ∈ ℕ` let `I_j` be the finite set of `n` whose ball meets `closedBall 0 j`; `F_j = ⋃_{I_j} closedBall cₙ rₙ`; choose `R_j` with `F_j ⊆ ball 0 R_j`, `R_j ≥ j+1`, `R` monotone (recursively). `s_j` from the previous lemma.
1. *`s_j ≤ s_{j+1}`*: outside `ball 0 R_j`, `s_j = 0`; on `F_{j+1} ⊇ F_j`, `s_{j+1} = 1`; on `U = ball 0 R_j \ F_{j+1}` both functions are harmonic and continuous on `ℝᵈ`, and `s_j ≤ s_{j+1}` on the frontier. Comparison.
2. *Limit*. `s_∞ x = ⨆_j s_j x ≤ 1`. For every ball `closedBall x t ⊆ Ω`, the functions `s_j` with `closedBall x t ⊆ ball 0 R_j` are harmonic on `ball x t` (`F_j ⊆ A`). By `TauCeti.harmonicOnNhd_iSup_of_monotone` on the (preconnected) ball, `s_∞` is harmonic on `Ω`.
3. *`ω ≤ s_∞` on `Ω`*: `s_∞` is an upper function: superharmonic, `≥ 0`; for `ξ ∈ A`, `ξ ∈ F_j` for `j ≥ |ξ|`, and `s_∞ ≥ s_j → 1` at `ξ`.
4. *`s_j ≤ v` on `Ω`* for every upper function `v`: outside `ball 0 R_j`, `s_j = 0 ≤ v`; on `ball 0 R_j \ A` comparison: at `z ∈ A`, `v ≥ 1-δ` and `s_j ≤ 1`; at `z ∉ A`, `‖z‖ = R_j`, `s_j` is continuous with value `0`. So `s_∞ ≤ ω`.
5. For `x ∈ A` both are `1` (`s_j x = 1` for large `j`). `tendsto_atTop_ciSup`.

```lean
theorem harmonicOnNhd_harmonicMeasure (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    HarmonicOnNhd (harmonicMeasure univ (ballUnion c r)) (ballUnion c r)ᶜ
```

`ω = s_∞` on the open set `Ω`, and 2. (Prove 1–5 as private lemmas about one construction, so that they can be used here.)

```lean
theorem continuous_harmonicMeasure (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) :
    Continuous (harmonicMeasure univ (ballUnion c r))
```

On `Ω`: harmonic. At `ξ ∈ A`: `ω ξ = 1`, `s_j ≤ ω ≤ 1` everywhere with `s_j` continuous and `s_j ξ = 1` for some `j`.

```lean
theorem avoidableFrom_iff_exists_harmonic (hd : 3 ≤ d) (hr : ∀ n, 0 < r n)
    (hfin : LocallyFinite fun n ↦ closedBall (c n) (r n)) {p : Space d} :
    AvoidableFrom (ballUnion c r) p ↔
      ∃ u : Space d → ℝ, Continuous u ∧ HarmonicOnNhd u (ballUnion c r)ᶜ ∧ (∀ x, 0 ≤ u x) ∧
        (∀ x, u x ≤ 1) ∧ (∀ x ∈ ballUnion c r, u x = 0) ∧ 0 < u p
```

If `p` is in a ball both sides are false. (⇒) `u = 1 - ω`. (⇐) Given `u`, the function `1 - u` is harmonic on `Ω`, `≥ 0`, continuous with value `1` on `A`: it is an upper function. So `ω p ≤ 1 - u p < 1`.

## Implementation notes

* The boundary data is a Urysohn function `g` on `ℝᵈ` (`1` on the balls, `0` outside `ball 0 R`), and `s` is the solution on `U` and `g` elsewhere; so the closed sets need not be glued. The two geometric facts of the exterior sphere condition are the private lemmas `dist_midpoint_lt` and `dist_two_smul_lt`.
* The radii are given by a formula, `R_j = j + 1 + ∑_{n ∈ I_j} (‖cₙ‖ + rₙ)`, which is monotone in `j`; no recursion.
* The construction is the private structure `IsExhaustion`, with the lemmas `monotone` (1), `harmonicOnNhd_iSup` (2), `iSup_eq` (3–5) and `tendsto`; `exists_exhaustion`, `harmonicOnNhd_harmonicMeasure` and `continuous_harmonicMeasure` are deduced from them.
  The statement of `exists_exhaustion` does not say that the sets increase, nor that they exhaust the balls.
