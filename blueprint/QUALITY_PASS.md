## Quality pass (Tau Ceti filters)

Final pass (December 2026) on the finished formalization, with the criteria of the companion projects
(`MR2086705` and `MR2036925`, `blueprint/QUALITY_PASS.md`). It started at commit `ee96dbd` (tag
`impl-complete`), on branch `impl/qp`.

Mechanical checks on the final tree:

* `grep` finds no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint`,
  `maxHeartbeats`, `have _ :=` or `(_h` in `UnavoidableBalls/`.
* The axioms of all 24 main theorems are `propext`, `Classical.choice` and `Quot.sound`
  (`#print axioms`).
* `scripts/lbuild UnavoidableBalls`: 0 errors, 0 warnings.
* `#lint in UnavoidableBalls` (14 linters): 0 errors in 265 declarations, plus 217 automatically
  generated ones (211 and 233 before the pass).
* `linter.flexible`, run by hand on a copy of every file, reports only the deliberate violation that was
  placed at the end of each copy.
* 15 files, 5415 lines (5647 before the pass). No line is longer than 100 characters; the longest file
  is `Regular.lean`, 776 lines (911 before); the longest declarations are `theorem3` and
  `exists_unavoidable_small_solid_angle`, 96 lines each (before the pass 11 declarations had more than
  100 lines, the longest one 203).
* `scripts/check_binders.py UnavoidableBalls`: 0 binders to review.
* `scripts/check_statements.py scaffold-reviewed .` reports one approved change, `lemma3` (made before
  this pass). The statements and docstrings of the 24 main theorems are, as text, those of
  `impl-complete` (compared by script). `Defs.lean` is unchanged.

Not run: `lake comparator`. `UBChallenge.lean` does not compile; see "Open remarks".

### Q1–Q6

- **Q1, library duplicates: changed.** Now taken from the libraries:
  - Geometry: the volume of a ball is Tau Ceti's `Measure.addHaar_real_ball_of_pos` (two inline copies);
  - ExamplesLattice: `norm_le_sum_abs` is Tau Ceti's `PiLp.norm_le_sum_norm`, and
    `nonempty_nat_equiv_sigma` is Mathlib's `nonempty_equiv_of_countable`; both were removed;
  - Superharmonic: the private lemma on small closed balls in an open set uses Mathlib's
    `eventually_closedBall_subset`.

  Kept: `exists_lift` (Tau Ceti's version for `ContinuousOn` is private), `SuperharmonicOn` (the notions
  of Tau Ceti are different ones; the comparison principle does go through `TauCeti.SubharmonicOn`),
  `pi_gaussianReal_eq_withDensity` (it is in `TauCeti.Probability.Distributions.Gaussian.Pi`, which is not
  compiled in the package store), and the facts about Brownian motion (no module of
  `TauCeti/Probability/BrownianMotion` is compiled).

  Search: `grep` in Mathlib and Tau Ceti, and `exact?` on 26 general-purpose statements with Mathlib and the
  1440 compiled modules of Tau Ceti under Analysis, MeasureTheory and Probability: 2 hits (the two lemmas
  removed from ExamplesLattice), 14 failures and 10 heartbeat timeouts. A timeout is not a proof of
  absence. The other helpers were only searched by keyword.
- **Q2, project duplicates: changed.** Now one copy, in the lowest module:
  - Superharmonic: the comparison principle in two forms, `SuperharmonicOn.le_of_frontier_of_continuousWithinAt`
    and `IsSupersolution.le_of_frontier` (used in Kernel, Annuli, Exhaustion and Addendum), and
    `IsSupersolution.continuousAt`;
  - Kernel: `isSupersolution_tsum_div_norm_sub_pow`, for the upper functions of `harmonicMeasure_closedBall`,
    of Proposition 1 and of the clusters;
  - Geometry: the dyadic shells (`shell`, `mem_shell`, `summable_of_summable_shell`), for TheoremOne and
    Regular; `sum_div_norm_sub_pow_le_geom`, `two_pow_div_two_pow_sub_two`, `le_norm_sub_of_mem_frontier`,
    `closedBall_subset_ballUnion`, `center_mem_interior_ballUnion`, `finrank_direction_top_le`;
  - TheoremOne: one private criterion, `summable_of_shell_bound`, for Theorem 1 and its two variants;
  - Regular: one normalisation of the constant of `ψ`, `exists_psi_le_mul`;
  - ExamplesLattice: the disjointness of consecutive clusters, `eq_of_add_eq_add_of_lt`, for Proposition 2 and
    Theorem 3.
- **Q3, hypotheses and imports: changed.** The unused-variables linter and `unusedArguments` are silent. Each
  direct import (except those of `Defs.lean`) was removed in turn: two were redundant and were deleted
  (Geometry in Annuli, Summable in Examples); without any of the others the file no longer compiles.
  Whether each hypothesis could be weakened was not tested systematically, and the hypotheses of the scaffold
  were left as they are.
- **Q4, proofs: changed.** No declaration has more than 100 lines. The long proofs were split into lemmas with a
  meaning of their own (list below). Of the 15 `classical` tactics, 8 remain; each of these is needed
  (tested by deletion). Each anonymous `have` (except those whose first line ends in `by`) was removed in
  turn: 21 were needless and are gone. Named `have`s were only checked by the linters.
- **Q5, names and docstrings: changed.** Every declaration, private ones included, has a docstring. The
  module docstrings were compared with the content, and 12 of 15 have implementation notes (not `Summable`,
  `Main` and `Defs`; the last one has a section on conventions). The names of ExamplesLattice were changed (table below).
  Three docstrings promised more than the statement and were corrected: `exists_exhaustion` (the sets were
  said to exhaust the balls), `harmonicMeasure_clusters_le` and `exists_stopping` (the random time is almost
  everywhere measurable; it is not stated that it is a stopping time); in `sum_div_norm_sub_pow_le` the
  description of the proof was corrected.
- **Q6, blueprint: changed.** M01–M11 have implementation notes at the end; M08 and the module table of the
  README now mention `ExamplesLattice`. The 58 Lean blocks of `Mxx_*.md` were compared with the code by script:
  all quoted statements (79 pieces, with the `variable` lines and definitions) agree with it, except for one
  proof sketch in M05, which is not a statement. The names quoted in the text were compared with the code, and
  the library names with `#check`. The plans above the notes are the original ones and still mention
  alternatives that were not used.

### Changes relative to `scaffold-reviewed`

| Declaration | Change | Reason |
|---|---|---|
| `lemma3` (Addendum) | `∃ R₀ > (0 : ℝ)` instead of `∃ R₀ > 0`; made before this pass | the radii were elaborated as natural numbers |

No statement of the scaffold was changed in this pass.

### Changes of public declarations that are not in the scaffold (ExamplesLattice)

| Before | Now |
|---|---|
| `lat`, `lat_apply` | `latticePoint`, `latticePoint_apply` |
| `abs_le_norm_lat`, `one_le_dist_lat` | `abs_le_norm_latticePoint`, `one_le_dist_latticePoint` |
| `summable_norm_lat_rpow` | `summable_norm_latticePoint_rpow` |
| `lattice_config` | `isBallConfiguration_latticePoint` and `isSeparated_latticePoint` |
| `Far` | `FarLattice` |
| `card_cube` | `natCast_card_cube` |
| `cube_lower_bound` | `le_sum_one_div_norm_sub_cubePoint` |
| `exists_far_cubes` | `not_summable_one_div_norm_farLattice_pow` and `infinite_farLattice` |
| `norm_le_sum_abs`, `nonempty_nat_equiv_sigma` | removed (Q1) |

New public declarations: in Superharmonic `superharmonicOn_const` (private before), the three of Q2 and
`exists_mem_sphere_forall_sum_le`; in Summable `superharmonicOn_div_max_norm_sub_pow`; in Regular
`summable_of_summable_div_one_add_mul`; in ExamplesLattice `cubePoint` with four lemmas, and
`eq_of_add_eq_add_of_lt`; those of Kernel and Geometry named in Q2.

Proofs that were split, with the new private lemmas:

* Geometry, `isPreconnected_compl_ballUnion`: `exists_larger_radii`, `exists_radial_push`;
* Regular, the dyadic form of the integral: `integrableOn_Ioi_one_iff`, `lintegral_dyadic_bounds`,
  `summable_dyadic_of_succ`; the two halves of the Remark on p. 231: `shell_separated`, `sum_shell_le`,
  `le_radius_of_mem_shell`, `potential_shell_le`, `le_card_shell`, `le_sum_shell`, `dyadic_term_le`;
* Exhaustion: `dist_midpoint_lt`, `dist_two_smul_lt`, and the structure `IsExhaustion` with its lemmas, instead
  of `exists_exhaustion_aux`;
* Addendum, `lemma3_aux`: `isOpen_setOf_mem_or_lt`, `tendsto_harnack_ratio`, `measureReal_le_of_isCompact`;
* Examples: `segment_add_le`, `log_le_sum_one_div_norm_sub_segment`, `summable_and_tsum_one_div_pow_three_le`,
  `exists_radius`, `one_le_card_mul_div_pow`, `summable_and_tsum_div_pow_lt_one`.

### Open remarks

* **`UBChallenge.lean` does not compile, and it did not before the pass.** `scripts/extract_statements.py` copies
  only the lines that start with `variable `, so it loses the second line of a `variable` command
  (`{a p x : Space d}` in Kernel, `{P : Measure Ω} {B : …}` in Brownian and Main), and one block does not know
  `HarmonicOnNhd` (no `open InnerProductSpace`). Moreover the committed `comparator/statements.lean` and
  `UBChallenge.lean` still have `lemma3` before its correction. `UBSolution.lean` is not in the repository. The
  scripts and the generated files were not changed here; they must be repaired and regenerated before
  `lake comparator` can run.
* The 24 main statements and the definitions were printed with the types of all numerals. No further
  elaboration trap was found: the numerals `ℕ` are dimensions and exponents (with `d ≥ 3` where `d - 2`
  occurs), and the quotients `1/4` and `3/4` are real.
* Docstrings of main theorems, not changed: `lemma3` speaks of the area of a set whose measurability is not proved
  (the statement uses the outer measure; the proof gives a closed subset with the same bound);
  `exists_unavoidable_small_solid_angle` calls the solid angles "comparable to" `(rₙ/|cₙ|)^(d-1)`, which is not
  formalized (README, section 1).
