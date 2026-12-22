# rv0 — audit of the paper (Carroll, Ortega-Cerdà, Ann. Acad. Sci. Fenn. Math. 32 (2007), 223–234)

Read from page images of the journal PDF; every estimate was recomputed by hand, some constants also numerically. Lean was read, not built.
**Result.** All numbered statements (Prop. 1–3, Thm. 1–3, Lemmas 1–3) and both Remarks are true with the paper's conventions ("region" = open and connected; closed sets in § 6).
One proof step is wrong as printed (A-01); the other proofs have repairable omissions. Severities: **error**, **gap**, **clarification**, **typo**, **simplification**.
Notation: `κ = d-2`.

## 1. Findings

### Errors and gaps
**A-01 — error — p. 233, proof of Theorem 3 (= N-08).** With `r_n^κ m_n² = f(m_n)`, a ball with centre `c` of the cluster `n` has `r_n^κ|c|² = f(m_n)|c|²/m_n²`, and `|c| < m_n`, so `f(|c|)` may be much smaller.
Counterexample to the step, `d = 3`: `x_n = (n!)^4`, `f = x_n²/4` on `[x_n, x_{n+1})`, `f = 0` on `[0,1)`, `m_n = x_n`. All the requirements hold for `n ≥ 3` (`f ≤ x²/4`, `f(m_n) ≥ n^6`, `m_n > 2m_{n-1}`, `n² | m_n`), but `r_n|c|² = |c|²/4 ≥ m_n²/64`, while `f(|c|) = m_n²/(4n^8)`.
*Fix*: "for which `f(m_n/4) ≥ n^{2d}` … so that `r_n^{d-2}m_n² = f(m_n/4)`", and in the last paragraph "Since `r_n^{d-2}m_n² = f(m_n/4) ≥ n^{2d}`". Then `r_n^κ|c|² ≤ f(m_n/4) ≤ f(|c|)` because `m_n/4 ≤ |c| ≤ m_n`; the harmonic measure estimate does not involve `r_n`; the general term is `f(m_n/4)(k_n/m_n)^d ≥ 1`.
The arXiv version (cluster centred at distance `m`) has the same error; the change to `m/2` in the journal gives `|c| ≤ m`, which is the wrong direction for `f`.

**A-02 — gap — p. 227, proof of (3.3) (= N-04).** Annuli `k ≥ 1` omit the centres with `ε < |x-c_n| ≤ 2ε`. They exist (`|c_n-c_m| = 2ε` and `x` on the segment), and their terms are the largest ones.
*Fix*: "at a distance of at least `2^kε` but less than `2^{k+1}ε` from `x`, for `k ≥ 0`"; "Since `m_j + 2` annuli centred at `x` will cover all centres"; both sums from `k = 0`. The count `(2^{k+1}+1)^d ≤ 4^d2^{kd}` holds for `k = 0`, and `∑_{k=0}^{m_j+1}4^k ≤ 4^{m_j+2}/3`, so `4^{d+3}` is unchanged (there is a factor 3 to spare).
The parenthesis of the Remark on p. 228 needs the same change (`k ≥ 0`).

**A-03 — gap — p. 230, proof of (4.2) (new).** The annulus `k` is `ε2^{k-1} ≤ |x-c_n| ≤ ε2^k`, so "we need only count those `k` with `ε2^k ≤ 6R_j`" may drop the last annulus. Example: `ε = 1`, `R_j = 170`: the annuli counted reach `512`, but centres occur at distance up to about `4R_j = 680`.
*Fix*: "those `k` with `ε2^{k-1} ≤ 6R_j`", also under the summation sign. Only the constant `A` changes.

**A-04 — gap — p. 230, same place (new).** The annuli start at distance `ε`, but it is not said why no other centre is closer to `x` than `ε` (in Lemma 1 this came from `r_n < ε`, which is not available here).
*Fix*: add "If `n ≠ m`, then `|x-c_n| ≥ ε`: this is clear if `r_m ≤ ε`, and otherwise `|x-c_n| ≥ r_n = r_m > ε`." (All radii in `I_j` are equal and the balls are disjoint.)

**A-05 — gap — p. 231, Remark (new).** "With the same proof" is not enough if `ψ(x)` is not small compared with `x`: the annulus `R_j ≤ |x| ≤ 2R_j` need not contain any centre, and the lower bound (4.3) fails. The statement is true: where `ψ(2^k) ≥ η2^k`, the integral over `[2^k,2^{k+1}]` is `O(2^{-kκ})`, so these annuli can be left out.
*Fix*: add "(annuli in which `ψ(x) ≥ ηx` contribute a finite amount to the integral and may be omitted)".

**A-06 — gap (small) — p. 232–233, cluster (new).** (i) `k^d` lattice points fill a ball of radius about `v_d^{-1/d}k`, `v_d` the volume of the unit ball. For `d ≤ 12` this is at most `k`, for `d ≥ 13` it is larger (`2.5k` for `d = 100`), and then `k ≤ m/4` does not keep the cluster away from `0`.
(ii) `u(0) ≤ A k^d/m^{d-2}` needs a lower bound for `|c_i|`; the text only gives the upper bound `m`.
*Fix*: "in a large ball that has radius at most `C_dk` … We assume that `C_dk ≤ m/4` … The distance of the centre of any ball in `C_{m,k,r}` to the origin is between `m/4` and `m`." As `k_n/m_n = 1/n²`, this holds for `n ≥ n_0`.

### Clarifications
**A-07 — p. 223 (= N-01).** "Region" presupposes that the union of the balls is closed. See N-01 below.

**A-08 — p. 226 (= N-02).** Connectedness of `Ω`, used in "by the maximum principle", is assumed in "region"; it is automatic if the union is closed.

**A-09 — p. 227 and p. 229 (new).** `S_{j+1} ∩ Ω_j` is empty, because `Ω_j ⊂ B(0,R_{j+1})` and `S_{j+1}` is part of its boundary. *Fix* (two places): "hits `S_{j+1}`" instead of "hits `S_{j+1} ∩ Ω_j`" (that is, before it hits the balls).

**A-10 — p. 226 (new).** "If `0 < a_j < 1`" should be "If `0 ≤ a_j ≤ 1`": `Q_j = 1` is possible when there are no balls in or inside the annulus `j`. Also `∑_j` runs over large `j` only, which is enough.

**A-11 — p. 226 (new).** The indices with `|c_n| ≤ ε` are in no `I_m`, `m ≥ 1`. They are finitely many by (S), so the choice of `k_0` is right; one could say so.

**A-12 — p. 229 (new).** "are comparable" should be "converge or diverge together": there is no inequality with constants between the two values (the lower limit of the integral is not specified, and centres near `0` contribute).

**A-13 — p. 229, Lemma 2 (new).** "unbounded function of `r`" means as `r → ∞`. This is automatic if `φ` is defined and finite on `[0,∞)`, but not if `φ` is only defined on `(0,∞)`. Similarly the choice of `A_2` in (4.3) is valid for large `j` only.

**A-14 — p. 225 (new).** Theorem 3 (and the proof in § 5) needs "We suppose that `d ≥ 3`".

**A-15 — p. 228 (new).** String of beads: the balls must be disjoint, which `r_n ≤ M/log n` gives only for large `n`. *Fix*: "we put disjoint closed balls of radius `r_n` at the points `(n,0,0)`".

**A-16 — p. 231 (= N-07).** `ψ` measurable, `B(x,Rψ(|x|))`.

**A-17 — p. 233 (= N-10).** `k_n` integer; disjoint clusters. *Fix*: "for which … `m_n` is a multiple of `n²` and `m_n > 2m_{n-1}`"; "taking `n_0` sufficiently large" then gives disjoint clusters as well.

**A-18 — p. 233 (new).** `f(x) ≤ 4^{2-d}x²` gives `r_n ≤ 1/4`, not `r_n < 1/4`. With the correction A-01 the strict inequality holds; otherwise write `≤`, which is enough. "exceeds" (twice, last paragraph) should be "is at least"; the second is an equality for `k_n = m_n/n²`.

**A-19 — p. 233 (new).** `r_n` and `c_n` denote the balls in Theorem 3, but `r_n` is the common radius of the cluster `n` in the proof. *Fix*: write `ρ_n` for the radii of the clusters.

**A-20 — pp. 233–234 (= N-12, with additions).** (i) `A`, `B` closed. (ii) "positive harmonic function" must be "nonnegative": for `A = ∅`, which is avoidable, there is no positive harmonic function on `ℝᵈ` with infimum `0`. The same in Lemma 3.
(iii) `u_E` is not determined by these conditions (one may add a multiple of a kernel with pole at an isolated point of `E`), so "associated" and "bounded" (proof of Prop. 3) need the choice `u_E(x) = P_x(hit E)`. The proofs also work for every nonnegative `u_E`: the first display of the proof of Lemma 3 only needs `u_E(q) ≥ ∫u_E dμ_R`.
(iv) Proof of Prop. 3: "On the boundary of `A ∪ B` it satisfies `u ≥ 1`" holds q.e.

**A-21 — p. 225 (new).** "The set … is unbounded" is proved by contradiction with `u(0) < 1/2`; the last sentence should end "…, which contradicts `u(0) < 1/2`". "is less than" for `ω(0,S(c_n,r_n);Ω_N)` should be "is at most" (there may be only one ball).

### Typos
**A-22 — p. 224 (= N-03)** `S^d` → `S^{d-1}`. **A-23 — p. 233 (= N-11)** `w_n(0)` → `ω_n(0)`.
**A-24 — p. 225, Theorem 2** `B(c_n,r_n)` → `B̄(c_n,r_n)`. **A-25 — p. 229, Lemma 2** `{B̄(c_n,r_n))}` has an extra parenthesis.
**A-26 — p. 230** "the boundary of a ball `S(c_m,r_m)`" → "`B(c_m,r_m)`". **A-27 — p. 234** "there is point `p`" → "there is a point `p`".
**A-28 — p. 231** "`B̄_1, B̄_2, … B̄_{2k}`" and "`i = 1, 2, … 2k`": comma after the dots.

### Simplifications
**A-29 (= N-05, N-09)**: correct, see below.
**A-30 — Theorem 1, hypotheses.** Disjointness of the balls is not used: (S) and (1.2) give `r_n → 0`, hence local finiteness, and the estimate of `u` only uses points outside the open balls. The same for both variants on p. 228 in the direction "avoidable ⇒ finite" and for Lemma 1. It is needed for Prop. 1 (connectedness).

### Checked and correct
`(r/|x-c|)^κ`; the example on p. 224 (sum `∑1/m`; `∑ m^{d-1}(ρ_m/m)^{d-1} = ∑m^{-2(d-1)/(d-2)} < ∞`); § 2; the constant of (3.3); (3.5) (`2κ ≥ d-1` iff `d ≥ 3`); (3.2); the exponents of the Remark on p. 228 (sums over annuli `2^k` and `1`); convergence in codimension 3;
`φ̃` is still decreasing; `B(c_n,r_n) ⊂ B(0,4R_j)` for `n ∈ I_j`; (4.3), (4.4); the exponent in the Remark on p. 231; Prop. 2: `log⌊n/log n⌋ ≥ ½ log n` for all `n ≥ 3` (tested to `2·10^6`), so the constant `8` is right, and the strings `H_n`, `n ≥ 3`, are disjoint and separated by `1`;
`u ≥ ak²`; Lemma 3: `s > 7/8` follows from the display, and the Poisson kernel tends to `1` uniformly.
Journal against TeX, differences that matter: 4 residue classes instead of `⌈(3d-5)/(d-2)⌉`; `48` → `8`; "avoidable" → "unavoidable" in Akeroyd's question (the TeX is wrong); cluster at distance `m/2`; "q.e." added.

## 2. NOTEBOOK entries
| Id | Verdict | Reason |
|---|---|---|
| N-01 | correct, imprecise | It is an implicit hypothesis of "region", not a mistake. "Ω open and connected" can be shortened to "the union is closed": a component of the closed set `⋃B̄_n ∪ {∞}` of the sphere is one ball or `{∞}` (Sierpiński), and if a closed set separates two points then one of its components does. Closed is weaker than locally finite: small balls may accumulate at the boundary of a large one. "Proposition 1 needs this assumption" is too strong: without it `Ω` is not a region; I do not claim that the statement for hitting probabilities becomes false. |
| N-02 | correct; type should be C | Connectedness is part of "region" (p. 223, first line). |
| N-03 | correct | |
| N-04 | correct | See A-02. Add that the number of annuli becomes `m_j + 2` and that p. 228 needs the same change. |
| N-05 | correct | If `x` is outside the open balls, a centre at distance `< ε` is unique and its term is `≤ 1`; the others, also `c_m` itself, are at distance `≥ ε` and `< 3ε2^{m_j}` (as `r_m < |c_m|`), covered by the annuli `0,…,m_j+1`. It does not extend to the variant with `log|c_n|`, where `j` must be large. |
| N-06 | **wrong as worded**, idea correct | See below. |
| N-07 | correct | Add A-05. |
| N-08 | correct | See A-01: explicit counterexample, and the proposed repair works (it also gives `r_n < 1/4`). |
| N-09 | correct | `C` depends on `d` only; the ball itself is included. |
| N-10 | correct, incomplete | `m_n` a multiple of `n²` settles the integers. The minimum of `f` and `4^{2-d}x²` is increasing and unbounded, and the conclusion for it implies that for `f`. |
| N-11 | correct | |
| N-12 | correct, incomplete | See A-20 (ii)–(iv). |

**N-06 in detail.** If `σ_j = ∑_{n∈I_j}(r_n/|c_n|)^κ`, then "`u ≤ 1 + Cσ_j` on the balls" is false with `C` depending on `d, ε, R` only. Let `d = 3`, let `φ = 1/4` up to slightly beyond `R_j` and tiny afterwards, and let the centres with `R_j ≤ |c| ≤ R_j + δ` be a square patch of `L²` points at mutual distance `~1` on `S(0,R_j)`, the other centres
having slightly larger norm (this is compatible with (S) and uniform density). Then `u ~ φL` in the middle of the patch and `σ_j ~ φL²/R_j`: for `R_j = 10^6`, `L = 400`, `u ≈ 353` and `σ_j ≈ 0.04`. The conclusion also fails: the probability of hitting the patch from a far point of `S_j` is at most about `0.37L/R_j ≈ 1.5·10^{-4}`,
much less than `σ_j/(1+Cσ_j)`.
So the radii in one annulus must be made equal, which is what the change of `φ` does. What is not needed is to change the *balls*: use the smaller radii `φ(2R_j)` in `u` and in `σ_j` only (blueprint M07 does this, `ρ k n = φ(2^{k+1})`). *Replace the entry by*: "Let `σ_j = ∑_{n∈I_j}(φ(2R_j)/|c_n|)^{d-2}`, with `R_j = 2^j`, and let `u` be the sum with the radii `φ(2R_j) ≤ r_n`. Then
`u ≤ 1 + Cσ_j` on the balls, so `1 - Q_j ≥ cσ_j/(1+Cσ_j)`; `∑σ_j = ∞` if the integral diverges, since `φ` is decreasing. So Lemma 2 and Theorem 1 are not needed for Theorem 2, and Lemma 2 follows from Theorem 2." For the Remark on p. 231 add the omission of the annuli with `ψ(2^k) ≥ η2^k` (A-05).

## 3. Lean statements against the paper
No statement was found to be false. Kinds: **S** strengthening, **C** clarification, **L** loss.

| Declaration | Deviation | Kind |
|---|---|---|
| `harmonicMeasure`, `AvoidableFrom` | Perron–Wiener–Brelot definition with *continuous* upper functions instead of hitting probability. For `d ≥ 3` and closed sets it is the hitting probability (Poisson modification shows that continuity costs nothing). The equality is proved for locally finite disjoint balls only. | C; small L for the general closed sets of § 6 |
| the same for `d = 2` | If `A ≠ ∅` is closed in `ℝ²`, then `min(v,1)` extended by `1` is a positive superharmonic function on the plane, hence constant, and `harmonicMeasure univ A = 1`. So `AvoidableFrom` means `A = ∅`, whereas a point is avoidable for Brownian motion. | see `lemma3` |
| `IsBallConfiguration` | "non-overlapping" is read as disjoint closed balls; tangent balls are excluded. Any index type. | C, S |
| `IsSeparated` | same as (S) | — |
| `IsRegularlyLocated` | `φ` positive and nonincreasing on `[0,∞)` (excludes `φ(0+) = ∞`, which does not matter: only values at `|c_n|` and at infinity count) | C |
| `IsPsiRegularlyLocated` | `ψ` measurable, `ψ(|x|)`, `x ≠ 0` | C |
| `IsBrownianMotion` | independent coordinates; a.s. continuous paths | — |
| `proposition1` | extra hypothesis `LocallyFinite` (implicit in "region"); `IsClosed (ballUnion c r)` would be enough mathematically, and `avoidableFrom_of_summable` covers closed unions with connected complement, also overlapping balls | C, S |
| `lemma1` | form (3.2) for `Ω_j`, not (3.1) for `Q_j`; every `m ≥ 0` instead of large `j`; same constant | S; L of `Q_j` (harmless, `Q_j ≤ Q̂_j` is trivial) |
| `theorem1` | exact. Disjointness is an unused strength (A-30), as printed. | — |
| `theorem1_hyperplane`, `theorem1_codim_two` | subspaces of dimension `≤ d-1`, `≤ d-2` | S |
| `avoidableFrom_codim_three` | dimension `≤ d-3`; separation explicit | S, C |
| `beads_avoidableFrom_iff` | disjointness as hypothesis (A-15); index shifted by 2, `r n` is the radius at `n+2` | C |
| `exists_unavoidable_small_solid_angle` | existence only, with a sum `< η`; the configuration of p. 224 on the spheres `S(0,m)` is not formalized, and the comparison of the sum with the measure of the directions is left out | S (quantified "arbitrarily small"), small L |
| `theorem2` | exact; integral over `(1,∞)` | C |
| `lemma2` | exact; unbounded on `[0,∞)`, equivalent to unbounded at infinity | C |
| `avoidableFrom_iff_integrableOn_psi` | exact with N-07 | C |
| `proposition2` | adds radii `1/4` and centres on a line | S |
| `theorem3` | exact; `d ≥ 3` explicit; "increasing" as nondecreasing | C |
| `lemma3` | `u_E` replaced by the harmonic measure; closed sets; connected complement not needed, only avoidable from one point; sphere parametrised by the unit sphere | C, S; small L of the q.e. formulation |
| `proposition3` | closed sets; complements of `A` and `B` need not be connected; conclusion from every point outside `A ∪ B` | C, S |
| `lemma3`, `proposition3` for `d = 2` | true, but only about `A = ∅`; they do not say the printed statement for polar sets | L if advertised for `d = 2` |
| `brownian_hitting_probability`, `avoidableFrom_iff_brownian` | every starting point; local finiteness explicit; for every Brownian motion (existence not proved) | S, C |

**B-01 (minor)**: use `3 ≤ d` in `lemma3` and `proposition3`, or say in the docstrings that for `d = 2` `AvoidableFrom A p` holds only for `A = ∅`. In `Defs.lean`, the sentence "It is the probability that Brownian motion started at `x` hits `A`" needs "for `d ≥ 3`".
**B-02 (minor)**: `README.md` § 1 should list that for the closed sets of the addendum the equality with the hitting probability is not formalized.
**B-03 (optional)**: `theorem1`, `lemma1`, `theorem1_hyperplane`, `theorem1_codim_two` hold without `disjoint` (only `pos` and `zero_notMem` are used, plus local finiteness from the bound on the radii).
**B-04 (minor)**: `README.md` § 2 says "For regularly located balls `K_j = 1 + Cσ_j`"; say there that `σ_j` is computed with the radii `φ(2^{j+1})` (N-06).
