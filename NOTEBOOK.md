# NOTEBOOK — MR2297888, Configurations of balls in Euclidean space that Brownian motion cannot avoid

Mistakes, gaps, clarifications and possible simplifications found in the source while formalizing it. Pages are those of the journal.
Types: **E** error, **G** gap, **T** typo, **C** clarification, **S** simplification. `κ = d-2`. All the numbered statements of the paper are true; one step of a proof is wrong as printed (N-08).
The entries were checked by an independent referee (`reviews/rv0_paper_audit.md`), who also found N-13 to N-29.

| Id | Page | Type | Entry |
|---|---|---|---|
| N-01 | 223 | C | `Ω` is called a region, so the union of the balls must be closed. This holds if the balls are locally finite, which follows from (S) and disjointness, but not from (1.1): small balls may accumulate at a point outside them. |
| N-02 | 226 | C | "By the maximum principle, it does not have full harmonic measure at 0 either" uses that `Ω` is connected. This is true for locally finite disjoint closed balls in dimension `d ≥ 2`; proof in blueprint M03. |
| N-03 | 224 | T | "directions on the sphere `S^d`" must be `S^{d-1}`. |
| N-04 | 227 | G | The annuli `2^k ε ≤ \|x - c_n\| < 2^{k+1} ε`, `k ≥ 1`, leave out the balls with `ε ≤ \|x - c_n\| < 2ε`, whose terms may be the largest. The annulus `k = 0` must be included, so there are `m_j + 2` annuli; the constant `4^{d+3}` is large enough. The same in the Remark on p. 228. |
| N-05 | 227 | S | The reduction to `r_n < ε` ("once `j` is sufficiently large") is not needed: at most one centre is at distance less than `ε` from `x`, and its term is at most `1` outside the balls. So Lemma 1 holds for every `j`. |
| N-06 | 229 | S | Lemma 2 and Theorem 1 are not needed for Theorem 2, and the balls need not be changed. Let `R_j = 2^j`, and let `u` and `σ_j` be the sums over the annulus `j` with the smaller radii `φ(2R_j) ≤ r_n`. Then `u ≤ 1 + Cσ_j` on the balls, so `1 - Q_j ≥ cσ_j/(1 + Cσ_j)`; `∑σ_j = ∞` if the integral diverges, and then `∑(1 - Q_j) = ∞`. Lemma 2 follows from Theorem 2. (With the original radii `u ≤ 1 + Cσ_j` is false.) |
| N-07 | 231 | C | Remark: `ψ` must be measurable, and `B(x, Rψ(x))` means `B(x, Rψ(\|x\|))`. |
| N-08 | 233 | E | Theorem 3 asks for `r_n^κ\|c_n\|² ≤ f(\|c_n\|)`, but the radii are chosen with `r_n^κ m_n² = f(m_n)`, where `m_n` is larger than `\|c_n\|`; so `f(\|c_n\|)` may be smaller than needed (the referee gives an example in `ℝ³`). Since `\|c_n\| ≥ m_n/4`, take `r_n^κ m_n² = f(m_n/4)` and `f(m_n/4) ≥ n^{2d}`. |
| N-09 | 232 | S | The lower bound `u ≥ ak²` on the balls of a cluster needs no counting: the `k^d` centres are at distance at most `Ck` from `x`, so `u(x) ≥ k^d (Ck)^{2-d}`. |
| N-10 | 233 | C | The numbers `k_n = m_n/n²` must be integers: take for `m_n` a multiple of `n²`. The clusters are disjoint for large `n`. "We assume `f(x) ≤ 4^{2-d}x²`" is no loss of generality: replace `f` by the minimum of the two functions. |
| N-11 | 233 | T | `w_n(0)` must be `ω_n(0)`. |
| N-12 | 233–234 | C | In the addendum the sets `A`, `B` must be closed, and `u` "nonnegative" instead of "positive" (`A = ∅`). The conditions do not determine `u_E`: it is the probability of hitting `E`. `u ≥ 1` on the boundary of `A ∪ B` holds q.e. With upper functions instead of `u_E`, no statement quasi-everywhere is needed. |
| N-13 | 230 | G | Proof of (4.2): "those `k` with `ε2^k ≤ 6R_j`" may leave out the last annulus `ε2^{k-1} ≤ \|x - c_n\| ≤ ε2^k`. It must be `ε2^{k-1} ≤ 6R_j`, twice; only the constant changes. |
| N-14 | 230 | G | Same place: the annuli start at distance `ε`; it must be said that `\|x - c_n\| ≥ ε` for `n ≠ m`. This is clear if `r_m ≤ ε`; otherwise `\|x - c_n\| ≥ r_n = r_m > ε`. |
| N-15 | 231 | G | Remark: "with the same proof" is not enough if `ψ(x)` is not small compared with `x`, for then an annulus may contain no centre. The annuli in which `ψ(x) ≥ ηx` contribute a finite amount to the integral and may be omitted. |
| N-16 | 232–233 | G | The ball that contains the cluster has radius `C_d k`, and `C_d > 1` for large `d`. The estimate of `u(0)` needs `\|c_i\| ≥ m/4`, which is not said. Both hold if `C_d k ≤ m/4`, true for large `n` since `k_n/m_n = 1/n²`. |
| N-17 | 227, 229 | C | `S_{j+1} ∩ Ω_j` is empty, as `Ω_j ⊂ B(0, R_{j+1})`: it must be "hits `S_{j+1}`". |
| N-18 | 226 | C | "If `0 < a_j < 1`" must be "`0 ≤ a_j ≤ 1`": `Q_j = 1` is possible. |
| N-19 | 226 | C | The balls with `\|c_n\| ≤ ε` are in no `I_m`, `m ≥ 1`; they are finitely many. |
| N-20 | 229 | C | The sum and the integral "are comparable" means that they converge or diverge together. |
| N-21 | 229 | C | Lemma 2: "unbounded" means as `r → ∞`. |
| N-22 | 225 | C | Theorem 3 needs `d ≥ 3`. |
| N-23 | 228 | C | String of beads: the balls must be disjoint, which `r_n ≤ M/log n` gives only for large `n`. |
| N-24 | 233 | C | `f(x) ≤ 4^{2-d}x²` gives only `r_n ≤ 1/4`; with N-08 the inequality is strict. "Exceeds" must be "is at least" (twice). |
| N-25 | 233 | C | `r_n` is the radius of the balls of the cluster `n` in the proof, but the radius of the ball `n` in the statement. |
| N-26 | 225 | C | The argument that `{u < 1/2}` is unbounded should end with the contradiction to `u(0) < 1/2`; "is less than its harmonic measure" should be "is at most". |
| N-27 | 225, 229, 230, 234 | T | `B(c_n, r_n)` in Theorem 2 must be the closed ball; extra parenthesis in Lemma 2; "the boundary of a ball `S(c_m, r_m)`" must be "`B(c_m, r_m)`"; "there is point `p`". |
| N-28 | 224 | S | In Theorem 1 the balls need not be disjoint: (S) and (1.2) are enough. |
| N-29 | 231 | T | "`B̄_1, B̄_2, … B̄_{2k}`": comma after the dots. |

## Clarifications needed in the formalization
* **Lemma 3, types of the radii.** The first Lean statement had `∃ R₀ > 0, ∀ R ≥ R₀, …`, which Lean read with natural numbers `R₀`, `R`; the reviewers did not notice. The implementer did. It is now `∃ R₀ > (0 : ℝ)`. After this the binder types of all declarations were printed and checked; there was no other case.
