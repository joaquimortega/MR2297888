# NOTEBOOK — MR2297888, Configurations of balls in Euclidean space that Brownian motion cannot avoid

Mistakes, gaps, clarifications and possible simplifications found in the source while formalizing it. Pages are those of the journal.
Types: **E** error, **G** gap, **T** typo, **C** clarification, **S** simplification.

| Id | Page | Type | Entry |
|---|---|---|---|
| N-01 | 223 | C | `Ω` is called a region, so the union of the balls must be closed. This holds if the balls are locally finite, which follows from (S) and disjointness, but not from (1.1): small balls may accumulate at a point outside them. Proposition 1 needs this assumption (or that `Ω` is open and connected). |
| N-02 | 226 | G | "By the maximum principle, it does not have full harmonic measure at 0 either" uses that `Ω` is connected. True for locally finite disjoint closed balls in dimension `d ≥ 2`; proof in blueprint M03. |
| N-03 | 224 | T | "directions on the sphere `S^d`" must be `S^{d-1}`. |
| N-04 | 227 | G | The annuli `2^k ε ≤ \|x - c_n\| < 2^{k+1} ε`, `k ≥ 1`, leave out the balls with `ε ≤ \|x - c_n\| < 2ε`. The annulus `k = 0` must be included; the constant `4^{d+3}` is large enough. |
| N-05 | 227 | S | The reduction to `r_n < ε` ("once `j` is sufficiently large") is not needed: at most one centre is at distance less than `ε` from `x`, and its term is at most `1` outside the balls. So Lemma 1 holds for every `j`. |
| N-06 | 229 | S | Lemma 2 and Theorem 1 are not needed for Theorem 2. If `σ_j` is the sum over the annulus `j`, then `u ≤ 1 + Cσ_j` on the balls, so `1 - Q_j ≥ cσ_j/(1 + Cσ_j)`, and `∑σ_j = ∞` implies `∑(1 - Q_j) = ∞`. Lemma 2 follows from Theorem 2, and the change of `φ` is not needed. The same proof gives the Remark on p. 231. |
| N-07 | 231 | C | Remark: `ψ` must be measurable, and `B(x, Rψ(x))` means `B(x, Rψ(\|x\|))`. |
| N-08 | 233 | E | Theorem 3 asks for `r_n^{d-2}\|c_n\|² ≤ f(\|c_n\|)`, but the radii are chosen with `r_n^{d-2} m_n² = f(m_n)`, where `m_n` is larger than `\|c_n\|`; so `f(\|c_n\|)` may be smaller than needed. Since `\|c_n\| ≥ m_n/4`, take `r_n^{d-2} m_n² = f(m_n/4)` and `f(m_n/4) ≥ n^{2d}`. |
| N-09 | 232 | S | The lower bound `u ≥ ak²` on the balls of a cluster needs no counting: the `k^d` centres are at distance at most `Ck` from `x`, so `u(x) ≥ k^d (Ck)^{2-d}`. |
| N-10 | 233 | C | The numbers `k_n = m_n/n²` must be integers, and the clusters must be disjoint: `m_n > 2m_{n-1}` is enough only for large `n`. "We assume `f(x) ≤ 4^{2-d}x²`" is no loss of generality: replace `f` by the minimum of the two functions. |
| N-11 | 233 | T | `w_n(0)` must be `ω_n(0)`. |
| N-12 | 233–234 | C | In the addendum the sets `A`, `B` must be closed. With upper functions instead of the function `u_E`, no statement quasi-everywhere is needed. |
