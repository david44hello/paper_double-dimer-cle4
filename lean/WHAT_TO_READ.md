# What to read

This folder proves in Lean 4 selected finite, algebraic and analytic steps of the paper *Double-Dimer Loops Break the
Smooth-Boundary Barrier From Jagged Hole-Free Shapes to the Sphere*. Each result is listed with its place in
the paper in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). The statements are in `DoubleDimerCLE4/Paper/Statements.lean`;
the definitions they use are in `DoubleDimerCLE4/Defs/Core.lean`.

## What is not formalized

Theorems 1–4, Lemma 3.3 itself (the convergence of the cut correlators), and the results behind them
(Proposition 2.1, Lemmas 2.2–2.3, Lemma 3.1, the asymptotics of Lemma 3.2, Propositions 3.4, 3.6 and 3.7,
Lemmas 3.5 and 3.8, and Lemmas 4.1–4.3 beyond the steps listed below) concern conformal loop ensembles, the
Gaussian free field, scaling limits of random curves and planar winding of lattice paths. Lean's library
(Mathlib) has no integrated framework for `CLE₄`, the Gaussian free field or double-dimer scaling limits, so
these results are not formalized. Kenyon's formula
`τ_δ(ρ) = det K_ρ / det(K ⊗ I₂)` for double-dimer loops, which the proof of Lemma 3.3 quotes, is not
formalized either; Lean proves the algebra that follows it.

## What is proved

Every one of the 28 declarations in `Paper/Statements.lean` is proved. Only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) are used. No result takes a cited theorem or a computer check
as a hypothesis.

- **Normalizations (§1.1).** `2λ = √(π/2)` for `λ = √(π/8)`, and `2 ∑_{j ≥ k} 2^{-j} = 2^{2-k}`.
- **Lemma 3.2.** With every coarse edge oriented east or north and
  `K(P,Q)(e) = P(head) − P(tail) + Q(left) − Q(right)`, the four Kasteleyn signs around every fine square
  have product `−1`.
- **Proof of Lemma 3.3.**
  - For `A ∈ SL₂(ℂ)` with `Tr A = 2`: `(A − I)² = 0`, `rank(A − I) ≤ 1`, and `A^{±1} = I ± u vᵗ` with
    `vᵗu = 0` and `‖u‖ = ‖v‖`, `‖u‖‖v‖ = ‖A − I‖` (Frobenius norm).
  - The twisted Kasteleyn matrix differs from `K ⊗ I₂` by a sum of rank-one terms, and Sylvester's identity
    gives `det K_ρ / det(K ⊗ I₂) = det(I + B)` for invertible `K`, with
    `B_{st} = (v_{j_s}ᵗ u_{j_t}) K⁻¹(b_s, e_t) σ_t K(e_t, b_t)`; entries of `B` on the same cut vanish.
  - `det(I + B)` is the sum of all principal minors; the order-`k` sum is `1/k!` times the sum over ordered
    `k`-tuples; Hadamard's bound `|det M| ≤ (c√k)^k` for a `k × k` matrix with entries at most `c`; the
    order-`k` principal minors of `B` have absolute sum at most `N^k/k! · (c√k)^k`, hence at most `(CC′√k)^k/k!` when
    `N ≤ C/ε` and `|B_{st}| ≤ C′ε`; this bound is summable in `k`; and uniform convergence of each order-`k`
    term under a summable bound gives uniform convergence of the sum over `k`.
  - The crossing directions: `σ_t K(e_t, b_t) n_{e_t} = −d` for primal columns and `= Jd` for face columns.
- **The remark after Proposition 3.4.** The matrices `I + (u, v)ᵗ(−v, u)` are exactly the complex `2 × 2`
  matrices with determinant `1` and trace `2`.
- **Appendix A.** Left-multiplying by the transpose of the face block kills the primal block and gives
  `4I − adjacency` on faces; the inverse column satisfies `Q_e(x) = g(x, left(e)) − g(x, right(e))` and the
  primal difference equation; for `1 ≤ k < N` the modes `sin(πkj/N) sinh(β_k l)/sinh(β_k N)` with
  `cosh β_k = 2 − cos(πk/N)` are discrete harmonic with the stated side values; a positive `β_k` exists and
  every positive solution satisfies `β_k ≍ k/N` with constants independent of `k` and `N`; each discrete sine
  coefficient is at most `2 sup|h|`; discrete sine inversion; and the resulting solution with given top-side
  interior data and zero data on the other three sides, corners included.
- **Proof of Lemma 4.1(1).** Averaging over independent fair signs, conditionally on the unsigned loops, `E[(c ∑ σ_γ x_γ)²] = c² ∑ x_γ²`.
- **Proof of Theorem 4(1).** Averaging over independent fair signs, conditionally on the unsigned loops,
  `E[h(a)h(b)h(c)h(d)] = N_{ab}N_{cd} + N_{ac}N_{bd} + N_{ad}N_{bc} − 2N_{abcd}`.
- **Proof of Lemma 4.2(3).** Flipping the signs of the small loops fixes the big-loop sum `T` and sends the
  full sum `H` to `2T − H`; and in any real inner product space, `⟨H, T_k⟩ = ⟨2T_k − H, T_k⟩`, `‖H‖ ≤ ‖G‖`
  and `T_k → G` give `‖H − T_k‖² = ‖H‖² − ‖T_k‖²` and `H = G`.

## What each result takes as given

Several statements are stated for abstract matrices, functions or inner product spaces; Lean proves that
their hypotheses imply the conclusion, and does not prove the hypotheses for the double-dimer model.

- `lemma_3_3_rank_one_sum`, `lemma_3_3_sylvester`: `K` is any square complex matrix (invertible for the
  ratio), the crossed positions are distinct, and each cut matrix is `I + u vᵗ` with `vᵗu = 0`.
- `lemma_3_3_sum_over_orders`: each order-`k` term converges uniformly on the parameter set and all terms are
  bounded by a summable sequence.
- `appA_inverse_column`: `(P, Q)` solves the Kasteleyn equation `K(P,Q) = 1_e` at every coarse edge around
  the bounded faces, `Q` vanishes outside them, and `g` is the face Green function (it solves the discrete
  equation on the bounded faces and vanishes outside).
- `appA_top_side_solution`: each `β_k` solves `cosh β_k = 2 − cos(πk/N)`.
- `lemma_4_1_sign_second_moment`, `thm_4_sign_fourth_moment`: the expectation over independent fair signs is
  the average over all sign vectors; the loop weights are arbitrary real numbers.
- `lemma_4_2_reflection`: `H`, `G` and `T_k` are vectors of a real inner product space (in the paper, random
  variables in `L²`).

## How the release was checked

See [README.md](README.md) for the commands. The library builds from an empty `.lake`; `PrintAxioms.lean`
prints the axioms of each result; `lake comparator` checks that the library proves exactly the statements of
`../comparator/Challenge.lean`; and the exported proofs were re-checked by independent kernels.
`FROZEN_STATEMENTS_SHA256SUMS` pins the definitions and the compared statements.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
