-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DoubleDimerCLE4.Defs.Core
import DoubleDimerCLE4.Proofs.Faces
import DoubleDimerCLE4.Proofs.Minors
import DoubleDimerCLE4.Proofs.Moments
import DoubleDimerCLE4.Proofs.Sine
import DoubleDimerCLE4.Proofs.Small
import DoubleDimerCLE4.Proofs.Unipotent
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The formalized claims of "Double-Dimer Loops Break the Smooth-Boundary Barrier From Jagged
Hole-Free Shapes to the Sphere"

One theorem per formalized claim, named by the paper's numbering. The paper's
Theorems 1-4 and its analytic lemmas concern conformal loop ensembles, the Gaussian free field
and scaling limits of random curves, which Lean's library does not have; they are not
formalized. Formalized here are the paper's own finite and algebraic steps: the normalizations
of §1.1, the Kasteleyn sign rule of Lemma 3.2, the algebra of the proof of Lemma 3.3 (unipotent
factorization, Sylvester reduction, vanishing of same-cut blocks, principal-minor expansion,
Hadamard bounds, summability, crossing directions), the parametrization of unipotent matrices in
the remark after Proposition 3.4, the discrete steps of Appendix A, and the sign flip and the
reflection identification in the proof of Lemma 4.2(3).
-/

@[expose] public section

namespace DoubleDimerCLE4

open Matrix
open scoped Kronecker

/-! ## §1.1 -/

/-- §1.1: `λ = √(π/8)` and `2λ = √(π/2)`. -/
theorem sec1_lambda : 2 * lambdaASW = Real.sqrt (Real.pi / 2) := by
  exact sec1_lambda_proved

/-- §1.1, proof that `(𝒞(X), ρ_X)` is Polish: twice the geometric tail, the bound used for
chains that terminate or collapse after level `k` and for chains born after level `k`:
`2 ∑_{j ≥ k} 2^{-j} = 2^{2-k}`. -/
theorem sec1_chain_tail (k : ℕ) :
    2 * ∑' j : ℕ, (2 : ℝ) ^ (-(((j + k : ℕ)) : ℤ)) = (2 : ℝ) ^ ((2 : ℤ) - k) := by
  exact sec1_chain_tail_proved k

/-! ## Lemma 3.2 -/

/-- Lemma 3.2: with `K(P,Q)(e) = P(head) - P(tail) + Q(left) - Q(right)` and
every coarse edge oriented east or north, around every fine square the four Kasteleyn signs
have product `-1`. (Stated for every fine square of the lattice.) -/
theorem lemma_3_2_kasteleyn_signs (x y : ℤ) :
    fineEdgeSign (x, y) (x + 1, y) * fineEdgeSign (x + 1, y) (x + 1, y + 1) *
      fineEdgeSign (x + 1, y + 1) (x, y + 1) * fineEdgeSign (x, y + 1) (x, y) = -1 := by
  exact lemma_3_2_kasteleyn_signs_proved x y

/-! ## Lemma 3.3 (proof) -/

/-- Lemma 3.3 (proof): for `A ∈ SL₂(ℂ)` with `Tr A = 2`, the matrix `A - I` has
square zero and rank at most one, and it factors as `u v^t` with `v^t u = 0`, so that
`A^{±1} = I ± u v^t`; splitting the singular value of `A - I` evenly gives `‖u‖ = ‖v‖` and
`‖u‖ ‖v‖ = ‖A - I‖` (Frobenius norm, equal to the singular value of the rank-one matrix). -/
theorem lemma_3_3_unipotent (A : Matrix (Fin 2) (Fin 2) ℂ) (hdet : A.det = 1)
    (htr : A.trace = 2) :
    (A - 1) ^ 2 = 0 ∧ (A - 1).rank ≤ 1 ∧
    ∃ u v : Fin 2 → ℂ, A = 1 + vecMulVec u v ∧ A⁻¹ = 1 - vecMulVec u v ∧ v ⬝ᵥ u = 0 ∧
      ∑ i, ‖u i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 ∧
      (∑ i, ‖u i‖ ^ 2) ^ 2 = ∑ i, ∑ j, ‖(A - 1) i j‖ ^ 2 := by
  exact lemma_3_3_unipotent_proved A hdet htr

/-- Lemma 3.3 (proof): the twisted Kasteleyn matrix differs from `K ⊗ I₂` by the
sum of rank-one terms `E_{e_s, b_s} ⊗ (σ_s K(e_s, b_s) u_{j_s} v_{j_s}^t)`. -/
theorem lemma_3_3_rank_one_sum {ι σ J : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (K : Matrix ι ι ℂ) (pos : σ → ι × ι) (hpos : Function.Injective pos) (cut : σ → J)
    (sgn : σ → ℤˣ) (A : J → Matrix (Fin 2) (Fin 2) ℂ) (u v : J → Fin 2 → ℂ)
    (hA : ∀ j, A j = 1 + vecMulVec (u j) (v j)) (hvu : ∀ j, v j ⬝ᵥ u j = 0) :
    twistedKasteleyn K pos cut sgn A - K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ∑ s, (Matrix.single (pos s).1 (pos s).2 (1 : ℂ)) ⊗ₖ
        (((((sgn s : ℤˣ) : ℤ) : ℂ) * K (pos s).1 (pos s).2) • vecMulVec (u (cut s)) (v (cut s))) := by
  exact lemma_3_3_rank_one_sum_proved K pos hpos cut sgn A u v hA hvu

/-- Lemma 3.3 (proof): Sylvester's determinant identity turns the ratio
`det K_ρ / det (K ⊗ I₂)` into `det (I + B)` with
`B_{st} = (v_{j_s}^t u_{j_t}) K^{-1}(b_s, e_t) σ_t K(e_t, b_t)`. -/
theorem lemma_3_3_sylvester {ι σ J : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] (K : Matrix ι ι ℂ) (hK : K.det ≠ 0) (pos : σ → ι × ι)
    (hpos : Function.Injective pos) (cut : σ → J) (sgn : σ → ℤˣ)
    (A : J → Matrix (Fin 2) (Fin 2) ℂ) (u v : J → Fin 2 → ℂ)
    (hA : ∀ j, A j = 1 + vecMulVec (u j) (v j)) (hvu : ∀ j, v j ⬝ᵥ u j = 0) :
    (K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 ∧
      (twistedKasteleyn K pos cut sgn A).det / (K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
        (1 + crossingMatrix K pos cut sgn u v).det := by
  exact lemma_3_3_sylvester_proved K hK pos hpos cut sgn A u v hA hvu

/-- Lemma 3.3 (proof): whenever `j_s = j_t`, the scalar `v_{j_s}^t u_{j_t}`
vanishes, so every same-cut entry of `B` is zero. -/
theorem lemma_3_3_same_cut {ι σ J : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℂ)
    (pos : σ → ι × ι) (cut : σ → J) (sgn : σ → ℤˣ) (u v : J → Fin 2 → ℂ)
    (hvu : ∀ j, v j ⬝ᵥ u j = 0) (s t : σ) (h : cut s = cut t) :
    crossingMatrix K pos cut sgn u v s t = 0 := by
  exact lemma_3_3_same_cut_proved K pos cut sgn u v hvu s t h

/-- Lemma 3.3 (proof): `det (I + B)` is the sum over `k` of the sums of all
order-`k` principal minors of `B`. -/
theorem lemma_3_3_minor_expansion {σ : Type*} [Fintype σ] [DecidableEq σ] (B : Matrix σ σ ℂ) :
    (1 + B).det = ∑ k ∈ Finset.range (Fintype.card σ + 1),
      ∑ S ∈ (Finset.univ : Finset σ).powersetCard k,
        (B.submatrix (Subtype.val : S → σ) (Subtype.val : S → σ)).det := by
  exact lemma_3_3_minor_expansion_proved B

/-- Lemma 3.3 (proof), Hadamard's inequality as used: a `k × k` complex matrix
whose entries have modulus at most `c` has determinant of modulus at most `(c √k)^k`. -/
theorem lemma_3_3_hadamard {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ) (c : ℝ)
    (hM : ∀ i j, ‖M i j‖ ≤ c) :
    ‖M.det‖ ≤ (c * Real.sqrt (Fintype.card κ)) ^ Fintype.card κ := by
  exact lemma_3_3_hadamard_proved M c hM

/-- Lemma 3.3 (proof): if `B` has `N = card σ` rows and entries of modulus at
most `c`, the sum of the absolute values of all order-`k` principal minors is at most
`N^k / k! · (c √k)^k` (the paper has `N ≤ C/ε` and `c = C' ε`). -/
theorem lemma_3_3_minor_sum {σ : Type*} [Fintype σ] [DecidableEq σ] (B : Matrix σ σ ℂ) (c : ℝ)
    (hB : ∀ s t, ‖B s t‖ ≤ c) (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset σ).powersetCard k,
        ‖(B.submatrix (Subtype.val : S → σ) (Subtype.val : S → σ)).det‖ ≤
      (Fintype.card σ : ℝ) ^ k / k.factorial * (c * Real.sqrt k) ^ k := by
  exact lemma_3_3_minor_sum_proved B c hB k

/-- Lemma 3.3 (proof): with at most `C/ε` crossed positions and entries
`|B_{st}| ≤ C' ε`, the order-`k` principal minors have absolute sum at most `(C C' √k)^k / k!`,
uniformly in `ε`. -/
theorem lemma_3_3_uniform_majorant {σ : Type*} [Fintype σ] [DecidableEq σ] (B : Matrix σ σ ℂ)
    (ε C C' : ℝ) (hε : 0 < ε) (hC' : 0 ≤ C') (hcard : (Fintype.card σ : ℝ) ≤ C / ε)
    (hB : ∀ s t, ‖B s t‖ ≤ C' * ε) (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset σ).powersetCard k,
        ‖(B.submatrix (Subtype.val : S → σ) (Subtype.val : S → σ)).det‖ ≤
      (C * C' * Real.sqrt k) ^ k / k.factorial := by
  exact lemma_3_3_uniform_majorant_proved B ε C C' hε hC' hcard hB k

/-- Lemma 3.3 (proof): the order-`k` sum of principal minors is `1/k!` times the sum
over all ordered `k`-tuples of positions, since repeated rows vanish automatically. -/
theorem lemma_3_3_ordered_tuples {σ : Type*} [Fintype σ] [DecidableEq σ] (B : Matrix σ σ ℂ)
    (k : ℕ) :
    (k.factorial : ℂ) * ∑ S ∈ (Finset.univ : Finset σ).powersetCard k,
        (B.submatrix (Subtype.val : S → σ) (Subtype.val : S → σ)).det =
      ∑ f : Fin k → σ, (B.submatrix f f).det := by
  exact lemma_3_3_ordered_tuples_proved B k

/-- Lemma 3.3 (proof): the bound `(C/ε)^k / k! · (C' ε √k)^k = (C C' √k)^k / k!`
is summable in `k`, uniformly in `ε`. -/
theorem lemma_3_3_summable (a : ℝ) (ha : 0 ≤ a) :
    Summable (fun k : ℕ => (a * Real.sqrt k) ^ k / k.factorial) := by
  exact lemma_3_3_summable_proved a ha

open Classical in
/-- Lemma 3.3 (proof), primal column: a dual run in unit lattice direction `d`
crosses the fine edge from the midpoint `y_e` of a coarse edge with direction `t_e` (east or
north) to its primal endpoint `b = y_e + o` (`o = ± t_e`, perpendicular to `d`). With
`K(e, b) = +1` at the head and `-1` at the tail, and `σ = +1` when `b` lies to the left of the
run, `σ K(e, b) = det(d, t_e)` and `σ K(e, b) n_e = -d`. -/
theorem lemma_3_3_crossing_primal (d t o : ℂ)
    (hd : d = 1 ∨ d = Complex.I ∨ d = -1 ∨ d = -Complex.I) (ht : t = 1 ∨ t = Complex.I)
    (ho : o = t ∨ o = -t) (hperp : o = Complex.I * d ∨ o = -(Complex.I * d)) :
    (if o = Complex.I * d then (1 : ℝ) else -1) * (if o = t then (1 : ℝ) else -1) = det2 d t ∧
      (((if o = Complex.I * d then (1 : ℝ) else -1) * (if o = t then (1 : ℝ) else -1) : ℝ) : ℂ) *
        (Complex.I * t) = -d := by
  exact lemma_3_3_crossing_primal_proved d t o hd ht ho hperp

open Classical in
/-- Lemma 3.3 (proof), face column: as above for the fine edge from `y_e` to a
face `b = y_e + o` (`o = ± n_e`, `n_e = i t_e`), with `K(e, b) = +1` at the left face and `-1`
at the right face: `σ K(e, b) = det(d, n_e)` and `σ K(e, b) n_e = J d = i d`. -/
theorem lemma_3_3_crossing_face (d t o : ℂ)
    (hd : d = 1 ∨ d = Complex.I ∨ d = -1 ∨ d = -Complex.I) (ht : t = 1 ∨ t = Complex.I)
    (ho : o = Complex.I * t ∨ o = -(Complex.I * t))
    (hperp : o = Complex.I * d ∨ o = -(Complex.I * d)) :
    (if o = Complex.I * d then (1 : ℝ) else -1) * (if o = Complex.I * t then (1 : ℝ) else -1) =
        det2 d (Complex.I * t) ∧
      (((if o = Complex.I * d then (1 : ℝ) else -1) *
          (if o = Complex.I * t then (1 : ℝ) else -1) : ℝ) : ℂ) * (Complex.I * t) =
        Complex.I * d := by
  exact lemma_3_3_crossing_face_proved d t o hd ht ho hperp

/-- Lemma 3.3 (proof), the last step: if each order-`k` term converges uniformly on a parameter
set `S` and all terms are bounded by a summable majorant `M_k` (the Hadamard bound), then the sums
over `k` converge uniformly on `S`. -/
theorem lemma_3_3_sum_over_orders {P : Type*} (S : Set P) (F : ℕ → ℕ → P → ℂ) (f : ℕ → P → ℂ)
    (M : ℕ → ℝ) (hM : Summable M) (hbound : ∀ n k, ∀ ρ ∈ S, ‖F n k ρ‖ ≤ M k)
    (hconv : ∀ k, TendstoUniformlyOn (fun n => F n k) (f k) Filter.atTop S) :
    TendstoUniformlyOn (fun n ρ => ∑' k, F n k ρ) (fun ρ => ∑' k, f k ρ) Filter.atTop S := by
  exact lemma_3_3_sum_over_orders_proved S F f M hM hbound hconv

/-! ## The remark after Proposition 3.4 -/

/-- The remark after Proposition 3.4: the parameters `A = I + (u, v)^t (-v, u)` cover every
complex unipotent `2 × 2` matrix, i.e. exactly the matrices with `det A = 1` and `Tr A = 2`. -/
theorem prop_3_4_unipotent_parametrization (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (A.det = 1 ∧ A.trace = 2) ↔ ∃ p q : ℂ, A = 1 + vecMulVec ![p, q] ![-q, p] := by
  exact prop_3_4_unipotent_parametrization_proved A

/-! ## Appendix A -/

/-- Appendix A: left-multiplying the Kasteleyn equation by the transpose of the
face block telescopes around each coarse square: it kills the primal block (gradients have zero
circulation) and turns the face block into `4I - adjacency` on faces. -/
theorem appA_face_elimination (P Q : ℤ × ℤ → ℝ) (f : ℤ × ℤ) (hf : IsFace f) :
    ((aroundFace f).map fun m => (kastEntry m f : ℝ) * (P (m + tDir m) - P (m - tDir m))).sum = 0 ∧
      ((aroundFace f).map fun m => (kastEntry m f : ℝ) * (Q (m + nDir m) - Q (m - nDir m))).sum =
        4 * Q f - (Q (f + (2, 0)) + Q (f - (2, 0)) + Q (f + (0, 2)) + Q (f - (0, 2))) := by
  exact appA_face_elimination_proved P Q f hf

/-- Appendix A: the inverse column `(P_e, Q_e)` at a coarse edge `e` (black
midpoint `e`) solves `K(P,Q) = 1_e` at every coarse edge around the bounded faces `F`, with `Q`
zero at the exterior. Then `Q_e(x) = g(x, left(e)) - g(x, right(e))` for the face Green function
`g` (the inverse of `4I - adjacency` on `F`, zero at the ghost neighbors outside), and
`P_e(head(d)) - P_e(tail(d)) = 1_{d=e} - Q_e(left(d)) + Q_e(right(d))` along every such edge `d`. -/
theorem appA_inverse_column (F : Finset (ℤ × ℤ)) (hF : ∀ f ∈ F, IsFace f) (e : ℤ × ℤ)
    (he : IsMid e) (P Q : ℤ × ℤ → ℝ) (hQ : ∀ x, x ∉ F → Q x = 0)
    (hK : ∀ d, IsMid d → (∃ f ∈ F, d ∈ aroundFace f) →
      P (d + tDir d) - P (d - tDir d) + Q (d + nDir d) - Q (d - nDir d) =
        if d = e then 1 else 0)
    (g : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hg : ∀ y ∈ F, ∀ x ∈ F,
      4 * g x y - (g (x + (2, 0)) y + g (x - (2, 0)) y + g (x + (0, 2)) y + g (x - (0, 2)) y) =
        if x = y then 1 else 0)
    (hg0 : ∀ x y, (x ∉ F ∨ y ∉ F) → g x y = 0) :
    (∀ x ∈ F, Q x = g x (e + nDir e) - g x (e - nDir e)) ∧
      ∀ d, IsMid d → (∃ f ∈ F, d ∈ aroundFace f) →
        P (d + tDir d) - P (d - tDir d) =
          (if d = e then 1 else 0) - Q (d + nDir d) + Q (d - nDir d) := by
  exact appA_inverse_column_proved F hF e he P Q hQ hK g hg hg0

/-- Appendix A: for `1 ≤ k < N` and `cosh β = 2 - cos(π k / N)`, the mode
`sin(π k j / N) sinh(β l) / sinh(β N)` is discrete harmonic at every grid point, vanishes on the
left, right and bottom sides, and equals `sin(π k j / N)` on the top side. -/
theorem appA_sine_mode (N k : ℕ) (β : ℝ) (hk1 : 1 ≤ k) (hkN : k < N)
    (hβ : Real.cosh β = 2 - Real.cos (Real.pi * k / N)) :
    (∀ j l : ℤ, DiscreteHarmonicAt (sineMode N k β) j l) ∧ (∀ l, sineMode N k β 0 l = 0) ∧
      (∀ l, sineMode N k β N l = 0) ∧ (∀ j, sineMode N k β j 0 = 0) ∧
      ∀ j, sineMode N k β j N = Real.sin (Real.pi * k * j / N) := by
  exact appA_sine_mode_proved N k β hk1 hkN hβ

/-- Appendix A: for `1 ≤ k < N` the equation `cosh β = 2 - cos(π k / N)` has a
positive solution, and every positive solution satisfies `β_k ≍ k / N` with constants
independent of `k` and `N`. -/
theorem appA_beta (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k < N) :
    (∃ β : ℝ, 0 < β ∧ Real.cosh β = 2 - Real.cos (Real.pi * k / N)) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N' k' : ℕ, 1 ≤ k' → k' < N' → ∀ β : ℝ, 0 < β →
        Real.cosh β = 2 - Real.cos (Real.pi * k' / N') →
          c * ((k' : ℝ) / N') ≤ β ∧ β ≤ C * ((k' : ℝ) / N') := by
  exact appA_beta_proved N k hk1 hkN

/-- Appendix A: each discrete sine coefficient of side data bounded by `M` has
modulus at most `2 M`. -/
theorem appA_sine_coeff_bound (N : ℕ) (φ : ℤ → ℝ) (M : ℝ)
    (hφ : ∀ j : ℕ, 0 < j → j < N → |φ j| ≤ M) (hM : 0 ≤ M) (k : ℕ) :
    |sineCoeff N φ k| ≤ 2 * M := by
  exact appA_sine_coeff_bound_proved N φ M hφ hM k

/-- Appendix A: side data at `j = 1, …, N - 1` expands in discrete sines with the
coefficients `sineCoeff`. -/
theorem appA_sine_inversion (N : ℕ) (φ : ℤ → ℝ) (j : ℕ) (hj0 : 0 < j) (hjN : j < N) :
    φ j = ∑ k ∈ Finset.Ioo 0 N, sineCoeff N φ k * Real.sin (Real.pi * k * j / N) := by
  exact appA_sine_inversion_proved N φ j hj0 hjN

/-- Appendix A: summing the modes against the sine coefficients gives a function that is
discrete harmonic at every grid point, takes the given values at the top-side interior points,
and vanishes on the other three sides (corners included). No uniqueness is claimed here. -/
theorem appA_top_side_solution (N : ℕ) (φ : ℤ → ℝ) (β : ℕ → ℝ)
    (hβ : ∀ k : ℕ, 1 ≤ k → k < N → Real.cosh (β k) = 2 - Real.cos (Real.pi * k / N)) :
    (∀ j l : ℤ, DiscreteHarmonicAt
        (fun j l => ∑ k ∈ Finset.Ioo 0 N, sineCoeff N φ k * sineMode N k (β k) j l) j l) ∧
      (∀ l : ℤ, ∑ k ∈ Finset.Ioo 0 N, sineCoeff N φ k * sineMode N k (β k) 0 l = 0) ∧
      (∀ l : ℤ, ∑ k ∈ Finset.Ioo 0 N, sineCoeff N φ k * sineMode N k (β k) N l = 0) ∧
      (∀ j : ℤ, ∑ k ∈ Finset.Ioo 0 N, sineCoeff N φ k * sineMode N k (β k) j 0 = 0) ∧
      ∀ j : ℕ, 0 < j → j < N →
        ∑ k ∈ Finset.Ioo 0 N, sineCoeff N φ k * sineMode N k (β k) j N = φ j := by
  exact appA_top_side_solution_proved N φ β hβ

/-! ## Fair signs: Lemma 4.1(1) and Theorem 4(1) (proofs) -/

/-- Lemma 4.1(1) (proof): for a finite collection of loops with independent fair signs
`σ_γ ∈ {±1}` (the average over all sign vectors), orthogonality gives
`E[(c ∑ σ_γ x_γ)^2] = c^2 ∑ x_γ^2` (with `c = 2λ` and `x_γ = I_γ(φ)` in the paper). -/
theorem lemma_4_1_sign_second_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (x : ι → ℝ) :
    ∑ s : ι → ℤˣ, (c * ∑ γ, (((s γ : ℤˣ) : ℤ) : ℝ) * x γ) ^ 2 =
      2 ^ Fintype.card ι * (c ^ 2 * ∑ γ, x γ ^ 2) := by
  exact lemma_4_1_sign_second_moment_proved c x

/-- Theorem 4(1) (proof): averaging over independent fair signs, with
`h(z) = ∑ σ_γ e_γ(z)` (`e_γ(z) = 1` when loop `γ` encloses the face of `z`, so that
`N_{zw} = ∑ e_γ(z) e_γ(w)`), gives
`E[h(a) h(b) h(c) h(d)] = N_{ab} N_{cd} + N_{ac} N_{bd} + N_{ad} N_{bc} - 2 N_{abcd}`
(stated for arbitrary real weights). -/
theorem thm_4_sign_fourth_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c d : ι → ℝ) :
    ∑ s : ι → ℤˣ, (∑ γ, (((s γ : ℤˣ) : ℤ) : ℝ) * a γ) * (∑ γ, (((s γ : ℤˣ) : ℤ) : ℝ) * b γ) *
        (∑ γ, (((s γ : ℤˣ) : ℤ) : ℝ) * c γ) * (∑ γ, (((s γ : ℤˣ) : ℤ) : ℝ) * d γ) =
      2 ^ Fintype.card ι *
        ((∑ γ, a γ * b γ) * (∑ γ, c γ * d γ) + (∑ γ, a γ * c γ) * (∑ γ, b γ * d γ) +
          (∑ γ, a γ * d γ) * (∑ γ, b γ * c γ) - 2 * ∑ γ, a γ * b γ * c γ * d γ) := by
  exact thm_4_sign_fourth_moment_proved a b c d

/-! ## Lemma 4.2 (proof of part 3) -/

/-- Lemma 4.2(3): flipping the signs `σ_γ ↦ -σ_γ` of all loops that are not
big (diameter `≤ a_k`) is an involution; it fixes the big-loop sum `T = ∑_{big} σ_γ I_γ` and sends
the full sum `H = ∑ σ_γ I_γ` to `2T - H`. -/
theorem lemma_4_2_flip {ι : Type*} (L : Finset ι) (big : ι → Prop) [DecidablePred big]
    (σ w : ι → ℝ) :
    let flip : (ι → ℝ) → ι → ℝ := fun τ γ => if big γ then τ γ else -τ γ
    flip (flip σ) = σ ∧
      ∑ γ ∈ L.filter big, flip σ γ * w γ = ∑ γ ∈ L.filter big, σ γ * w γ ∧
      ∑ γ ∈ L, flip σ γ * w γ = 2 * ∑ γ ∈ L.filter big, σ γ * w γ - ∑ γ ∈ L, σ γ * w γ := by
  exact lemma_4_2_flip_proved L big σ w

/-- Lemma 4.2(3), the reflection identification in `L²` (any real inner
product space): if `⟨H, T_k⟩ = ⟨2T_k - H, T_k⟩` for every `k`, `‖H‖ ≤ ‖G‖` and `T_k → G`, then
`‖H - T_k‖² = ‖H‖² - ‖T_k‖²` for every `k`, and `H = G`. -/
theorem lemma_4_2_reflection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H G : E) (T : ℕ → E) (hT : Filter.Tendsto T Filter.atTop (nhds G))
    (hrefl : ∀ k, inner ℝ H (T k) = inner ℝ ((2 : ℝ) • T k - H) (T k)) (hH : ‖H‖ ≤ ‖G‖) :
    (∀ k, ‖H - T k‖ ^ 2 = ‖H‖ ^ 2 - ‖T k‖ ^ 2) ∧ H = G := by
  exact lemma_4_2_reflection_proved H G T hT hrefl hH

end DoubleDimerCLE4
