-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DoubleDimerCLE4.Defs.Core
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Proofs of the unipotent-twist rows of Lemma 3.3 and the remark after Proposition 3.4

Rows: `lemma_3_3_unipotent`, `prop_3_4_unipotent_parametrization`, `lemma_3_3_same_cut`,
`lemma_3_3_rank_one_sum`, `lemma_3_3_sylvester`.
-/

@[expose] public section

namespace DoubleDimerCLE4
open Matrix
open scoped Kronecker

/-! ## Helpers: rank-one nilpotent matrices -/

theorem aux_vecMulVec_sq_zero {n : Type*} [Fintype n] (u v : n → ℂ) (h : v ⬝ᵥ u = 0) :
    vecMulVec u v * vecMulVec u v = 0 := by
  rw [vecMulVec_mul_vecMulVec, h, zero_smul]
  ext i j
  simp [vecMulVec_apply]

theorem aux_inv_one_add {n : Type*} [Fintype n] [DecidableEq n] (u v : n → ℂ)
    (h : v ⬝ᵥ u = 0) : (1 + vecMulVec u v)⁻¹ = 1 - vecMulVec u v := by
  apply Matrix.inv_eq_right_inv
  rw [add_mul, one_mul, mul_sub, mul_one, aux_vecMulVec_sq_zero u v h, sub_zero,
    sub_add_cancel]

theorem aux_zpow_unit {n : Type*} [Fintype n] [DecidableEq n] (u v : n → ℂ)
    (h : v ⬝ᵥ u = 0) (s : ℤˣ) :
    (1 + vecMulVec u v) ^ ((s : ℤˣ) : ℤ) = 1 + (((s : ℤ) : ℂ)) • vecMulVec u v := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · simp [_root_.zpow_neg_one, aux_inv_one_add u v h, sub_eq_add_neg]

/-- A `2 × 2` complex matrix with `det = 1` and `Tr = 2` has `A - 1` of the form `u₀ v₀ᵗ`. -/
theorem aux_rank_one_factor (A : Matrix (Fin 2) (Fin 2) ℂ) (hdet : A.det = 1)
    (htr : A.trace = 2) : ∃ u0 v0 : Fin 2 → ℂ, A - 1 = vecMulVec u0 v0 := by
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  by_cases hb : A 0 1 = 0
  · have hsq : (A 0 0 - 1) ^ 2 = 0 := by
      linear_combination (-1 : ℂ) * hdet + A 0 0 * htr - A 1 0 * hb
    have ha : A 0 0 = 1 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
      linear_combination this
    refine ⟨![0, 1], ![A 1 0, 0], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, ha, hb]
    linear_combination htr - ha
  · refine ⟨![1, -(A 0 0 - 1) / A 0 1], ![A 0 0 - 1, A 0 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]
    · field_simp
      linear_combination (-1 : ℂ) * hdet + A 0 0 * htr
    · field_simp
      linear_combination htr

/-- Rescale a rank-one factorization `u₀ v₀ᵗ` so that `‖u‖ = ‖v‖` and `‖u‖ ‖v‖` is the
Frobenius norm of `u₀ v₀ᵗ`. -/
theorem aux_balance {n : Type*} [Fintype n] (u0 v0 : n → ℂ) :
    ∃ u v : n → ℂ, vecMulVec u v = vecMulVec u0 v0 ∧ ∑ i, ‖u i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 ∧
      (∑ i, ‖u i‖ ^ 2) ^ 2 = ∑ i, ∑ j, ‖vecMulVec u0 v0 i j‖ ^ 2 := by
  set a := ∑ i, ‖u0 i‖ ^ 2 with ha
  set b := ∑ i, ‖v0 i‖ ^ 2 with hb
  have hrhs : ∑ i, ∑ j, ‖vecMulVec u0 v0 i j‖ ^ 2 = a * b := by
    simp only [vecMulVec_apply, norm_mul, mul_pow, ha, hb, Finset.sum_mul_sum]
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => by positivity
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ => by positivity
  rcases ha0.eq_or_lt with ha' | ha'
  · have hu : u0 = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 ha'.symm i
        (Finset.mem_univ i)
      simpa using this
    refine ⟨0, 0, ?_, by simp, ?_⟩
    · subst hu
      ext i j
      simp [vecMulVec_apply]
    · rw [hrhs, ← ha']
      simp
  rcases hb0.eq_or_lt with hb' | hb'
  · have hv : v0 = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 hb'.symm i
        (Finset.mem_univ i)
      simpa using this
    refine ⟨0, 0, ?_, by simp, ?_⟩
    · subst hv
      ext i j
      simp [vecMulVec_apply]
    · rw [hrhs, ← hb']
      simp
  set t : ℝ := Real.sqrt (Real.sqrt (b / a)) with htdef
  have ht : 0 < t := Real.sqrt_pos.2 (Real.sqrt_pos.2 (div_pos hb' ha'))
  have ht2 : t ^ 2 = Real.sqrt (b / a) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht4 : (t ^ 2) ^ 2 = b / a := by
    rw [ht2]
    exact Real.sq_sqrt (div_nonneg hb0 ha0)
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hnu : ∑ i, ‖(t : ℂ) * u0 i‖ ^ 2 = t ^ 2 * a := by
    simp only [norm_mul, mul_pow, ← Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, ha]
  have hnv : ∑ i, ‖(t : ℂ)⁻¹ * v0 i‖ ^ 2 = b / t ^ 2 := by
    simp only [norm_mul, mul_pow, ← Finset.mul_sum, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht, hb, inv_pow]
    field_simp
  refine ⟨fun i => (t : ℂ) * u0 i, fun i => (t : ℂ)⁻¹ * v0 i, ?_, ?_, ?_⟩
  · ext i j
    simp only [vecMulVec_apply]
    field_simp
  · rw [hnu, hnv, eq_div_iff (by positivity)]
    calc t ^ 2 * a * t ^ 2 = (t ^ 2) ^ 2 * a := by ring
      _ = b := by rw [ht4]; field_simp
  · rw [hnu, hrhs, mul_pow, ht4]
    field_simp

/-! ## Lemma 3.3 (proof): the unipotent factorization -/

theorem lemma_3_3_unipotent_proved (A : Matrix (Fin 2) (Fin 2) ℂ) (hdet : A.det = 1)
    (htr : A.trace = 2) :
    (A - 1) ^ 2 = 0 ∧ (A - 1).rank ≤ 1 ∧
    ∃ u v : Fin 2 → ℂ, A = 1 + vecMulVec u v ∧ A⁻¹ = 1 - vecMulVec u v ∧ v ⬝ᵥ u = 0 ∧
      ∑ i, ‖u i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 ∧
      (∑ i, ‖u i‖ ^ 2) ^ 2 = ∑ i, ∑ j, ‖(A - 1) i j‖ ^ 2 := by
  obtain ⟨u0, v0, h0⟩ := aux_rank_one_factor A hdet htr
  obtain ⟨u, v, huv, hbal, hsing⟩ := aux_balance u0 v0
  have hN : A - 1 = vecMulVec u v := h0.trans huv.symm
  have hvu : v ⬝ᵥ u = 0 := by
    have htr0 : trace (A - 1) = 0 := by
      rw [trace_sub, htr, trace_one]
      simp
    rw [hN, trace_vecMulVec, dotProduct_comm] at htr0
    exact htr0
  have hA : A = 1 + vecMulVec u v := by
    rw [← hN]
    abel
  refine ⟨?_, ?_, u, v, hA, ?_, hvu, hbal, ?_⟩
  · rw [hN, sq, aux_vecMulVec_sq_zero u v hvu]
  · rw [hN]
    exact rank_vecMulVec_le u v
  · rw [hA]
    exact aux_inv_one_add u v hvu
  · rw [hsing, h0]

/-! ## The remark after Proposition 3.4: the parametrization of unipotent matrices -/

theorem prop_3_4_unipotent_parametrization_proved (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (A.det = 1 ∧ A.trace = 2) ↔ ∃ p q : ℂ, A = 1 + vecMulVec ![p, q] ![-q, p] := by
  constructor
  · rintro ⟨hdet, htr⟩
    rw [Matrix.det_fin_two] at hdet
    rw [Matrix.trace_fin_two] at htr
    by_cases hb : A 0 1 = 0
    · have hsq : (A 0 0 - 1) ^ 2 = 0 := by
        linear_combination (-1 : ℂ) * hdet + A 0 0 * htr - A 1 0 * hb
      have ha : A 0 0 = 1 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
        linear_combination this
      obtain ⟨q, hq⟩ := IsAlgClosed.isSquare (-A 1 0)
      refine ⟨0, q, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb]
      · linear_combination -hq
      · linear_combination htr - ha
    · obtain ⟨p, hp⟩ := IsAlgClosed.isSquare (A 0 1)
      have hp0 : p ≠ 0 := by
        rintro rfl
        exact hb (by simpa using hp)
      refine ⟨p, -(A 0 0 - 1) / p, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · field_simp
        ring
      · exact hp
      · field_simp
        linear_combination (-1 : ℂ) * hdet + A 0 0 * htr - A 1 0 * hp
      · field_simp
        linear_combination htr
  · rintro ⟨p, q, rfl⟩
    constructor
    · rw [Matrix.det_fin_two]
      simp
      ring
    · rw [Matrix.trace_fin_two]
      simp
      ring

/-! ## Lemma 3.3 (proof): same-cut entries of `B` vanish -/

theorem lemma_3_3_same_cut_proved {ι σ J : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ)
    (pos : σ → ι × ι) (cut : σ → J) (sgn : σ → ℤˣ) (u v : J → Fin 2 → ℂ)
    (hvu : ∀ j, v j ⬝ᵥ u j = 0) (s t : σ) (h : cut s = cut t) :
    crossingMatrix K pos cut sgn u v s t = 0 := by
  simp only [crossingMatrix, h, hvu, zero_mul]

/-! ## Lemma 3.3 (proof): the twisted matrix is `K ⊗ I` plus rank-one terms -/

theorem lemma_3_3_rank_one_sum_proved {ι σ J : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (K : Matrix ι ι ℂ) (pos : σ → ι × ι) (hpos : Function.Injective pos) (cut : σ → J)
    (sgn : σ → ℤˣ) (A : J → Matrix (Fin 2) (Fin 2) ℂ) (u v : J → Fin 2 → ℂ)
    (hA : ∀ j, A j = 1 + vecMulVec (u j) (v j)) (hvu : ∀ j, v j ⬝ᵥ u j = 0) :
    twistedKasteleyn K pos cut sgn A - K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ∑ s, (Matrix.single (pos s).1 (pos s).2 (1 : ℂ)) ⊗ₖ
        (((((sgn s : ℤˣ) : ℤ) : ℂ) * K (pos s).1 (pos s).2) • vecMulVec (u (cut s)) (v (cut s))) := by
  ext ⟨e, a⟩ ⟨b, a'⟩
  rw [Matrix.sub_apply, Matrix.sum_apply]
  simp only [kroneckerMap_apply, single_apply]
  unfold twistedKasteleyn
  by_cases h : ∃ s, pos s = (e, b)
  · rw [dite_eq_left h]
    have hs0 := h.choose_spec
    generalize h.choose = s0 at hs0 ⊢
    rw [Finset.sum_eq_single s0]
    · rw [hs0, hA, aux_zpow_unit _ _ (hvu _)]
      simp [Matrix.add_apply, Matrix.smul_apply]
      ring
    · intro s _ hs
      have hne : ¬((pos s).1 = e ∧ (pos s).2 = b) := by
        rintro ⟨h1, h2⟩
        exact hs (hpos (by rw [hs0]; exact Prod.ext h1 h2))
      rw [ite_eq_right hne, zero_mul]
    · intro hs
      exact absurd (Finset.mem_univ s0) hs
  · rw [dite_eq_right h, sub_self]
    refine (Finset.sum_eq_zero fun s _ => ?_).symm
    have hne : ¬((pos s).1 = e ∧ (pos s).2 = b) := fun hh => h ⟨s, Prod.ext hh.1 hh.2⟩
    rw [ite_eq_right hne, zero_mul]

/-! ## Lemma 3.3 (proof): Sylvester's determinant identity -/

theorem lemma_3_3_sylvester_proved {ι σ J : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] (K : Matrix ι ι ℂ) (hK : K.det ≠ 0) (pos : σ → ι × ι)
    (hpos : Function.Injective pos) (cut : σ → J) (sgn : σ → ℤˣ)
    (A : J → Matrix (Fin 2) (Fin 2) ℂ) (u v : J → Fin 2 → ℂ)
    (hA : ∀ j, A j = 1 + vecMulVec (u j) (v j)) (hvu : ∀ j, v j ⬝ᵥ u j = 0) :
    (K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 ∧
      (twistedKasteleyn K pos cut sgn A).det / (K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
        (1 + crossingMatrix K pos cut sgn u v).det := by
  have hKK : (K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = K.det ^ 2 := by
    rw [det_kronecker, det_one, one_pow, mul_one, Fintype.card_fin]
  have hne : (K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 := by
    rw [hKK]
    exact pow_ne_zero _ hK
  refine ⟨hne, ?_⟩
  let c : σ → ℂ := fun s => (((sgn s : ℤˣ) : ℤ) : ℂ) * K (pos s).1 (pos s).2
  let U : Matrix (ι × Fin 2) σ ℂ :=
    Matrix.of fun p s => if (pos s).1 = p.1 then c s * u (cut s) p.2 else 0
  let V : Matrix σ (ι × Fin 2) ℂ :=
    Matrix.of fun s q => if (pos s).2 = q.1 then v (cut s) q.2 else 0
  have hUV : twistedKasteleyn K pos cut sgn A = K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + U * V := by
    rw [← sub_eq_iff_eq_add', lemma_3_3_rank_one_sum_proved K pos hpos cut sgn A u v hA hvu]
    ext ⟨e, a⟩ ⟨b, a'⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, Matrix.mul_apply, U, V,
      Matrix.of_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, c]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : (pos s).1 = e
    · by_cases h2 : (pos s).2 = b
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]
        ring
      · rw [ite_eq_right fun hh => h2 hh.2, ite_eq_right h2]
        ring
    · rw [ite_eq_right fun hh => h1 hh.1, ite_eq_right h1]
      ring
  have hunit : IsUnit (K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).det := isUnit_iff_ne_zero.mpr hne
  rw [hUV, det_add_mul U V hunit, mul_div_cancel_left₀ _ hne]
  congr 2
  rw [inv_kronecker, inv_one]
  ext s t
  simp only [Matrix.mul_apply, U, V, Matrix.of_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    one_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, mul_one]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  simp only [crossingMatrix, dotProduct, Fin.sum_univ_two, c]
  ring

end DoubleDimerCLE4
