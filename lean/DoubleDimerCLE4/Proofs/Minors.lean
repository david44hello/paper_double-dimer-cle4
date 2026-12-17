-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DoubleDimerCLE4.Defs.Core
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Principal minors in the determinant expansion

The finite sums are indexed by subsets or, equivalently, by ordered tuples.
The Gram matrix gives a dimension-dependent bound for each minor. Counting
the subsets gives a single summable majorant for all mesh sizes.
-/

@[expose] public section

namespace DoubleDimerCLE4

open Matrix

/-- Expand in the rows, choosing each row from the identity or from `B`. -/
theorem lemma_3_3_minor_expansion_proved {σ : Type*} [Fintype σ] [DecidableEq σ] (B : Matrix σ σ ℂ) :
    (1 + B).det = ∑ k ∈ Finset.range (Fintype.card σ + 1),
      ∑ S ∈ (Finset.univ : Finset σ).powersetCard k,
        (B.submatrix (Subtype.val : S → σ) (Subtype.val : S → σ)).det := by
  rw [add_comm, ← Finset.card_univ, ← Finset.sum_powerset, Finset.powerset_univ]
  change detRowAlternating (B.row + (1 : Matrix σ σ ℂ).row) = _
  rw [AlternatingMap.map_add_univ]
  exact Finset.sum_congr rfl fun S _ => det_piecewise_one_eq_submatrix_det B S

/-- AM–GM in product form, given an upper bound for the arithmetic mean. -/
lemma aux_prod_le_of_sum_le {κ : Type*} [Fintype κ] [Nonempty κ] (z : κ → ℝ) (b : ℝ)
    (hz : ∀ i, 0 ≤ z i) (hs : ∑ i, z i ≤ b * Fintype.card κ) :
    ∏ i, z i ≤ b ^ Fintype.card κ := by
  have hn : 0 < (Fintype.card κ : ℝ) := by positivity
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) z
    (fun _ _ => zero_le_one) (by simpa using hn) (fun i _ => hz i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h
  have hp : 0 ≤ ∏ i, z i := Finset.prod_nonneg fun i _ => hz i
  have hle := h.trans ((div_le_iff₀ hn).mpr hs)
  simpa only [Real.rpow_inv_natCast_pow hp Fintype.card_ne_zero] using
    pow_le_pow_left₀ (Real.rpow_nonneg hp _) hle (Fintype.card κ)

/-- The determinant squared and squared entry norms are the product and sum,
respectively, of the eigenvalues of the Gram matrix. -/
lemma aux_gram_formulas {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ) :
    ‖M.det‖ ^ 2 = ∏ i, (isHermitian_mul_conjTranspose_self M).eigenvalues i ∧
    ∑ i, (isHermitian_mul_conjTranspose_self M).eigenvalues i = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have h := isHermitian_mul_conjTranspose_self M
  constructor
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_prod]
    refine Eq.trans ?_ h.det_eq_prod_eigenvalues
    rw [Matrix.det_mul,
      Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    refine h.trace_eq_sum_eigenvalues.symm.trans ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

/-- Hadamard bound for a matrix with a common entry bound. -/
theorem lemma_3_3_hadamard_proved {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ) (c : ℝ)
    (hM : ∀ i j, ‖M i j‖ ≤ c) :
    ‖M.det‖ ≤ (c * Real.sqrt (Fintype.card κ)) ^ Fintype.card κ := by
  cases isEmpty_or_nonempty κ with
  | inl hempty => simp [Matrix.det_isEmpty]
  | inr hne =>
    let i₀ := Classical.choice hne
    have hc := (norm_nonneg _).trans (hM i₀ i₀)
    obtain ⟨hdet, hsum⟩ := aux_gram_formulas M
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hdet, ← pow_mul, mul_comm (Fintype.card κ) 2, pow_mul]
    apply aux_prod_le_of_sum_le _ _ (eigenvalues_self_mul_conjTranspose_nonneg M)
    rw [hsum, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _i : κ, ∑ _j : κ, c ^ 2 := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Count the subsets, applying the same bound to each submatrix. -/
theorem lemma_3_3_minor_sum_proved {σ : Type*} [Fintype σ] [DecidableEq σ] (B : Matrix σ σ ℂ) (c : ℝ)
    (hB : ∀ s t, ‖B s t‖ ≤ c) (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset σ).powersetCard k,
        ‖(B.submatrix (Subtype.val : S → σ) (Subtype.val : S → σ)).det‖ ≤
      (Fintype.card σ : ℝ) ^ k / k.factorial * (c * Real.sqrt k) ^ k := by
  have hle : ∀ S ∈ (Finset.univ : Finset σ).powersetCard k,
      ‖(B.submatrix (Subtype.val : S → σ) (Subtype.val : S → σ)).det‖ ≤
        (c * Real.sqrt k) ^ k := by
    intro S hS
    simpa only [Fintype.card_coe, (Finset.mem_powersetCard.mp hS).2] using
      lemma_3_3_hadamard_proved (B.submatrix (Subtype.val : S → σ) (Subtype.val : S → σ)) c
        (fun i j => hB i j)
  refine (Finset.sum_le_card_nsmul _ _ _ hle).trans ?_
  rw [Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
  cases isEmpty_or_nonempty σ with
  | inl hempty => cases k <;> simp
  | inr hne =>
    obtain ⟨i⟩ := hne
    have hc := (norm_nonneg _).trans (hB i i)
    exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k _) (by positivity)

/-- The mesh factor in each entry cancels the inverse mesh factor in the count. -/
theorem lemma_3_3_uniform_majorant_proved {σ : Type*} [Fintype σ] [DecidableEq σ] (B : Matrix σ σ ℂ)
    (ε C C' : ℝ) (hε : 0 < ε) (hC' : 0 ≤ C') (hcard : (Fintype.card σ : ℝ) ≤ C / ε)
    (hB : ∀ s t, ‖B s t‖ ≤ C' * ε) (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset σ).powersetCard k,
        ‖(B.submatrix (Subtype.val : S → σ) (Subtype.val : S → σ)).det‖ ≤
      (C * C' * Real.sqrt k) ^ k / k.factorial := by
  refine (lemma_3_3_minor_sum_proved B (C' * ε) hB k).trans ?_
  rw [div_mul_eq_mul_div, ← mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ = (Fintype.card σ * ε) * C' * Real.sqrt k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_div_iff₀ hε).mp hcard) hC') (by positivity)

/-- Each fixed image contributes one copy of its minor for each ordering.
The simultaneous permutation of rows and columns preserves the determinant. -/
lemma aux_sum_over_image {σ : Type*} [Fintype σ] [DecidableEq σ] (B : Matrix σ σ ℂ)
    (k : ℕ) (S : Finset σ) (hS : S.card = k) :
    (k.factorial : ℂ) * (B.submatrix (Subtype.val : S → σ) (Subtype.val : S → σ)).det =
      ∑ f ∈ (Finset.univ.filter (fun f : Fin k → σ => Function.Injective f))
          with Finset.univ.image f = S, (B.submatrix f f).det := by
  classical
  have hcard : Fintype.card (Fin k) = Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_coe, hS]
  let e₀ : Fin k ≃ S := Fintype.equivOfCardEq hcard
  let D := (B.submatrix (Subtype.val : S → σ) (Subtype.val : S → σ)).det
  calc
    _ = ∑ _e : Fin k ≃ S, D := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv e₀,
        Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by
      refine Finset.sum_bij (fun e _ => (Subtype.val : S → σ) ∘ e) ?_ ?_ ?_ ?_
      · intro e _
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Subtype.val_injective.comp e.injective⟩, ?_⟩
        ext x
        constructor
        · intro hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact (e i).property
        · intro hx
          obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
      · intro e _ e' _ he
        exact Equiv.ext fun i => Subtype.ext (congrFun he i)
      · intro f hf
        obtain ⟨hin, himg⟩ := Finset.mem_filter.mp hf
        have hi := (Finset.mem_filter.mp hin).2
        have hmem : ∀ i, f i ∈ S := fun i =>
          himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
        let g : Fin k → S := fun i => ⟨f i, hmem i⟩
        have hg : Function.Injective g := fun _ _ h => hi (congrArg Subtype.val h)
        have hb := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, hcard⟩
        exact ⟨Equiv.ofBijective g hb, Finset.mem_univ _, rfl⟩
      · intro e _
        exact (Matrix.det_submatrix_equiv_self e
          (B.submatrix (Subtype.val : S → σ) (Subtype.val : S → σ))).symm

/-- Repeated indices give equal rows and therefore contribute zero. -/
theorem lemma_3_3_ordered_tuples_proved {σ : Type*} [Fintype σ] [DecidableEq σ] (B : Matrix σ σ ℂ)
    (k : ℕ) :
    (k.factorial : ℂ) * ∑ S ∈ (Finset.univ : Finset σ).powersetCard k,
        (B.submatrix (Subtype.val : S → σ) (Subtype.val : S → σ)).det =
      ∑ f : Fin k → σ, (B.submatrix f f).det := by
  classical
  rw [Finset.mul_sum]
  have hmaps : ∀ f ∈ Finset.univ.filter (fun f : Fin k → σ => Function.Injective f),
      Finset.univ.image f ∈ (Finset.univ : Finset σ).powersetCard k := by
    intro f hf
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2,
      Finset.card_univ, Fintype.card_fin]
  refine Eq.trans ?_ (Eq.trans
    (Finset.sum_fiberwise_of_maps_to (g := fun f : Fin k → σ => Finset.univ.image f)
      hmaps (fun f => (B.submatrix f f).det)) ?_)
  · exact Finset.sum_congr rfl fun S hS =>
      aux_sum_over_image B k S (Finset.mem_powersetCard.mp hS).2
  · apply Finset.sum_filter_of_ne
    intro f _ hdet i j heq
    by_contra hne
    apply hdet
    apply det_zero_of_row_eq hne
    funext t
    simp only [Matrix.submatrix_apply, heq]

/-- Compare with a geometric series. Multiplying the term by `exp(2)^k`
bounds it by `exp(b √k)` with `b = exp(2) a`. Then `b √k ≤ b² + k`. -/
theorem lemma_3_3_summable_proved (a : ℝ) (ha : 0 ≤ a) :
    Summable (fun k : ℕ => (a * Real.sqrt k) ^ k / k.factorial) := by
  let b := Real.exp 2 * a
  have hb : 0 ≤ b := mul_nonneg (Real.exp_pos _).le ha
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_
    (hg.mul_left (Real.exp (b ^ 2)))
  intro k
  have hk : b * Real.sqrt k ≤ b ^ 2 + k := by
    nlinarith [sq_nonneg (b - Real.sqrt k), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)]
  apply le_of_mul_le_mul_left _ (pow_pos (Real.exp_pos 2) k)
  calc
    _ = (b * Real.sqrt k) ^ k / k.factorial := by
      rw [← mul_div_assoc, ← mul_pow, ← mul_assoc]
    _ ≤ Real.exp (b * Real.sqrt k) :=
      Real.pow_div_factorial_le_exp _ (mul_nonneg hb (Real.sqrt_nonneg _)) k
    _ ≤ Real.exp (b ^ 2 + k) := Real.exp_le_exp.mpr hk
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end DoubleDimerCLE4
