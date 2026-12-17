-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DoubleDimerCLE4.Defs.Core
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Proofs of the short rows: §1.1, Lemma 3.2's sign rule, Lemma 3.3's crossing directions, and
the sign flip and reflection identification of Lemma 4.2(3). -/

@[expose] public section

namespace DoubleDimerCLE4

theorem sec1_lambda_proved : 2 * lambdaASW = Real.sqrt (Real.pi / 2) := by
  unfold lambdaASW
  have h : Real.pi / 2 = 2 ^ 2 * (Real.pi / 8) := by ring
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

theorem sec1_chain_tail_proved (k : ℕ) :
    2 * ∑' j : ℕ, (2 : ℝ) ^ (-(((j + k : ℕ)) : ℤ)) = (2 : ℝ) ^ ((2 : ℤ) - k) := by
  have h1 : ∀ j : ℕ, (2 : ℝ) ^ (-(((j + k : ℕ)) : ℤ)) = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k := by
    intro j
    rw [zpow_neg, zpow_natCast, ← pow_add, one_div, inv_pow]
  simp_rw [h1]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  rw [one_div, inv_pow]
  field_simp
  norm_num

/-! ### Lemma 3.2: translation by `2ℤ × 2ℤ` and the four parity classes -/

lemma aux_odd_shift (z a : ℤ) : Odd (z + 2 * a) ↔ Odd z := by
  simp [parity_simps]

lemma aux_even_shift (z a : ℤ) : Even (z + 2 * a) ↔ Even z := by
  simp [parity_simps]

lemma aux_tDir_shift (m : ℤ × ℤ) (a b : ℤ) : tDir (m + (2 * a, 2 * b)) = tDir m := by
  unfold tDir
  simp only [Prod.fst_add, aux_odd_shift]

lemma aux_nDir_shift (m : ℤ × ℤ) (a b : ℤ) : nDir (m + (2 * a, 2 * b)) = nDir m := by
  unfold nDir
  rw [aux_tDir_shift]

lemma aux_isMid_shift (p : ℤ × ℤ) (a b : ℤ) : IsMid (p + (2 * a, 2 * b)) ↔ IsMid p := by
  unfold IsMid
  simp only [Prod.fst_add, Prod.snd_add, aux_odd_shift, aux_even_shift]

lemma aux_kastEntry_shift (m q : ℤ × ℤ) (a b : ℤ) :
    kastEntry (m + (2 * a, 2 * b)) (q + (2 * a, 2 * b)) = kastEntry m q := by
  unfold kastEntry
  rw [aux_tDir_shift, aux_nDir_shift]
  have e1 : ∀ t : ℤ × ℤ, (q + (2 * a, 2 * b) = m + (2 * a, 2 * b) + t) ↔ q = m + t := by
    intro t; rw [add_right_comm, add_left_inj]
  have e2 : ∀ t : ℤ × ℤ, (q + (2 * a, 2 * b) = m + (2 * a, 2 * b) - t) ↔ q = m - t := by
    intro t; rw [add_sub_right_comm, add_left_inj]
  simp only [e1, e2]

lemma aux_fineEdgeSign_shift (p q : ℤ × ℤ) (a b : ℤ) :
    fineEdgeSign (p + (2 * a, 2 * b)) (q + (2 * a, 2 * b)) = fineEdgeSign p q := by
  unfold fineEdgeSign
  simp only [aux_isMid_shift, aux_kastEntry_shift]

theorem lemma_3_2_kasteleyn_signs_proved (x y : ℤ) :
    fineEdgeSign (x, y) (x + 1, y) * fineEdgeSign (x + 1, y) (x + 1, y + 1) *
      fineEdgeSign (x + 1, y + 1) (x, y + 1) * fineEdgeSign (x, y + 1) (x, y) = -1 := by
  have key : ∀ u v : ℤ, ((x + u, y + v) : ℤ × ℤ) =
      (x % 2 + u, y % 2 + v) + (2 * (x / 2), 2 * (y / 2)) := by
    intro u v; ext <;> simp <;> omega
  have k00 : ((x, y) : ℤ × ℤ) = (x % 2 + 0, y % 2 + 0) + (2 * (x / 2), 2 * (y / 2)) := by
    rw [← key]; simp
  have k10 : ((x + 1, y) : ℤ × ℤ) = (x % 2 + 1, y % 2 + 0) + (2 * (x / 2), 2 * (y / 2)) := by
    rw [← key]; simp
  have k01 : ((x, y + 1) : ℤ × ℤ) = (x % 2 + 0, y % 2 + 1) + (2 * (x / 2), 2 * (y / 2)) := by
    rw [← key]; simp
  have k11 := key 1 1
  rw [k00, k10, k01, k11]
  simp only [aux_fineEdgeSign_shift]
  rcases Int.emod_two_eq_zero_or_one x with hr | hr <;>
    rcases Int.emod_two_eq_zero_or_one y with hs | hs <;> rw [hr, hs] <;> decide

/-! ### Lemma 3.3: crossing directions -/

open Classical in
theorem lemma_3_3_crossing_primal_proved (d t o : ℂ)
    (hd : d = 1 ∨ d = Complex.I ∨ d = -1 ∨ d = -Complex.I) (ht : t = 1 ∨ t = Complex.I)
    (ho : o = t ∨ o = -t) (hperp : o = Complex.I * d ∨ o = -(Complex.I * d)) :
    (if o = Complex.I * d then (1 : ℝ) else -1) * (if o = t then (1 : ℝ) else -1) = det2 d t ∧
      (((if o = Complex.I * d then (1 : ℝ) else -1) * (if o = t then (1 : ℝ) else -1) : ℝ) : ℂ) *
        (Complex.I * t) = -d := by
  rcases hd with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl <;>
    rcases ho with rfl | rfl <;> rcases hperp with h | h <;>
    (try norm_num [Complex.ext_iff] at h) <;> norm_num [det2, Complex.ext_iff]

open Classical in
theorem lemma_3_3_crossing_face_proved (d t o : ℂ)
    (hd : d = 1 ∨ d = Complex.I ∨ d = -1 ∨ d = -Complex.I) (ht : t = 1 ∨ t = Complex.I)
    (ho : o = Complex.I * t ∨ o = -(Complex.I * t))
    (hperp : o = Complex.I * d ∨ o = -(Complex.I * d)) :
    (if o = Complex.I * d then (1 : ℝ) else -1) * (if o = Complex.I * t then (1 : ℝ) else -1) =
        det2 d (Complex.I * t) ∧
      (((if o = Complex.I * d then (1 : ℝ) else -1) *
          (if o = Complex.I * t then (1 : ℝ) else -1) : ℝ) : ℂ) * (Complex.I * t) =
        Complex.I * d := by
  rcases hd with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl <;>
    rcases ho with rfl | rfl <;> rcases hperp with h | h <;>
    (try norm_num [Complex.ext_iff] at h) <;> norm_num [det2, Complex.ext_iff]

/-! ### Lemma 4.2(3) -/

theorem lemma_4_2_flip_proved {ι : Type*} (L : Finset ι) (big : ι → Prop) [DecidablePred big]
    (σ w : ι → ℝ) :
    let flip : (ι → ℝ) → ι → ℝ := fun τ γ => if big γ then τ γ else -τ γ
    flip (flip σ) = σ ∧
      ∑ γ ∈ L.filter big, flip σ γ * w γ = ∑ γ ∈ L.filter big, σ γ * w γ ∧
      ∑ γ ∈ L, flip σ γ * w γ = 2 * ∑ γ ∈ L.filter big, σ γ * w γ - ∑ γ ∈ L, σ γ * w γ := by
  intro flip
  have hbig : ∑ γ ∈ L.filter big, flip σ γ * w γ = ∑ γ ∈ L.filter big, σ γ * w γ := by
    refine Finset.sum_congr rfl fun γ hγ => ?_
    simp only [Finset.mem_filter] at hγ
    simp [flip, hγ.2]
  have hsmall : ∑ γ ∈ L.filter (fun γ => ¬ big γ), flip σ γ * w γ =
      -∑ γ ∈ L.filter (fun γ => ¬ big γ), σ γ * w γ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    simp only [Finset.mem_filter] at hγ
    simp [flip, hγ.2]
  refine ⟨?_, hbig, ?_⟩
  · funext γ
    by_cases h : big γ <;> simp [flip, h]
  · rw [← Finset.sum_filter_add_sum_filter_not L big (fun γ => flip σ γ * w γ),
      ← Finset.sum_filter_add_sum_filter_not L big (fun γ => σ γ * w γ), hbig, hsmall]
    ring

theorem lemma_4_2_reflection_proved {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H G : E) (T : ℕ → E) (hT : Filter.Tendsto T Filter.atTop (nhds G))
    (hrefl : ∀ k, inner ℝ H (T k) = inner ℝ ((2 : ℝ) • T k - H) (T k)) (hH : ‖H‖ ≤ ‖G‖) :
    (∀ k, ‖H - T k‖ ^ 2 = ‖H‖ ^ 2 - ‖T k‖ ^ 2) ∧ H = G := by
  have hinner : ∀ k, inner ℝ H (T k) = ‖T k‖ ^ 2 := by
    intro k
    have h := hrefl k
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    linarith
  have hdist : ∀ k, ‖H - T k‖ ^ 2 = ‖H‖ ^ 2 - ‖T k‖ ^ 2 := by
    intro k
    rw [norm_sub_sq_real, hinner k]
    ring
  refine ⟨hdist, ?_⟩
  have hlim1 : Filter.Tendsto (fun k => inner ℝ H (T k)) Filter.atTop (nhds (inner ℝ H G)) :=
    Filter.Tendsto.inner tendsto_const_nhds hT
  have hlim2 : Filter.Tendsto (fun k => ‖T k‖ ^ 2) Filter.atTop (nhds (‖G‖ ^ 2)) :=
    (hT.norm).pow 2
  have hHG : inner ℝ H G = ‖G‖ ^ 2 := by
    have hlim1' : Filter.Tendsto (fun k => ‖T k‖ ^ 2) Filter.atTop (nhds (inner ℝ H G)) := by
      simpa only [hinner] using hlim1
    exact tendsto_nhds_unique hlim1' hlim2
  have hsq : ‖H - G‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hHG]
    have : ‖H‖ ^ 2 ≤ ‖G‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg H) hH 2
    linarith
  have h0 : ‖H - G‖ = 0 := by
    have := sq_nonneg ‖H - G‖
    nlinarith [norm_nonneg (H - G)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

end DoubleDimerCLE4
