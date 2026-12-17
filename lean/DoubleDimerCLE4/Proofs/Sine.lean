-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DoubleDimerCLE4.Defs.Core
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

namespace DoubleDimerCLE4
open Matrix
open scoped Kronecker

/-! ## Appendix A: the sine modes, the `β_k`, and discrete sine inversion -/

/-! ### Elementary trigonometric helpers -/

theorem aux_sin_add_add_sin_sub (x a : ℝ) :
    Real.sin (x + a) + Real.sin (x - a) = 2 * Real.cos a * Real.sin x := by
  rw [Real.sin_add, Real.sin_sub]; ring

theorem aux_sinh_add_add_sinh_sub (y b : ℝ) :
    Real.sinh (y + b) + Real.sinh (y - b) = 2 * Real.cosh b * Real.sinh y := by
  rw [Real.sinh_add, Real.sinh_sub]; ring

/-- For `1 ≤ k < N`, `0 < π k / N ≤ π`. -/
theorem aux_angle_pos_le (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k < N) :
    0 < Real.pi * k / N ∧ Real.pi * k / N ≤ Real.pi := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hkN)
  have hk : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN.le
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hN]
  nlinarith [Real.pi_pos]

/-- For `1 ≤ k < N`, `cos (π k / N) < 1`. -/
theorem aux_cos_lt_one (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k < N) :
    Real.cos (Real.pi * k / N) < 1 := by
  obtain ⟨hpos, hle⟩ := aux_angle_pos_le N k hk1 hkN
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hle hpos
  rwa [Real.cos_zero] at this

/-- A solution of `cosh β = 2 - cos (π k / N)` is nonzero. -/
theorem aux_beta_ne_zero (N k : ℕ) (β : ℝ) (hk1 : 1 ≤ k) (hkN : k < N)
    (hβ : Real.cosh β = 2 - Real.cos (Real.pi * k / N)) : β ≠ 0 := by
  rintro rfl
  rw [Real.cosh_zero] at hβ
  linarith [aux_cos_lt_one N k hk1 hkN]

/-! ### `appA_sine_mode` -/

theorem aux_sineMode_harmonic (N k : ℕ) (β : ℝ)
    (hβ : Real.cosh β = 2 - Real.cos (Real.pi * k / N)) (j l : ℤ) :
    DiscreteHarmonicAt (sineMode N k β) j l := by
  unfold DiscreteHarmonicAt sineMode
  push_cast
  have h1 : Real.pi * k * (j + 1) / N = Real.pi * k * j / N + Real.pi * k / N := by ring
  have h2 : Real.pi * k * (j - 1) / N = Real.pi * k * j / N - Real.pi * k / N := by ring
  have h3 : β * (l + 1) = β * l + β := by ring
  have h4 : β * (l - 1) = β * l - β := by ring
  rw [h1, h2, h3, h4]
  have e1 := aux_sin_add_add_sin_sub (Real.pi * k * j / N) (Real.pi * k / N)
  have e2 := aux_sinh_add_add_sinh_sub (β * l) β
  linear_combination (Real.sinh (β * l) / Real.sinh (β * N)) * e1 +
    (Real.sin (Real.pi * k * j / N) / Real.sinh (β * N)) * e2 +
    (2 * Real.sin (Real.pi * k * j / N) * Real.sinh (β * l) / Real.sinh (β * N)) * hβ

theorem appA_sine_mode_proved (N k : ℕ) (β : ℝ) (hk1 : 1 ≤ k) (hkN : k < N)
    (hβ : Real.cosh β = 2 - Real.cos (Real.pi * k / N)) :
    (∀ j l : ℤ, DiscreteHarmonicAt (sineMode N k β) j l) ∧ (∀ l, sineMode N k β 0 l = 0) ∧
      (∀ l, sineMode N k β N l = 0) ∧ (∀ j, sineMode N k β j 0 = 0) ∧
      ∀ j, sineMode N k β j N = Real.sin (Real.pi * k * j / N) := by
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hkN)
    exact this.ne'
  have hS : Real.sinh (β * N) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero (aux_beta_ne_zero N k β hk1 hkN hβ) hN0)
  refine ⟨aux_sineMode_harmonic N k β hβ, ?_, ?_, ?_, ?_⟩
  · intro l
    simp [sineMode]
  · intro l
    unfold sineMode
    have : Real.pi * (k : ℝ) * ((N : ℤ) : ℝ) / N = (k : ℝ) * Real.pi := by
      push_cast; field_simp
    rw [this, Real.sin_nat_mul_pi, zero_mul, zero_div]
  · intro j
    simp [sineMode]
  · intro j
    unfold sineMode
    push_cast
    rw [mul_div_assoc, div_self hS, mul_one]

/-! ### `appA_beta` -/

theorem aux_cosh_sub_one_ge (x : ℝ) : x ^ 2 / 2 ≤ Real.cosh x - 1 := by
  have h1 : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have h := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    rw [h, Real.cosh_sq]; ring
  rcases le_total 0 x with hx | hx
  · have h2 : x / 2 ≤ Real.sinh (x / 2) := Real.self_le_sinh_iff.mpr (by linarith)
    rw [h1]; nlinarith
  · have h2 : Real.sinh (x / 2) ≤ x / 2 := Real.sinh_le_self_iff.mpr (by linarith)
    rw [h1]; nlinarith

theorem aux_one_sub_cos_eq (t : ℝ) : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
  have h := Real.cos_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h
  have h' := Real.sin_sq_add_cos_sq (t / 2)
  linear_combination -h - 2 * h'

/-- Jordan's inequality, squared: `2 t² / π² ≤ 1 - cos t` on `[0, π]`. -/
theorem aux_one_sub_cos_ge (t : ℝ) (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) :
    2 * (t / Real.pi) ^ 2 ≤ 1 - Real.cos t := by
  rw [aux_one_sub_cos_eq]
  have hj := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith)
  have hπ := Real.pi_pos
  have : t / Real.pi = 2 / Real.pi * (t / 2) := by field_simp
  rw [this]
  have h0 : 0 ≤ 2 / Real.pi * (t / 2) := by positivity
  nlinarith

/-- `exp u - 1 ≤ u exp u`. -/
theorem aux_exp_sub_one_le (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h1 := Real.add_one_le_exp (-u)
  have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos u]

theorem aux_beta_exists (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k < N) :
    ∃ β : ℝ, 0 < β ∧ Real.cosh β = 2 - Real.cos (Real.pi * k / N) := by
  set y := 2 - Real.cos (Real.pi * k / N) with hy
  have hy1 : 1 < y := by rw [hy]; linarith [aux_cos_lt_one N k hk1 hkN]
  have hsq : 0 < y ^ 2 - 1 := by nlinarith
  refine ⟨Real.arsinh (Real.sqrt (y ^ 2 - 1)), Real.arsinh_pos_iff.mpr (Real.sqrt_pos.mpr hsq), ?_⟩
  rw [Real.cosh_arsinh, Real.sq_sqrt hsq.le, show 1 + (y ^ 2 - 1) = y ^ 2 by ring,
    Real.sqrt_sq (by linarith)]

theorem aux_beta_bounds (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k < N) (β : ℝ) (hβpos : 0 < β)
    (hβ : Real.cosh β = 2 - Real.cos (Real.pi * k / N)) :
    2 / Real.exp (Real.pi ^ 2 / 2) * ((k : ℝ) / N) ≤ β ∧ β ≤ Real.pi * ((k : ℝ) / N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hkN)
  have hπ := Real.pi_pos
  obtain ⟨htpos, htle⟩ := aux_angle_pos_le N k hk1 hkN
  set t := Real.pi * k / N with ht
  have hkN_eq : (k : ℝ) / N = t / Real.pi := by rw [ht]; field_simp
  have hkey : Real.cosh β - 1 = 1 - Real.cos t := by rw [hβ]; ring
  have hup1 := aux_cosh_sub_one_ge β
  have hup2 : 1 - Real.cos t ≤ t ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hβt : β ≤ t := by nlinarith
  rw [hkN_eq]
  refine ⟨?_, ?_⟩
  · set K := Real.exp (Real.pi ^ 2 / 2) with hK
    have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
    have hlow1 := aux_one_sub_cos_ge t htpos.le htle
    have hc1 : Real.cosh β ≤ Real.exp (β ^ 2 / 2) := Real.cosh_le_exp_half_sq β
    have hc2 := aux_exp_sub_one_le (β ^ 2 / 2)
    have hc3 : Real.exp (β ^ 2 / 2) ≤ K := by
      rw [hK, Real.exp_le_exp]
      have : β ^ 2 ≤ Real.pi ^ 2 := by nlinarith
      linarith
    have hlow2 : Real.cosh β - 1 ≤ β ^ 2 / 2 * K := by
      have : 0 ≤ β ^ 2 / 2 := by positivity
      nlinarith
    -- `2 (t/π)² ≤ β² K / 2`
    have hsq : 2 * (t / Real.pi) ^ 2 ≤ β ^ 2 / 2 * K := by linarith
    have hgoal_sq : (2 / K * (t / Real.pi)) ^ 2 ≤ β ^ 2 := by
      have hKpos : 0 < K := by positivity
      have e : (2 / K * (t / Real.pi)) ^ 2 = 4 * (t / Real.pi) ^ 2 / K ^ 2 := by
        field_simp; norm_num
      rw [e, div_le_iff₀ (by positivity)]
      have h0 : 0 ≤ (t / Real.pi) ^ 2 := by positivity
      nlinarith
    have h0 : 0 ≤ 2 / K * (t / Real.pi) := by positivity
    nlinarith
  · rw [show Real.pi * (t / Real.pi) = t by field_simp]
    exact hβt

theorem appA_beta_proved (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k < N) :
    (∃ β : ℝ, 0 < β ∧ Real.cosh β = 2 - Real.cos (Real.pi * k / N)) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N' k' : ℕ, 1 ≤ k' → k' < N' → ∀ β : ℝ, 0 < β →
        Real.cosh β = 2 - Real.cos (Real.pi * k' / N') →
          c * ((k' : ℝ) / N') ≤ β ∧ β ≤ C * ((k' : ℝ) / N') :=
  ⟨aux_beta_exists N k hk1 hkN, 2 / Real.exp (Real.pi ^ 2 / 2), Real.pi, by positivity,
    Real.pi_pos, fun N' k' hk1' hkN' β hβpos hβ => aux_beta_bounds N' k' hk1' hkN' β hβpos hβ⟩

/-! ### `appA_sine_coeff_bound` -/

theorem appA_sine_coeff_bound_proved (N : ℕ) (φ : ℤ → ℝ) (M : ℝ)
    (hφ : ∀ j : ℕ, 0 < j → j < N → |φ j| ≤ M) (hM : 0 ≤ M) (k : ℕ) :
    |sineCoeff N φ k| ≤ 2 * M := by
  unfold sineCoeff
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : |∑ j ∈ Finset.Ioo 0 N, φ (j : ℤ) * Real.sin (Real.pi * k * j / N)| ≤
      ∑ _j ∈ Finset.Ioo 0 N, M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [Finset.mem_Ioo] at hj
    rw [abs_mul]
    have h1 := hφ j hj.1 hj.2
    have h2 := Real.abs_sin_le_one (Real.pi * k * j / N)
    calc |φ j| * |Real.sin (Real.pi * k * j / N)| ≤ M * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) hM
      _ = M := mul_one M
  rw [Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul] at hsum
  have hcard : ((N - 0 - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : N - 0 - 1 ≤ N)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / N)]
  calc 2 / N * |∑ j ∈ Finset.Ioo 0 N, φ (j : ℤ) * Real.sin (Real.pi * k * j / N)|
      ≤ 2 / N * (((N - 0 - 1 : ℕ) : ℝ) * M) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 2 / N * (N * M) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hcard hM
    _ = 2 * M := by field_simp

/-! ### Discrete sine orthogonality and `appA_sine_inversion` -/

/-- Telescoping: `2 sin(π r / 2N) ∑_{k<N} cos(π k r / N) = sin(π r - π r / 2N) + sin(π r / 2N)`. -/
theorem aux_cos_sum_telescope (N : ℕ) (hN : 0 < N) (r : ℝ) :
    2 * Real.sin (Real.pi * r / (2 * N)) * ∑ k ∈ Finset.range N, Real.cos (Real.pi * k * r / N) =
      Real.sin (Real.pi * r - Real.pi * r / (2 * N)) + Real.sin (Real.pi * r / (2 * N)) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  set B := Real.pi * r / (2 * N) with hB
  have key : ∀ k : ℕ, 2 * Real.sin B * Real.cos (Real.pi * k * r / N) =
      Real.sin (Real.pi * ((k + 1 : ℕ) : ℝ) * r / N - B) -
        Real.sin (Real.pi * (k : ℝ) * r / N - B) := by
    intro k
    have e1 : Real.pi * ((k + 1 : ℕ) : ℝ) * r / N - B = Real.pi * k * r / N + B := by
      rw [hB]; push_cast; field_simp; ring
    rw [e1, Real.sin_add, Real.sin_sub]; ring
  have tel := Finset.sum_range_sub (fun k : ℕ => Real.sin (Real.pi * (k : ℝ) * r / N - B)) N
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ => key k), tel]
  have : Real.pi * (N : ℝ) * r / N = Real.pi * r := by field_simp
  rw [this]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_sub, Real.sin_neg]
  ring

/-- For an integer `r` with `sin(π r / 2N) ≠ 0`: `∑_{k<N} cos(π k r / N) = (1 - cos(π r)) / 2`. -/
theorem aux_cos_sum_int (N : ℕ) (hN : 0 < N) (r : ℤ)
    (hs : Real.sin (Real.pi * r / (2 * N)) ≠ 0) :
    ∑ k ∈ Finset.range N, Real.cos (Real.pi * k * r / N) = (1 - Real.cos (Real.pi * r)) / 2 := by
  have tel := aux_cos_sum_telescope N hN r
  have hsin : Real.sin (Real.pi * r) = 0 := by
    rw [mul_comm]; exact Real.sin_int_mul_pi r
  rw [Real.sin_sub, hsin] at tel
  have h : Real.sin (Real.pi * r / (2 * N)) *
      (2 * ∑ k ∈ Finset.range N, Real.cos (Real.pi * k * r / N)) =
      Real.sin (Real.pi * r / (2 * N)) * (1 - Real.cos (Real.pi * r)) := by
    linear_combination tel
  have := mul_left_cancel₀ hs h
  linarith

/-- `sin(π r / 2N) ≠ 0` for an integer `0 < |r| < 2N`. -/
theorem aux_sin_half_ne_zero (N : ℕ) (hN : 0 < N) (r : ℤ) (h1 : -(2 * (N : ℤ)) < r)
    (h2 : r < 2 * (N : ℤ)) (h0 : r ≠ 0) : Real.sin (Real.pi * r / (2 * N)) ≠ 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hπ := Real.pi_pos
  have h1' : -(2 * (N : ℝ)) < r := by exact_mod_cast h1
  have h2' : (r : ℝ) < 2 * N := by exact_mod_cast h2
  have h0' : (r : ℝ) ≠ 0 := by exact_mod_cast h0
  intro hsin
  rw [Real.sin_eq_zero_iff_of_lt_of_lt] at hsin
  · rcases div_eq_zero_iff.mp hsin with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact hπ.ne' h
      · exact h0' h
    · linarith
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- Discrete sine orthogonality on `1, …, N - 1`. -/
theorem aux_sin_orth (N m j : ℕ) (hm0 : 0 < m) (hmN : m < N) (hj0 : 0 < j) (hjN : j < N) :
    ∑ k ∈ Finset.Ioo 0 N, Real.sin (Real.pi * k * m / N) * Real.sin (Real.pi * k * j / N) =
      if m = j then (N : ℝ) / 2 else 0 := by
  have hN : 0 < N := by omega
  -- extend the sum to `range N` (the `k = 0` term vanishes)
  have hext : ∑ k ∈ Finset.Ioo 0 N, Real.sin (Real.pi * k * m / N) * Real.sin (Real.pi * k * j / N)
      = ∑ k ∈ Finset.range N,
          Real.sin (Real.pi * k * m / N) * Real.sin (Real.pi * k * j / N) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, Real.sin_zero, zero_add]
    rfl
  -- product to sum
  have hprod : ∀ k : ℕ, Real.sin (Real.pi * k * m / N) * Real.sin (Real.pi * k * j / N) =
      (Real.cos (Real.pi * k * (((m : ℤ) - j : ℤ) : ℝ) / N) -
        Real.cos (Real.pi * k * (((m : ℤ) + j : ℤ) : ℝ) / N)) / 2 := by
    intro k
    push_cast
    have e1 : Real.pi * k * (m - j) / N = Real.pi * k * m / N - Real.pi * k * j / N := by ring
    have e2 : Real.pi * k * (m + j) / N = Real.pi * k * m / N + Real.pi * k * j / N := by ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]; ring
  rw [hext, Finset.sum_congr rfl (fun k _ => hprod k), ← Finset.sum_div, Finset.sum_sub_distrib]
  have hplus : ∑ k ∈ Finset.range N, Real.cos (Real.pi * k * (((m : ℤ) + j : ℤ) : ℝ) / N) =
      (1 - Real.cos (Real.pi * (((m : ℤ) + j : ℤ) : ℝ))) / 2 :=
    aux_cos_sum_int N hN _ (aux_sin_half_ne_zero N hN _ (by omega) (by omega) (by omega))
  rw [hplus]
  have hsm : Real.sin (Real.pi * m) = 0 := by rw [mul_comm]; exact Real.sin_nat_mul_pi m
  have hcos_plus : Real.cos (Real.pi * (((m : ℤ) + j : ℤ) : ℝ)) =
      Real.cos (Real.pi * m) * Real.cos (Real.pi * j) := by
    push_cast; rw [mul_add, Real.cos_add, hsm]; ring
  split_ifs with hmj
  · subst hmj
    have hzero : ∑ k ∈ Finset.range N, Real.cos (Real.pi * k * (((m : ℤ) - m : ℤ) : ℝ) / N) = N := by
      simp
    rw [hzero, hcos_plus, ← sq, Real.cos_sq', hsm]
    ring
  · have hminus : ∑ k ∈ Finset.range N, Real.cos (Real.pi * k * (((m : ℤ) - j : ℤ) : ℝ) / N) =
        (1 - Real.cos (Real.pi * (((m : ℤ) - j : ℤ) : ℝ))) / 2 :=
      aux_cos_sum_int N hN _ (aux_sin_half_ne_zero N hN _ (by omega) (by omega) (by omega))
    have hcos_minus : Real.cos (Real.pi * (((m : ℤ) - j : ℤ) : ℝ)) =
        Real.cos (Real.pi * m) * Real.cos (Real.pi * j) := by
      push_cast; rw [mul_sub, Real.cos_sub, hsm]; ring
    rw [hminus, hcos_plus, hcos_minus]
    ring

theorem appA_sine_inversion_proved (N : ℕ) (φ : ℤ → ℝ) (j : ℕ) (hj0 : 0 < j) (hjN : j < N) :
    φ j = ∑ k ∈ Finset.Ioo 0 N, sineCoeff N φ k * Real.sin (Real.pi * k * j / N) := by
  have hN : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le j) hjN)
    exact this.ne'
  unfold sineCoeff
  symm
  calc ∑ k ∈ Finset.Ioo 0 N, 2 / (N : ℝ) *
          (∑ m ∈ Finset.Ioo 0 N, φ (m : ℤ) * Real.sin (Real.pi * k * m / N)) *
          Real.sin (Real.pi * k * j / N)
      = ∑ m ∈ Finset.Ioo 0 N, φ (m : ℤ) * (2 / (N : ℝ) * ∑ k ∈ Finset.Ioo 0 N,
          Real.sin (Real.pi * k * m / N) * Real.sin (Real.pi * k * j / N)) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ m ∈ Finset.Ioo 0 N, φ (m : ℤ) * (2 / (N : ℝ) * if m = j then (N : ℝ) / 2 else 0) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Ioo] at hm
        rw [aux_sin_orth N m j hm.1 hm.2 hj0 hjN]
    _ = φ j := by
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          field_simp
        · intro b _ hb
          simp [hb]
        · intro hj
          exact absurd (Finset.mem_Ioo.mpr ⟨hj0, hjN⟩) hj

/-! ### `appA_top_side_solution` -/

theorem appA_top_side_solution_proved (N : ℕ) (φ : ℤ → ℝ) (β : ℕ → ℝ)
    (hβ : ∀ k : ℕ, 1 ≤ k → k < N → Real.cosh (β k) = 2 - Real.cos (Real.pi * k / N)) :
    (∀ j l : ℤ, DiscreteHarmonicAt
        (fun j l => ∑ k ∈ Finset.Ioo 0 N, sineCoeff N φ k * sineMode N k (β k) j l) j l) ∧
      (∀ l : ℤ, ∑ k ∈ Finset.Ioo 0 N, sineCoeff N φ k * sineMode N k (β k) 0 l = 0) ∧
      (∀ l : ℤ, ∑ k ∈ Finset.Ioo 0 N, sineCoeff N φ k * sineMode N k (β k) N l = 0) ∧
      (∀ j : ℤ, ∑ k ∈ Finset.Ioo 0 N, sineCoeff N φ k * sineMode N k (β k) j 0 = 0) ∧
      ∀ j : ℕ, 0 < j → j < N →
        ∑ k ∈ Finset.Ioo 0 N, sineCoeff N φ k * sineMode N k (β k) j N = φ j := by
  have hmode := fun k (hk : k ∈ Finset.Ioo 0 N) =>
    appA_sine_mode_proved N k (β k) (Finset.mem_Ioo.mp hk).1 (Finset.mem_Ioo.mp hk).2
      (hβ k (Finset.mem_Ioo.mp hk).1 (Finset.mem_Ioo.mp hk).2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j l
    unfold DiscreteHarmonicAt
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h := (hmode k hk).1 j l
    unfold DiscreteHarmonicAt at h
    linear_combination (sineCoeff N φ k) * h
  · intro l
    exact Finset.sum_eq_zero fun k hk => by rw [(hmode k hk).2.1 l, mul_zero]
  · intro l
    exact Finset.sum_eq_zero fun k hk => by rw [(hmode k hk).2.2.1 l, mul_zero]
  · intro j
    exact Finset.sum_eq_zero fun k hk => by rw [(hmode k hk).2.2.2.1 j, mul_zero]
  · intro j hj0 hjN
    rw [appA_sine_inversion_proved N φ j hj0 hjN]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(hmode k hk).2.2.2.2 j]
    push_cast
    rfl

end DoubleDimerCLE4
