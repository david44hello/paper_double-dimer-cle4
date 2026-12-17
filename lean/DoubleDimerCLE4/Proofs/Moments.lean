-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DoubleDimerCLE4.Defs.Core
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Uniform summation and fair-sign averages

For the moment identities, flip one coordinate at a time. This cancels the
odd part of a polynomial in the chosen sign and keeps the diagonal correction
in the four-point function explicit.
-/

@[expose] public section

namespace DoubleDimerCLE4

open Filter Topology

/-- Uniform convergence of each term and a summable majorant suffice for uniform
convergence of the series. Apply dominated convergence to the differences on
the product of the limiting filter with the parameter set. -/
lemma aux_uniform_series {ι X : Type*} (l : Filter ι) [l.NeBot] (s : Set X)
    (u : ℕ → ℝ) (hu : Summable u) (F : ι → X → ℕ → ℂ) (g : ℕ → X → ℂ)
    (hb : ∀ i x, x ∈ s → ∀ k, ‖F i x k‖ ≤ u k)
    (hlim : ∀ k, TendstoUniformlyOn (fun i x => F i x k) (g k) l s) :
    (∀ x ∈ s, Summable (fun k => g k x)) ∧
      TendstoUniformlyOn (fun i x => ∑' k, F i x k) (fun x => ∑' k, g k x) l s := by
  have hgb (x : X) (hx : x ∈ s) (k : ℕ) : ‖g k x‖ ≤ u k :=
    le_of_tendsto ((hlim k).tendsto_at hx).norm (Eventually.of_forall fun i => hb i x hx k)
  have hgs (x : X) (hx : x ∈ s) : Summable (fun k => g k x) :=
    hu.of_norm_bounded (hgb x hx)
  refine ⟨hgs, ?_⟩
  simp only [tendstoUniformlyOn_iff_tendsto, tendsto_uniformity_iff_dist_tendsto_zero,
    dist_eq_norm, ← tendsto_zero_iff_norm_tendsto_zero] at hlim ⊢
  let d (p : ι × X) (k : ℕ) := g k p.2 - F p.1 p.2 k
  have hd : ∀ᶠ p in l ×ˢ 𝓟 s, ∀ k, ‖d p k‖ ≤ u k + u k := by
    rw [eventually_prod_principal_iff]
    exact Eventually.of_forall fun i x hx k =>
      (norm_sub_le _ _).trans (add_le_add (hgb x hx k) (hb i x hx k))
  have ht := tendsto_tsum_of_dominated_convergence (f := d) (g := fun _ => 0)
    (hu.add hu) hlim hd
  rw [tsum_zero] at ht
  apply ht.congr'
  rw [EventuallyEq, eventually_prod_principal_iff]
  exact Eventually.of_forall fun i x hx =>
    (hgs x hx).tsum_sub (hu.of_norm_bounded (hb i x hx))

/-- Pass from uniform convergence at each order to uniform convergence of the sums. -/
theorem lemma_3_3_sum_over_orders_proved {P : Type*} (S : Set P) (F : ℕ → ℕ → P → ℂ) (f : ℕ → P → ℂ)
    (M : ℕ → ℝ) (hM : Summable M) (hbound : ∀ n k, ∀ ρ ∈ S, ‖F n k ρ‖ ≤ M k)
    (hconv : ∀ k, TendstoUniformlyOn (fun n => F n k) (f k) Filter.atTop S) :
    TendstoUniformlyOn (fun n ρ => ∑' k, F n k ρ) (fun ρ => ∑' k, f k ρ) Filter.atTop S := by
  exact (aux_uniform_series Filter.atTop S M hM (fun n ρ k => F n k ρ) f
    (fun n ρ hρ k => hbound n k ρ hρ) hconv).2

section Signs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def flipAt (i : ι) (s : ι → ℤˣ) : ι → ℤˣ :=
  fun j => if j = i then -s j else s j

private noncomputable def signAt (s : ι → ℤˣ) (i : ι) : ℝ := ((s i : ℤ) : ℝ)

private noncomputable def signedSum (s : ι → ℤˣ) (a : ι → ℝ) : ℝ :=
  ∑ i, signAt s i * a i

private lemma aux_flip_odd (i : ι) (F : (ι → ℤˣ) → ℝ)
    (hF : ∀ s, F (flipAt i s) = - F s) : ∑ s, F s = 0 := by
  have hinv : Function.Involutive (flipAt i) := by
    intro s
    funext j
    by_cases h : j = i <;> simp [flipAt, h]
  let e : Equiv.Perm (ι → ℤˣ) := ⟨flipAt i, flipAt i, hinv, hinv⟩
  have h : ∑ s, F (flipAt i s) = ∑ s, F s := Equiv.sum_comp e F
  simp only [hF, Finset.sum_neg_distrib] at h
  linarith

omit [Fintype ι] in
private lemma aux_flip_sign (s : ι → ℤˣ) (i : ι) :
    signAt (flipAt i s) i = -signAt s i := by
  simp [flipAt, signAt]

omit [Fintype ι] [DecidableEq ι] in
private lemma aux_sign_cases (s : ι → ℤˣ) (i : ι) :
    signAt s i = 1 ∨ signAt s i = -1 := by
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [signAt, h]

private lemma aux_flip_sum (s : ι → ℤˣ) (i : ι) (a : ι → ℝ) :
    signedSum (flipAt i s) a = signedSum s a - 2 * signAt s i * a i := by
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
  unfold signedSum
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [aux_flip_sign]
    ring
  · intro j _ hji
    simp [signAt, flipAt, hji]
  · simp

private lemma aux_count_signs (x : ℝ) :
    (∑ _s : ι → ℤˣ, x) = 2 ^ Fintype.card ι * x := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_units_int, Nat.cast_pow, Nat.cast_ofNat]

private lemma aux_extract_sign (a : ι → ℝ) (F : (ι → ℤˣ) → ℝ) :
    (∑ s, signedSum s a * F s) = ∑ i, a i * ∑ s, signAt s i * F s := by
  simp only [signedSum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring

private lemma aux_one_sign (i : ι) (b : ι → ℝ) :
    (∑ s, signAt s i * signedSum s b) = 2 ^ Fintype.card ι * b i := by
  have h := aux_flip_odd i (fun s => signAt s i * signedSum s b - b i) (by
    intro s
    rw [aux_flip_sign, aux_flip_sum]
    rcases aux_sign_cases s i with h | h <;> rw [h] <;> ring)
  rw [Finset.sum_sub_distrib, aux_count_signs] at h
  exact sub_eq_zero.mp h

private lemma aux_pair (a b : ι → ℝ) :
    (∑ s, signedSum s a * signedSum s b) = 2 ^ Fintype.card ι * ∑ i, a i * b i := by
  rw [aux_extract_sign a (fun s => signedSum s b), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [aux_one_sign, mul_left_comm]

/-- The second moment follows from the orthogonality of distinct signs. -/
theorem lemma_4_1_sign_second_moment_proved {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (x : ι → ℝ) :
    ∑ s : ι → ℤˣ, (c * ∑ γ, (((s γ : ℤˣ) : ℤ) : ℝ) * x γ) ^ 2 =
      2 ^ Fintype.card ι * (c ^ 2 * ∑ γ, x γ ^ 2) := by
  change (∑ s, (c * signedSum s x) ^ 2) = _
  simp only [mul_pow, sq (signedSum _ _), ← Finset.mul_sum, aux_pair]
  simp only [sq]
  ring

/-- Flip the sign at `i`. Of the three pairings, all three count the case
in which all four indices are equal, so we subtract that case twice. -/
private lemma aux_three_signs (i : ι) (b c d : ι → ℝ) :
    (∑ s, signAt s i * (signedSum s b * signedSum s c * signedSum s d)) =
      2 ^ Fintype.card ι *
        (b i * (∑ j, c j * d j) + c i * (∑ j, b j * d j) +
         d i * (∑ j, b j * c j) - 2 * b i * c i * d i) := by
  have h := aux_flip_odd i (fun s =>
      signAt s i * (signedSum s b * signedSum s c * signedSum s d) -
        (b i * (signedSum s c * signedSum s d) +
         c i * (signedSum s b * signedSum s d) +
         d i * (signedSum s b * signedSum s c) - 2 * b i * c i * d i)) (by
    intro s
    rw [aux_flip_sign, aux_flip_sum, aux_flip_sum, aux_flip_sum]
    rcases aux_sign_cases s i with h | h <;> rw [h] <;> ring)
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h
  rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    aux_pair, aux_pair, aux_pair, aux_count_signs]
  ring

/-- The four-point identity for arbitrary real weights. -/
theorem thm_4_sign_fourth_moment_proved {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c d : ι → ℝ) :
    ∑ s : ι → ℤˣ, (∑ γ, (((s γ : ℤˣ) : ℤ) : ℝ) * a γ) * (∑ γ, (((s γ : ℤˣ) : ℤ) : ℝ) * b γ) *
        (∑ γ, (((s γ : ℤˣ) : ℤ) : ℝ) * c γ) * (∑ γ, (((s γ : ℤˣ) : ℤ) : ℝ) * d γ) =
      2 ^ Fintype.card ι *
        ((∑ γ, a γ * b γ) * (∑ γ, c γ * d γ) + (∑ γ, a γ * c γ) * (∑ γ, b γ * d γ) +
          (∑ γ, a γ * d γ) * (∑ γ, b γ * c γ) - 2 * ∑ γ, a γ * b γ * c γ * d γ) := by
  change (∑ s, signedSum s a * signedSum s b * signedSum s c * signedSum s d) = _
  simp_rw [mul_assoc (signedSum _ a)]
  rw [aux_extract_sign a (fun s => signedSum s b * signedSum s c * signedSum s d)]
  simp_rw [aux_three_signs]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum _ _ (2 : ℝ),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Signs

end DoubleDimerCLE4
