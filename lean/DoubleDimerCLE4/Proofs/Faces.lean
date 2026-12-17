-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DoubleDimerCLE4.Defs.Core

/-!
# Appendix A: face elimination and the inverse column

Proofs of `appA_face_elimination` and `appA_inverse_column`.
-/

@[expose] public section

namespace DoubleDimerCLE4
open Matrix
open scoped Kronecker

theorem aux_tDir_odd (m : ℤ × ℤ) (h : m.1 % 2 = 1) : tDir m = (1, 0) := by
  simp [tDir, Int.odd_iff, h]

theorem aux_tDir_even (m : ℤ × ℤ) (h : m.1 % 2 = 0) : tDir m = (0, 1) := by
  simp [tDir, Int.odd_iff, h]

theorem aux_aroundFace_sum (f : ℤ × ℤ) (F : ℤ × ℤ → ℝ) :
    ((aroundFace f).map F).sum = F (f + (1, 0)) + F (f - (1, 0)) + F (f + (0, 1)) + F (f - (0, 1)) := by
  simp [aroundFace]; ring

theorem appA_face_elimination_proved (P Q : ℤ × ℤ → ℝ) (f : ℤ × ℤ) (hf : IsFace f) :
    ((aroundFace f).map fun m => (kastEntry m f : ℝ) * (P (m + tDir m) - P (m - tDir m))).sum = 0 ∧
      ((aroundFace f).map fun m => (kastEntry m f : ℝ) * (Q (m + nDir m) - Q (m - nDir m))).sum =
        4 * Q f - (Q (f + (2, 0)) + Q (f - (2, 0)) + Q (f + (0, 2)) + Q (f - (0, 2))) := by
  obtain ⟨a, b⟩ := f
  obtain ⟨ha, hb⟩ := hf
  rw [Int.odd_iff] at ha hb
  simp only at ha hb
  have t1 : tDir (a + 1, b) = (0, 1) := aux_tDir_even _ (by simp; omega)
  have t2 : tDir (a - 1, b) = (0, 1) := aux_tDir_even _ (by simp; omega)
  have t3 : tDir (a, b + 1) = (1, 0) := aux_tDir_odd _ (by simp; omega)
  have t4 : tDir (a, b - 1) = (1, 0) := aux_tDir_odd _ (by simp; omega)
  simp only [aroundFace, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero]
  simp [kastEntry, nDir, t1, t2, t3, t4]
  split_ifs <;> try omega
  refine ⟨by ring, ?_⟩
  rw [show a + 1 + 1 = a + 2 by ring, show a - 1 + -1 = a - 2 by ring,
    show b + 1 + 1 = b + 2 by ring, show b - 1 - 1 = b - 2 by ring]
  ring

/-! ## `appA_inverse_column` -/

/-- The four Kasteleyn entries around a face `(a, b)` (both coordinates odd). -/
theorem aux_kast_face (a b : ℤ) (ha : a % 2 = 1) :
    kastEntry (a + 1, b) (a, b) = 1 ∧ kastEntry (a - 1, b) (a, b) = -1 ∧
      kastEntry (a, b + 1) (a, b) = -1 ∧ kastEntry (a, b - 1) (a, b) = 1 := by
  have t1 : tDir (a + 1, b) = (0, 1) := aux_tDir_even _ (by simp; omega)
  have t2 : tDir (a - 1, b) = (0, 1) := aux_tDir_even _ (by simp; omega)
  have t3 : tDir (a, b + 1) = (1, 0) := aux_tDir_odd _ (by simp; omega)
  have t4 : tDir (a, b - 1) = (1, 0) := aux_tDir_odd _ (by simp; omega)
  simp only [kastEntry, nDir, t1, t2, t3, t4, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | rfl | omega

/-- The four midpoints around a face are coarse-edge midpoints. -/
theorem aux_around_isMid (f : ℤ × ℤ) (hf : IsFace f) :
    IsMid (f + (1, 0)) ∧ IsMid (f - (1, 0)) ∧ IsMid (f + (0, 1)) ∧ IsMid (f - (0, 1)) := by
  obtain ⟨a, b⟩ := f
  obtain ⟨ha, hb⟩ := hf
  simp only [IsMid, Int.odd_iff, Int.even_iff, Prod.mk_add_mk, Prod.mk_sub_mk] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Summing the indicator `1_{m = e}` against `kastEntry m f` around a face `f` gives
`1_{f = e + n_e} - 1_{f = e - n_e}`. -/
theorem aux_kast_indicator (f e : ℤ × ℤ) (hf : IsFace f) (he : IsMid e) :
    (kastEntry (f + (1, 0)) f : ℝ) * (if f + (1, 0) = e then 1 else 0) +
      (kastEntry (f - (1, 0)) f : ℝ) * (if f - (1, 0) = e then 1 else 0) +
      (kastEntry (f + (0, 1)) f : ℝ) * (if f + (0, 1) = e then 1 else 0) +
      (kastEntry (f - (0, 1)) f : ℝ) * (if f - (0, 1) = e then 1 else 0) =
      (if f = e + nDir e then 1 else 0) - (if f = e - nDir e then 1 else 0) := by
  obtain ⟨a, b⟩ := f
  obtain ⟨c, d⟩ := e
  obtain ⟨ha, hb⟩ := hf
  rw [Int.odd_iff] at ha hb
  simp only at ha hb
  obtain ⟨k1, k2, k3, k4⟩ := aux_kast_face a b ha
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, k1, k2, k3, k4]
  rcases he with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · rw [Int.odd_iff] at hc
    rw [Int.even_iff] at hd
    simp only at hc hd
    have te : tDir (c, d) = (1, 0) := aux_tDir_odd _ hc
    simp only [nDir, te, neg_zero, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
    split_ifs <;> first | omega | norm_num
  · rw [Int.even_iff] at hc
    rw [Int.odd_iff] at hd
    simp only at hc hd
    have te : tDir (c, d) = (0, 1) := aux_tDir_even _ hc
    simp only [nDir, te, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
    split_ifs <;> first | omega | norm_num

/-- Maximum principle for `4I - adjacency` on a finite set of fine-lattice points, with zero
data outside: a solution of the homogeneous equation is `≤ 0` on `F`. -/
theorem aux_max_principle (F : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (hw0 : ∀ x, x ∉ F → w x = 0)
    (hw : ∀ x ∈ F,
      4 * w x - (w (x + (2, 0)) + w (x - (2, 0)) + w (x + (0, 2)) + w (x - (0, 2))) = 0) :
    ∀ x ∈ F, w x ≤ 0 := by
  by_contra hcon
  simp only [not_forall, not_le, exists_prop] at hcon
  obtain ⟨x0, hx0F, hx0⟩ := hcon
  obtain ⟨x, hxF, hxmax⟩ := F.exists_max_image w ⟨x0, hx0F⟩
  have hMpos : 0 < w x := lt_of_lt_of_le hx0 (hxmax x0 hx0F)
  have hle : ∀ y, w y ≤ w x := by
    intro y
    by_cases hy : y ∈ F
    · exact hxmax y hy
    · rw [hw0 y hy]; exact hMpos.le
  obtain ⟨z, hzS, hzmax⟩ :=
    (F.filter fun y => w y = w x).exists_max_image (fun y => y.1)
      ⟨x, Finset.mem_filter.mpr ⟨hxF, rfl⟩⟩
  obtain ⟨hzF, hzM⟩ := Finset.mem_filter.mp hzS
  have hlt : w (z + (2, 0)) < w x := by
    rcases lt_or_eq_of_le (hle (z + (2, 0))) with h | h
    · exact h
    · exfalso
      by_cases hz2 : z + (2, 0) ∈ F
      · have h1 := hzmax (z + (2, 0)) (Finset.mem_filter.mpr ⟨hz2, h⟩)
        have h2 : (z + (2, 0)).1 = z.1 + 2 := by simp
        omega
      · rw [hw0 _ hz2] at h
        linarith
  have h0 := hw z hzF
  have h1 := hle (z - (2, 0))
  have h2 := hle (z + (0, 2))
  have h3 := hle (z - (0, 2))
  linarith

/-- Uniqueness for the finite Dirichlet problem of `4I - adjacency` with zero exterior data. -/
theorem aux_dirichlet_unique (F : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ)
    (hw0 : ∀ x, x ∉ F → w x = 0)
    (hw : ∀ x ∈ F,
      4 * w x - (w (x + (2, 0)) + w (x - (2, 0)) + w (x + (0, 2)) + w (x - (0, 2))) = 0) :
    ∀ x ∈ F, w x = 0 := by
  have hup := aux_max_principle F w hw0 hw
  have hdown := aux_max_principle F (fun x => -w x)
    (fun x hx => by rw [hw0 x hx, neg_zero])
    (fun x hx => by have := hw x hx; linarith)
  intro x hx
  have h1 := hup x hx
  have h2 := hdown x hx
  linarith

theorem appA_inverse_column_proved (F : Finset (ℤ × ℤ)) (hF : ∀ f ∈ F, IsFace f) (e : ℤ × ℤ)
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
  refine ⟨?_, fun d hd hdF => by have := hK d hd hdF; linarith⟩
  -- Face elimination: `(4I - adjacency) Q = 1_{left(e)} - 1_{right(e)}` on `F`.
  have hQeq : ∀ f ∈ F,
      4 * Q f - (Q (f + (2, 0)) + Q (f - (2, 0)) + Q (f + (0, 2)) + Q (f - (0, 2))) =
        (if f = e + nDir e then 1 else 0) - (if f = e - nDir e then 1 else 0) := by
    intro f hf
    have hfF := hF f hf
    obtain ⟨hP0, hQ4⟩ := appA_face_elimination_proved P Q f hfF
    simp only [aux_aroundFace_sum] at hP0 hQ4
    obtain ⟨i1, i2, i3, i4⟩ := aux_around_isMid f hfF
    have h1 := hK _ i1 ⟨f, hf, by simp [aroundFace]⟩
    have h2 := hK _ i2 ⟨f, hf, by simp [aroundFace]⟩
    have h3 := hK _ i3 ⟨f, hf, by simp [aroundFace]⟩
    have h4 := hK _ i4 ⟨f, hf, by simp [aroundFace]⟩
    have hind := aux_kast_indicator f e hfF he
    linear_combination -hQ4 + hind - hP0 + (kastEntry (f + (1, 0)) f : ℝ) * h1 +
      (kastEntry (f - (1, 0)) f : ℝ) * h2 + (kastEntry (f + (0, 1)) f : ℝ) * h3 +
      (kastEntry (f - (0, 1)) f : ℝ) * h4
  -- Each column `g · y` solves `(4I - adjacency) g = 1_y` on `F` (trivially if `y ∉ F`).
  have hgcol : ∀ y, ∀ x ∈ F,
      4 * g x y - (g (x + (2, 0)) y + g (x - (2, 0)) y + g (x + (0, 2)) y + g (x - (0, 2)) y) =
        if x = y then 1 else 0 := by
    intro y x hx
    by_cases hy : y ∈ F
    · exact hg y hy x hx
    · have hxy : x ≠ y := fun h => hy (h ▸ hx)
      have hz : ∀ x', g x' y = 0 := fun x' => hg0 x' y (Or.inr hy)
      simp [hz, hxy]
  -- Uniqueness for the Dirichlet problem on `F`.
  have hw := aux_dirichlet_unique F (fun x => Q x - (g x (e + nDir e) - g x (e - nDir e)))
    (fun x hx => by
      rw [hQ x hx, hg0 x _ (Or.inl hx), hg0 x _ (Or.inl hx)]
      ring)
    (fun x hx => by
      have h1 := hQeq x hx
      have h2 := hgcol (e + nDir e) x hx
      have h3 := hgcol (e - nDir e) x hx
      linarith)
  intro x hx
  have := hw x hx
  linarith

end DoubleDimerCLE4
