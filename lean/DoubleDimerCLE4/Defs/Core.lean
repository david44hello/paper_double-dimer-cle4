-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ZPow

/-!
# Definitions for the paper "Double-Dimer Loops Break the Smooth-Boundary Barrier From Jagged
Hole-Free Shapes to the Sphere"

Only the few objects that the formalized statements need are defined here. They are the trust
surface of the library: each definition is read against the paper.

Lattice conventions (§1.1 and Lemma 3.2), in units of the fine mesh `δ`: the fine lattice is
`ℤ × ℤ`; coarse primal vertices `G_δ = 2δℤ²` are the points with both coordinates even, coarse
dual (face-center) vertices `G_δ^* = (δ,δ) + 2δℤ²` the points with both coordinates odd (both
white), and coarse-edge midpoints `M_δ` the remaining points (black).
-/

@[expose] public section

namespace DoubleDimerCLE4

/-! ## §1.1: normalizations -/

/-- §1.1: the level-line height gap parameter `λ = √(π/8)` of [ASW19, Section 2, p. 5]. -/
noncomputable def lambdaASW : ℝ := Real.sqrt (Real.pi / 8)

/-! ## The fine lattice and the real Kasteleyn matrix of Lemma 3.2 -/

/-- A coarse primal vertex (`G_δ`, white): both coordinates even. -/
def IsPrimal (p : ℤ × ℤ) : Prop := Even p.1 ∧ Even p.2

/-- A coarse dual face center (`G_δ^*`, white): both coordinates odd. -/
def IsFace (p : ℤ × ℤ) : Prop := Odd p.1 ∧ Odd p.2

/-- A coarse-edge midpoint (`M_δ`, black): one coordinate odd and the other even. -/
def IsMid (p : ℤ × ℤ) : Prop := (Odd p.1 ∧ Even p.2) ∨ (Even p.1 ∧ Odd p.2)

instance : DecidablePred IsPrimal := fun p => inferInstanceAs (Decidable (Even p.1 ∧ Even p.2))
instance : DecidablePred IsFace := fun p => inferInstanceAs (Decidable (Odd p.1 ∧ Odd p.2))
instance : DecidablePred IsMid := fun p =>
  inferInstanceAs (Decidable ((Odd p.1 ∧ Even p.2) ∨ (Even p.1 ∧ Odd p.2)))

/-- Lemma 3.2: the unit direction `t_e` of the coarse edge `e` with midpoint `m`; each coarse
edge is oriented east (a horizontal edge, midpoint `(odd, even)`) or north (a vertical edge,
midpoint `(even, odd)`). -/
def tDir (m : ℤ × ℤ) : ℤ × ℤ := if Odd m.1 then (1, 0) else (0, 1)

/-- Lemma 3.2: the left normal `n_e = i t_e` of the coarse edge with midpoint `m`. -/
def nDir (m : ℤ × ℤ) : ℤ × ℤ := (-(tDir m).2, (tDir m).1)

/-- Lemma 3.2: the entry `K(e, b)` of the real Kasteleyn matrix in row `e` (the coarse edge with
midpoint `m`) and column `b`, read off from
`K(P,Q)(e) = P(head) - P(tail) + Q(left) - Q(right)`: `+1` at the head `m + t_e`, `-1` at the
tail `m - t_e`, `+1` at the left face `m + n_e`, `-1` at the right face `m - n_e`, and `0` at
every other vertex. -/
def kastEntry (m b : ℤ × ℤ) : ℤ :=
  if b = m + tDir m then 1
  else if b = m - tDir m then -1
  else if b = m + nDir m then 1
  else if b = m - nDir m then -1
  else 0

/-- The Kasteleyn sign of the fine edge `{a, b}`, read in the row of its black endpoint. -/
def fineEdgeSign (a b : ℤ × ℤ) : ℤ := if IsMid a then kastEntry a b else kastEntry b a

/-- The four coarse-edge midpoints around the coarse face with center `f`. -/
def aroundFace (f : ℤ × ℤ) : List (ℤ × ℤ) := [f + (1, 0), f - (1, 0), f + (0, 1), f - (0, 1)]

/-! ## Lemma 3.3: the twisted Kasteleyn matrix and the crossing matrix `B` -/

open Matrix

/-- `det(z, w) = z.re * w.im - z.im * w.re` for plane vectors written as complex numbers. -/
def det2 (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- Lemma 3.3 (proof): the twisted Kasteleyn matrix `K_ρ`, indexed by `ι × Fin 2`. The crossed
fine edges are indexed by `s : σ`; `pos s = (e_s, b_s)` is the crossed entry (crossed positions
are distinct, so the rows that use this matrix assume `pos` injective), `cut s = j_s` its
cut and `sgn s = σ_s` its side. Each crossed entry becomes `K(e_s, b_s) A_{j_s}^{σ_s}`, and each
uncrossed entry becomes `K(e, b) I`. -/
noncomputable def twistedKasteleyn {ι σ J : Type*} (K : Matrix ι ι ℂ) (pos : σ → ι × ι)
    (cut : σ → J) (sgn : σ → ℤˣ) (A : J → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℂ := by
  classical
  exact fun p q =>
    if h : ∃ s, pos s = (p.1, q.1) then
      K p.1 q.1 * (A (cut h.choose) ^ ((sgn h.choose : ℤˣ) : ℤ)) p.2 q.2
    else K p.1 q.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 q.2

/-- Lemma 3.3 (proof): the matrix `B` with
`B_{st} = (v_{j_s}^t u_{j_t}) K^{-1}(b_s, e_t) σ_t K(e_t, b_t)`. -/
noncomputable def crossingMatrix {ι σ J : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℂ)
    (pos : σ → ι × ι) (cut : σ → J) (sgn : σ → ℤˣ) (u v : J → Fin 2 → ℂ) : Matrix σ σ ℂ :=
  fun s t => (v (cut s) ⬝ᵥ u (cut t)) * K⁻¹ (pos s).2 (pos t).1 *
    ((((sgn t : ℤˣ) : ℤ) : ℂ) * K (pos t).1 (pos t).2)

/-! ## Appendix A: discrete sine modes -/

/-- Appendix A: the interior mode
`sin(π k j / N) sinh(β l) / sinh(β N)` at grid indices `(j, l)` for top-side data on a grid
square of side `N`. -/
noncomputable def sineMode (N k : ℕ) (β : ℝ) (j l : ℤ) : ℝ :=
  Real.sin (Real.pi * k * j / N) * Real.sinh (β * l) / Real.sinh (β * N)

/-- Discrete harmonicity for the operator `4I - adjacency` at the grid point `(j, l)`. -/
def DiscreteHarmonicAt (f : ℤ → ℤ → ℝ) (j l : ℤ) : Prop :=
  f (j + 1) l + f (j - 1) l + f j (l + 1) + f j (l - 1) = 4 * f j l

/-- Appendix A: the `k`-th discrete sine (Fourier) coefficient of boundary data `φ` given at the
side indices `j = 1, …, N - 1`. -/
noncomputable def sineCoeff (N : ℕ) (φ : ℤ → ℝ) (k : ℕ) : ℝ :=
  (2 / N) * ∑ j ∈ Finset.Ioo 0 N, φ (j : ℤ) * Real.sin (Real.pi * k * j / N)

end DoubleDimerCLE4
