/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import IcosahedralGrothendieck.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 4 (C37): Strict Suboptimality of `planarWitnessCurve` at `μ = 3 / 10`

Proves via an exact rational witness pair `(a, b) ∈ (ℚ^2 ∩ S^1)^6 × (ℚ^2 ∩ S^1)^6` that
`planarWitnessCurve (3 / 10) < quantum2BellVal (icosahedralBellMat (3 / 10)) a b`,
showing that `planarWitnessCurve` lies strictly below the planar maximum at `μ = 3 / 10`.
-/

@[expose] public section

namespace IcosahedralGrothendieck

private noncomputable def cexA : Fin 6 → Fin 2 → ℝ :=
  ![ ![1, 0],
     ![15 / 113, 112 / 113],
     ![209 / 241, 120 / 241],
     ![105 / 233, -208 / 233],
     ![209 / 241, 120 / 241],
     ![15 / 113, 112 / 113] ]

private noncomputable def cexB : Fin 6 → Fin 2 → ℝ :=
  ![ ![4 / 5, 3 / 5],
     ![57 / 185, 176 / 185],
     ![161 / 289, -240 / 289],
     ![80 / 89, -39 / 89],
     ![161 / 289, -240 / 289],
     ![57 / 185, 176 / 185] ]

private theorem cexA_unitVec2 (i : Fin 6) : unitVec2 (cexA i) := by
  fin_cases i <;> simp [cexA, unitVec2, Fin.sum_univ_two] <;> norm_num

private theorem cexB_unitVec2 (j : Fin 6) : unitVec2 (cexB j) := by
  fin_cases j <;> simp [cexB, unitVec2, Fin.sum_univ_two] <;> norm_num

private theorem cex_val_eq :
    quantum2BellVal (icosahedralBellMat (3 / 10)) cexA cexB =
      (2104278121741186 / 150966639991325 : ℝ) := by
  simp only [quantum2BellVal, dot2, icosahedralBellMat, seidelS, cexA, cexB,
    Fin.sum_univ_six, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
  norm_num

/-- Theorem 4 (Strict Suboptimality of `planarWitnessCurve` at `μ = 3 / 10`):
there exist unit-circle strategies `a, b : Fin 6 → Fin 2 → ℝ` on `S¹` strictly exceeding
`planarWitnessCurve (3 / 10)` (`6 √(491 / 91)`), so `planarWitnessCurve (3 / 10)` is
strictly below the planar optimum for `icosahedralBellMat (3 / 10)`. -/
theorem theorem4_planar_witness_suboptimal_at_3_10 :
    ∃ (a b : Fin 6 → Fin 2 → ℝ),
      (∀ i, unitVec2 (a i)) ∧
      (∀ j, unitVec2 (b j)) ∧
      planarWitnessCurve (3 / 10) < quantum2BellVal (icosahedralBellMat (3 / 10)) a b := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hregime : (3 / 10 : ℝ) ≤ Real.sqrt 2 - 1 := by
    have hs2_gt : (13 / 10 : ℝ) < Real.sqrt 2 := by
      nlinarith [hs2_sq, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcurve :
      planarWitnessCurve (3 / 10) = 6 * Real.sqrt (491 / 91) := by
    simp only [planarWitnessCurve, hregime, ↓reduceIte]
    norm_num
  refine ⟨cexA, cexB, cexA_unitVec2, cexB_unitVec2, ?_⟩
  rw [hcurve, cex_val_eq]
  set lhs : ℝ := 6 * Real.sqrt (491 / 91)
  set rhs : ℝ := (2104278121741186 / 150966639991325 : ℝ)
  have hlhs_sq : lhs ^ 2 = 36 * (491 / 91 : ℝ) := by
    dsimp [lhs]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hdiff_sq : 0 < rhs ^ 2 - lhs ^ 2 := by
    rw [hlhs_sq]
    dsimp [rhs]
    norm_num
  have hprod : 0 < (rhs - lhs) * (rhs + lhs) := by
    linarith [show (rhs - lhs) * (rhs + lhs) = rhs ^ 2 - lhs ^ 2 by ring]
  have hsum_pos : 0 < rhs + lhs := by positivity
  by_contra hle
  push_neg at hle
  nlinarith

end IcosahedralGrothendieck
