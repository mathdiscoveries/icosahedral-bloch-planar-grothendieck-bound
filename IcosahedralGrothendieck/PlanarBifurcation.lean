/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import IcosahedralGrothendieck.Defs
public import IcosahedralGrothendieck.IcosahedralSpectral

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# Theorem 4: Planar Symmetry-Breaking Family, Bifurcation at `μ_* = √2 - 1`, & Degree-6 Ceiling

Formalizes:
1. Algebraic two-parameter `C_3`-symmetric planar perturbation family around the Mercedes-Benz
   configuration on `S¹` (zero trigonometric functions), attaining `planarWitnessCurve μ` for all
   `μ ≥ 0`: `6 √((5 - μ^2) / (1 - μ^2))` on `[0, √2 - 1]` and `12 + 6 μ` on `[√2 - 1, ∞)`.
2. Exact branch agreement and sign flip of the scalar `2 - 2 √2 + 2 μ = 0` at the
   planar symmetry-locking bifurcation `μ_* = √2 - 1`.
3. Existence and uniqueness of `t_opt ∈ [0, 1]` satisfying `icoCubicT t_opt = 0` and of
   `r_ico ∈ [1, 5]` satisfying `icoDegree6Poly r_ico = r_ico^6 - 52 r_ico^4 + 48 r_ico^2 + 16 = 0`
   (`1098251 / 1000000 < r_ico < 1098252 / 1000000`), together with the universal family ceiling:
   every `μ ≥ 0`, every planar upper bound `HasPlanarBound (icosahedralBellMat μ) B₂`, and every
   spatial strategy `(u, v) ∈ (S^2)^6 × (S^2)^6` satisfy
   `quantum3BellVal (icosahedralBellMat μ) u v ≤ r_ico * B₂`.
-/

@[expose] public section

namespace IcosahedralGrothendieck

/-! ## Algebraic Planar Rotations & Half-Angle Parameterization -/

private def rotFwd (g w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![g 0 * w 0 - g 1 * w 1, g 1 * w 0 + g 0 * w 1]

private theorem rotFwd_unitVec2 {g w : Fin 2 → ℝ} (hg : unitVec2 g) (hw : unitVec2 w) :
    unitVec2 (rotFwd g w) := by
  simp only [unitVec2, Fin.sum_univ_two] at hg hw ⊢
  simp only [rotFwd, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc (g 0 * w 0 - g 1 * w 1) ^ 2 + (g 1 * w 0 + g 0 * w 1) ^ 2
      = (g 0 ^ 2 + g 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
    _ = 1 := by rw [hg, hw]; ring

private theorem rotBy_unitVec2_internal {c w : Fin 2 → ℝ} (hc : unitVec2 c) (hw : unitVec2 w) :
    unitVec2 (rotBy c w) := by
  simp only [unitVec2, Fin.sum_univ_two] at hc hw ⊢
  simp only [rotBy, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc (c 0 * w 0 + c 1 * w 1) ^ 2 + (-c 1 * w 0 + c 0 * w 1) ^ 2
      = (c 0 ^ 2 + c 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
    _ = 1 := by rw [hc, hw]; ring

/-- Base Mercedes-Benz configuration on `S¹`: `(0, π/3, 0, -π/3, -π/3, π/3)`. -/
private noncomputable def uStar : Fin 6 → Fin 2 → ℝ :=
  let h := Real.sqrt 3 / 2
  ![ ![1, 0],
     ![1 / 2, h],
     ![1, 0],
     ![1 / 2, -h],
     ![1 / 2, -h],
     ![1 / 2, h] ]

private theorem uStar_unitVec2 (i : Fin 6) : unitVec2 (uStar i) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    · simp [uStar, unitVec2, Fin.sum_univ_two]
      try nlinarith [hs3]

private def vSel (gα gβ : Fin 2 → ℝ) : Fin 6 → Fin 2 → ℝ :=
  ![gα, gα, gβ, gα, gβ, gβ]

private noncomputable def alicePlanar (gα gβ : Fin 2 → ℝ) (i : Fin 6) : Fin 2 → ℝ :=
  rotFwd (vSel gα gβ i) (uStar i)

private noncomputable def bobPlanar (gα gβ : Fin 2 → ℝ) (j : Fin 6) : Fin 2 → ℝ :=
  rotBy (vSel gα gβ j) (uStar j)

private theorem alicePlanar_unitVec2 {gα gβ : Fin 2 → ℝ}
    (hα : unitVec2 gα) (hβ : unitVec2 gβ) (i : Fin 6) :
    unitVec2 (alicePlanar gα gβ i) := by
  apply rotFwd_unitVec2 _ (uStar_unitVec2 i)
  fin_cases i <;> simpa [vSel]

private theorem bobPlanar_unitVec2 {gα gβ : Fin 2 → ℝ}
    (hα : unitVec2 gα) (hβ : unitVec2 gβ) (j : Fin 6) :
    unitVec2 (bobPlanar gα gβ j) := by
  apply rotBy_unitVec2_internal _ (uStar_unitVec2 j)
  fin_cases j <;> simpa [vSel]

/-- Exact bilinear expansion of the `C_3`-symmetric planar perturbation around `uStar`. -/
private theorem planar_perturbation_formula (μ : ℝ) (gα gβ : Fin 2 → ℝ) :
    quantum2BellVal (icosahedralBellMat μ) (alicePlanar gα gβ) (bobPlanar gα gβ) =
      3 * (1 + μ) * (gα 0 ^ 2 - gα 1 ^ 2) -
      3 * (1 - μ) * (gβ 0 ^ 2 - gβ 1 ^ 2) +
      12 * (gα 0 * gβ 0 - gα 1 * gβ 1) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [quantum2BellVal, dot2, icosahedralBellMat, seidelS, alicePlanar, bobPlanar,
    vSel, uStar, rotFwd, rotBy, Fin.sum_univ_six, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
  norm_num
  linear_combination
    (((gα 0 ^ 2 - gα 1 ^ 2) * (1 + μ) + (gβ 0 ^ 2 - gβ 1 ^ 2) * (μ - 1) +
        4 * (gα 0 * gβ 0 - gα 1 * gβ 1)) / 2) * hs3

/-- Half-angle unit vector `halfUnit (c, s) ∈ S¹` squaring under complex multiplication to `(c, s)`. -/
private noncomputable def halfUnit (c s : ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt ((1 + c) / 2), (if 0 ≤ s then 1 else -1) * Real.sqrt ((1 - c) / 2)]

private theorem halfUnit_props {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    unitVec2 (halfUnit c s) ∧
    (halfUnit c s 0) ^ 2 - (halfUnit c s 1) ^ 2 = c ∧
    2 * halfUnit c s 0 * halfUnit c s 1 = s := by
  have hc_abs : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hc_lo : -1 ≤ c := by nlinarith [sq_nonneg (c + 1)]
  have hc_hi : c ≤ 1 := by nlinarith [sq_nonneg (1 - c)]
  have hp : 0 ≤ (1 + c) / 2 := by linarith
  have hm : 0 ≤ (1 - c) / 2 := by linarith
  have h0_sq : (halfUnit c s 0) ^ 2 = (1 + c) / 2 := by
    change Real.sqrt ((1 + c) / 2) ^ 2 = (1 + c) / 2
    exact Real.sq_sqrt hp
  have h1_sq : (halfUnit c s 1) ^ 2 = (1 - c) / 2 := by
    change ((if 0 ≤ s then (1 : ℝ) else -1) * Real.sqrt ((1 - c) / 2)) ^ 2 = (1 - c) / 2
    have hsign_sq : (if 0 ≤ s then (1 : ℝ) else -1) ^ 2 = 1 := by
      split_ifs <;> norm_num
    rw [mul_pow, hsign_sq, one_mul, Real.sq_sqrt hm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [unitVec2, Fin.sum_univ_two, h0_sq, h1_sq]
    ring
  · linarith
  · simp only [halfUnit, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmul_sqrt :
        2 * Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 - c) / 2) = |s| := by
      have hprod_nonneg : 0 ≤ 2 * Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 - c) / 2) := by positivity
      have habs_nonneg : 0 ≤ |s| := abs_nonneg s
      have hsq_eq : (2 * Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 - c) / 2)) ^ 2 = |s| ^ 2 := by
        rw [sq_abs]
        calc (2 * Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 - c) / 2)) ^ 2
            = 4 * (Real.sqrt ((1 + c) / 2) ^ 2) * (Real.sqrt ((1 - c) / 2) ^ 2) := by ring
          _ = 4 * ((1 + c) / 2) * ((1 - c) / 2) := by rw [Real.sq_sqrt hp, Real.sq_sqrt hm]
          _ = 1 - c ^ 2 := by ring
          _ = s ^ 2 := by linarith
      have hdiff0 :
          (2 * Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 - c) / 2) - |s|) *
            (2 * Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 - c) / 2) + |s|) = 0 := by
        linear_combination hsq_eq
      rcases mul_eq_zero.mp hdiff0 with hsub | hadd
      · linarith
      · linarith
    by_cases hs_nonneg : 0 ≤ s
    · simp only [hs_nonneg, ↓reduceIte, one_mul]
      rw [hmul_sqrt, abs_of_nonneg hs_nonneg]
    · simp only [hs_nonneg, ↓reduceIte]
      have hs_neg : s < 0 := lt_of_not_ge hs_nonneg
      calc 2 * Real.sqrt ((1 + c) / 2) * (-1 * Real.sqrt ((1 - c) / 2))
          = -(2 * Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 - c) / 2)) := by ring
        _ = -|s| := by rw [hmul_sqrt]
        _ = s := by rw [abs_of_neg hs_neg, neg_neg]

/-- Re-parameterization in sum/difference unit vectors `(cs, ss)` and `(cd, sd)`. -/
private theorem exists_sum_diff_planar (μ cs ss cd sd : ℝ)
    (h_sum : cs ^ 2 + ss ^ 2 = 1) (h_diff : cd ^ 2 + sd ^ 2 = 1) :
    ∃ (a b : Fin 6 → Fin 2 → ℝ),
      (∀ i, unitVec2 (a i)) ∧
      (∀ j, unitVec2 (b j)) ∧
      quantum2BellVal (icosahedralBellMat μ) a b =
        12 * cs + 6 * μ * cs * cd - 6 * ss * sd := by
  let us := halfUnit cs ss
  let ud := halfUnit cd sd
  obtain ⟨hus, hcs_eq, hss_eq⟩ := halfUnit_props h_sum
  obtain ⟨hud, hcd_eq, hsd_eq⟩ := halfUnit_props h_diff
  let gα := rotFwd us ud
  let gβ := rotBy ud us
  have hgα : unitVec2 gα := rotFwd_unitVec2 hus hud
  have hgβ : unitVec2 gβ := rotBy_unitVec2_internal hud hus
  have hus' : us 0 ^ 2 + us 1 ^ 2 = 1 := by simpa [unitVec2, Fin.sum_univ_two] using hus
  have hud' : ud 0 ^ 2 + ud 1 ^ 2 = 1 := by simpa [unitVec2, Fin.sum_univ_two] using hud
  refine ⟨alicePlanar gα gβ, bobPlanar gα gβ,
    alicePlanar_unitVec2 hgα hgβ, bobPlanar_unitVec2 hgα hgβ, ?_⟩
  rw [planar_perturbation_formula μ gα gβ]
  simp only [gα, gβ, rotFwd, rotBy, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc 3 * (1 + μ) * ((us 0 * ud 0 - us 1 * ud 1) ^ 2 - (us 1 * ud 0 + us 0 * ud 1) ^ 2) -
         3 * (1 - μ) * ((ud 0 * us 0 + ud 1 * us 1) ^ 2 - (-ud 1 * us 0 + ud 0 * us 1) ^ 2) +
         12 * ((us 0 * ud 0 - us 1 * ud 1) * (ud 0 * us 0 + ud 1 * us 1) -
               (us 1 * ud 0 + us 0 * ud 1) * (-ud 1 * us 0 + ud 0 * us 1))
      = 12 * (us 0 ^ 2 - us 1 ^ 2) * (ud 0 ^ 2 + ud 1 ^ 2) +
          6 * μ * (us 0 ^ 2 - us 1 ^ 2) * (ud 0 ^ 2 - ud 1 ^ 2) -
          6 * (2 * us 0 * us 1) * (2 * ud 0 * ud 1) := by ring
    _ = 12 * cs + 6 * μ * cs * cd - 6 * ss * sd := by
      rw [hcs_eq, hud', hcd_eq, hss_eq, hsd_eq]; ring

/-- Theorem 4 (Exact Planar Symmetry-Breaking Witness Attainment for All `μ ≥ 0`):
for every `μ ≥ 0`, explicit unit-circle strategies `(a, b) ∈ (S¹)^6 × (S¹)^6` achieve
`quantum2BellVal (icosahedralBellMat μ) a b = planarWitnessCurve μ`. -/
theorem theorem4_planar_witness_attained (μ : ℝ) (hμ : 0 ≤ μ) :
    ∃ (a b : Fin 6 → Fin 2 → ℝ),
      (∀ i, unitVec2 (a i)) ∧
      (∀ j, unitVec2 (b j)) ∧
      quantum2BellVal (icosahedralBellMat μ) a b = planarWitnessCurve μ := by
  by_cases hregime : μ ≤ Real.sqrt 2 - 1
  · have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hμ_lt_one : μ < 1 := by
      have hs2_lt : Real.sqrt 2 < 2 := by nlinarith [hs2_sq, Real.sqrt_nonneg 2]
      linarith
    have h1_pos : 0 < 1 - μ ^ 2 := by nlinarith
    have h5_pos : 0 < 5 - μ ^ 2 := by nlinarith
    have hfac1 : μ ^ 2 + 2 * μ - 1 ≤ 0 := by
      have : (μ + 1) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
        nlinarith [Real.sqrt_nonneg 2]
      linarith
    have hfac2 : μ ^ 2 - 2 * μ - 1 ≤ 0 := by nlinarith
    have hD2_ge4 : 4 ≤ (1 - μ ^ 2) * (5 - μ ^ 2) := by
      have hprod : 0 ≤ (μ ^ 2 + 2 * μ - 1) * (μ ^ 2 - 2 * μ - 1) :=
        mul_nonneg_of_nonpos_of_nonpos hfac1 hfac2
      linarith
    set D : ℝ := Real.sqrt ((1 - μ ^ 2) * (5 - μ ^ 2))
    have hD_sq : D ^ 2 = (1 - μ ^ 2) * (5 - μ ^ 2) := Real.sq_sqrt (by linarith)
    have hD_ge2 : 2 ≤ D := by
      have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
      nlinarith
    have hD_pos : 0 < D := by linarith
    have hD_ne : D ≠ 0 := hD_pos.ne'
    let cs : ℝ := 2 / D
    have hcs_sq_le1 : cs ^ 2 ≤ 1 := by
      dsimp [cs]
      rw [div_pow, div_le_one (by positivity)]
      linarith
    let ss : ℝ := Real.sqrt (1 - cs ^ 2)
    have hss_sq : ss ^ 2 = 1 - cs ^ 2 := Real.sq_sqrt (by linarith)
    have h_sum : cs ^ 2 + ss ^ 2 = 1 := by linarith
    set N : ℝ := Real.sqrt ((1 - μ ^ 2) / (5 - μ ^ 2))
    have hN_pos : 0 < N := Real.sqrt_pos.mpr (div_pos h1_pos h5_pos)
    have hN_ne : N ≠ 0 := hN_pos.ne'
    have hN_sq : N ^ 2 = (1 - μ ^ 2) / (5 - μ ^ 2) :=
      Real.sq_sqrt (div_nonneg h1_pos.le h5_pos.le)
    have halign_sq : (μ * cs) ^ 2 + (-ss) ^ 2 = N ^ 2 := by
      rw [neg_sq, hss_sq, hN_sq]
      dsimp [cs]
      rw [div_pow, hD_sq]
      field_simp [h1_pos.ne', h5_pos.ne']
      rw [hD_sq]
      ring
    let cd : ℝ := (μ * cs) / N
    let sd : ℝ := (-ss) / N
    have h_diff : cd ^ 2 + sd ^ 2 = 1 := by
      dsimp [cd, sd]
      rw [div_pow, div_pow, ← add_div, halign_sq, div_self (pow_ne_zero 2 hN_ne)]
    obtain ⟨a, b, ha, hb, hval⟩ := exists_sum_diff_planar μ cs ss cd sd h_sum h_diff
    refine ⟨a, b, ha, hb, ?_⟩
    rw [hval]
    simp only [planarWitnessCurve, hregime, ↓reduceIte]
    have hND : N * D = 1 - μ ^ 2 := by
      have hND_nn : 0 ≤ N * D := by positivity
      have hND_sq : (N * D) ^ 2 = (1 - μ ^ 2) ^ 2 := by
        rw [mul_pow, hN_sq, hD_sq]
        field_simp [h5_pos.ne']
      have hdiff0 : (N * D - (1 - μ ^ 2)) * (N * D + (1 - μ ^ 2)) = 0 := by
        linear_combination hND_sq
      rcases mul_eq_zero.mp hdiff0 with h1 | h2
      · linarith only [h1]
      · linarith only [h2, hND_nn, h1_pos]
    have hR_eq :
        Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2)) * D = 5 - μ ^ 2 := by
      set Q : ℝ := Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2))
      have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _
      have hQD_nn : 0 ≤ Q * D := mul_nonneg hQ_nn hD_pos.le
      have hQ_sq : Q ^ 2 = (5 - μ ^ 2) / (1 - μ ^ 2) :=
        Real.sq_sqrt (div_nonneg h5_pos.le h1_pos.le)
      have hQD_sq : (Q * D) ^ 2 = (5 - μ ^ 2) ^ 2 := by
        rw [mul_pow, hQ_sq, hD_sq]
        field_simp [h1_pos.ne']
      have hdiff0 : (Q * D - (5 - μ ^ 2)) * (Q * D + (5 - μ ^ 2)) = 0 := by
        linear_combination hQD_sq
      rcases mul_eq_zero.mp hdiff0 with h1 | h2
      · linarith only [h1]
      · linarith only [h2, hQD_nn, h5_pos]
    have hlhs_simpl :
        12 * cs + 6 * μ * cs * cd - 6 * ss * sd = 24 / D + 6 * N := by
      dsimp [cd, sd]
      have : 12 * cs + 6 * μ * cs * (μ * cs / N) - 6 * ss * (-ss / N) =
          12 * cs + 6 * ((μ * cs) ^ 2 + (-ss) ^ 2) / N := by ring
      rw [this, halign_sq]
      dsimp [cs]
      field_simp [hN_ne, hD_ne]
      ring
    rw [hlhs_simpl]
    apply mul_right_cancel₀ hD_ne
    calc (24 / D + 6 * N) * D = 24 + 6 * (N * D) := by field_simp [hD_ne]
      _ = 24 + 6 * (1 - μ ^ 2) := by rw [hND]
      _ = 6 * (5 - μ ^ 2) := by ring
      _ = 6 * (Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2)) * D) := by rw [hR_eq]
      _ = 6 * Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2)) * D := by ring
  · obtain ⟨a, b, ha, hb, hval⟩ :=
      exists_sum_diff_planar μ 1 0 1 0 (by norm_num) (by norm_num)
    refine ⟨a, b, ha, hb, ?_⟩
    rw [hval]
    simp only [planarWitnessCurve, hregime, ↓reduceIte]
    ring

/-- Theorem 4 (Branch Agreement & Scalar Sign Flip at Bifurcation `μ_* = √2 - 1`):
at `μ_* = √2 - 1`, the symmetry-breaking branch `6 √((5 - μ_*^2)/(1 - μ_*^2))` matches the
locked Mercedes-Benz branch `12 + 6 μ_*`, and the bifurcation scalar `2 - 2 √2 + 2 μ`
is `< 0` for `μ < √2 - 1`, `= 0` at `μ = √2 - 1`, and `> 0` for `μ > √2 - 1`. -/
theorem theorem4_bifurcation_at_sqrt2_sub_one (μ : ℝ) :
    6 * Real.sqrt ((5 - (Real.sqrt 2 - 1) ^ 2) / (1 - (Real.sqrt 2 - 1) ^ 2)) =
      12 + 6 * (Real.sqrt 2 - 1) ∧
    (2 - 2 * Real.sqrt 2 + 2 * μ < 0 ↔ μ < Real.sqrt 2 - 1) ∧
    (2 - 2 * Real.sqrt 2 + 2 * μ = 0 ↔ μ = Real.sqrt 2 - 1) ∧
    (0 < 2 - 2 * Real.sqrt 2 + 2 * μ ↔ Real.sqrt 2 - 1 < μ) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by nlinarith [hs2_sq, hs2_pos]
  have hs2_lt2 : Real.sqrt 2 < 2 := by nlinarith [hs2_sq, hs2_pos]
  have hden_pos : 0 < 1 - (Real.sqrt 2 - 1) ^ 2 := by nlinarith [hs2_sq, hs2_gt1, hs2_lt2]
  have hquot :
      (5 - (Real.sqrt 2 - 1) ^ 2) / (1 - (Real.sqrt 2 - 1) ^ 2) =
        (Real.sqrt 2 + 1) ^ 2 := by
    rw [div_eq_iff hden_pos.ne']
    nlinarith [hs2_sq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hquot, Real.sqrt_sq (by linarith : 0 ≤ Real.sqrt 2 + 1)]
    ring
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-! ## Exact Degree-6 Algebraic Ceiling `r_ico^6 - 52 r_ico^4 + 48 r_ico^2 + 16 = 0` -/

private theorem icoCubicT_strictAnti_unit {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) (hlt : t₁ < t₂) :
    icoCubicT t₂ < icoCubicT t₁ := by
  rcases ht₁ with ⟨h10, h11⟩
  rcases ht₂ with ⟨h20, h21⟩
  have hdiff : icoCubicT t₁ - icoCubicT t₂ =
      (t₂ - t₁) * (5 * (1 - t₁ ^ 2 - t₁ * t₂ - t₂ ^ 2) + 5 * (t₁ + t₂)) := by
    simp only [icoCubicT]; ring
  have hquad : t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 < 3 := by
    have ht1_lt1 : t₁ < 1 := lt_of_lt_of_le hlt h21
    nlinarith
  have hfac_pos : 0 < 5 * (1 - t₁ ^ 2 - t₁ * t₂ - t₂ ^ 2) + 5 * (t₁ + t₂) := by
    have hid : 5 * (1 - t₁ ^ 2 - t₁ * t₂ - t₂ ^ 2) + 5 * (t₁ + t₂) =
        5 * ((1 - t₁) + t₁ * (1 - t₂) + t₁ * (1 - t₁) + t₂ * (1 - t₂)) := by ring
    rw [hid]
    have ht1_lt1 : t₁ < 1 := lt_of_lt_of_le hlt h21
    have h_a : 0 < 1 - t₁ := by linarith
    have h_b : 0 ≤ t₁ * (1 - t₂) := mul_nonneg h10 (by linarith)
    have h_c : 0 ≤ t₁ * (1 - t₁) := mul_nonneg h10 (by linarith)
    have h_d : 0 ≤ t₂ * (1 - t₂) := mul_nonneg h20 (by linarith)
    linarith
  have : 0 < icoCubicT t₁ - icoCubicT t₂ := by
    rw [hdiff]
    exact mul_pos (by linarith) hfac_pos
  linarith

private theorem exists_unique_tOpt :
    ∃ t₀ : ℝ, t₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      (17478885 / 100000000 : ℝ) < t₀ ∧ t₀ < (17478886 / 100000000 : ℝ) ∧
      icoCubicT t₀ = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, icoCubicT t = 0 → t = t₀) := by
  let a : ℝ := 17478885 / 100000000
  let b : ℝ := 17478886 / 100000000
  have hab : a ≤ b := by norm_num [a, b]
  have hfa : 0 < icoCubicT a := by norm_num [icoCubicT, a]
  have hfb : icoCubicT b < 0 := by norm_num [icoCubicT, b]
  have hcont : ContinuousOn (fun t => -icoCubicT t) (Set.Icc a b) := by
    unfold icoCubicT
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (-icoCubicT a) (-icoCubicT b) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨t₀, ht₀_ab, ht₀_neg⟩ := intermediate_value_Icc hab hcont hmem
  have ht₀_zero : icoCubicT t₀ = 0 := by linarith
  have ht₀_gt_a : a < t₀ := by
    rcases lt_or_eq_of_le ht₀_ab.1 with hlt | rfl
    · exact hlt
    · linarith
  have ht₀_lt_b : t₀ < b := by
    rcases lt_or_eq_of_le ht₀_ab.2 with hlt | rfl
    · exact hlt
    · linarith
  have ht₀_unit : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [show (0 : ℝ) < a by norm_num [a]],
     by linarith [show b < (1 : ℝ) by norm_num [b]]⟩
  refine ⟨t₀, ht₀_unit, ht₀_gt_a, ht₀_lt_b, ht₀_zero, ?_⟩
  intro t ht hzero
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have := icoCubicT_strictAnti_unit ht ht₀_unit hlt
    linarith
  · rfl
  · have := icoCubicT_strictAnti_unit ht₀_unit ht hgt
    linarith

/-- Theorem 4 (Exact Degree-6 Algebraic Ceiling Across the Entire Icosahedral Family `M_μ`):
there exists a unique root `r_ico ∈ [1, 5]` of `icoDegree6Poly r = r^6 - 52 r^4 + 48 r^2 + 16 = 0`,
lying strictly in `(1098251 / 1000000, 1098252 / 1000000)`, such that for every `μ ≥ 0`, every
planar bound `HasPlanarBound (icosahedralBellMat μ) B₂`, and every spatial configuration
`u, v : Fin 6 → Fin 3 → ℝ` on `S^2`, `quantum3BellVal (icosahedralBellMat μ) u v ≤ r_ico * B₂`
(formalizing the universal upper ceiling only; algebraic equality between `6 (√5 + μ)` and `r_ico * planarWitnessCurve μ` at `μ_opt = √5 t_opt` is noted outside the exported theorem signature). -/
theorem theorem4_degree6_ceiling :
    ∃ r_ico : ℝ,
      r_ico ∈ Set.Icc (1 : ℝ) 5 ∧
      (1098251 / 1000000 : ℝ) < r_ico ∧
      r_ico < (1098252 / 1000000 : ℝ) ∧
      icoDegree6Poly r_ico = 0 ∧
      (∀ r ∈ Set.Icc (1 : ℝ) 5, icoDegree6Poly r = 0 → r = r_ico) ∧
      (∀ (μ B₂ : ℝ) (u v : Fin 6 → Fin 3 → ℝ),
        0 ≤ μ →
        HasPlanarBound (icosahedralBellMat μ) B₂ →
        (∀ i, unitVec3 (u i)) →
        (∀ j, unitVec3 (v j)) →
        quantum3BellVal (icosahedralBellMat μ) u v ≤ r_ico * B₂) := by
  obtain ⟨t₀, ht₀_unit, ht₀_lo, ht₀_hi, ht₀_cubic, _⟩ := exists_unique_tOpt
  set R₀ : ℝ := 15 * t₀ ^ 2 + 10 * t₀ - 1
  have hR₀_lo : (1098251 / 1000000 : ℝ) ^ 2 < R₀ := by
    dsimp [R₀]; nlinarith [ht₀_lo]
  have hR₀_hi : R₀ < (1098252 / 1000000 : ℝ) ^ 2 := by
    dsimp [R₀]; nlinarith [ht₀_hi, ht₀_lo]
  have hR₀_pos : 0 < R₀ := by nlinarith [hR₀_lo]
  set r_ico : ℝ := Real.sqrt R₀
  have hr_nn : 0 ≤ r_ico := Real.sqrt_nonneg R₀
  have hr_sq : r_ico ^ 2 = R₀ := Real.sq_sqrt hR₀_pos.le
  have hr_lo : (1098251 / 1000000 : ℝ) < r_ico := by nlinarith [hr_sq, hR₀_lo, hr_nn]
  have hr_hi : r_ico < (1098252 / 1000000 : ℝ) := by nlinarith [hr_sq, hR₀_hi, hr_nn]
  have hr_mem : r_ico ∈ Set.Icc (1 : ℝ) 5 := ⟨by linarith, by linarith⟩
  have hpoly_R₀ : R₀ ^ 3 - 52 * R₀ ^ 2 + 48 * R₀ + 16 = 0 := by
    have hfactor : R₀ ^ 3 - 52 * R₀ ^ 2 + 48 * R₀ + 16 = 0 := by
      dsimp [R₀, icoCubicT] at ht₀_cubic ⊢
      linear_combination
        (675 * t₀ ^ 3 + 2025 * t₀ ^ 2 + 1125 * t₀ - 85) * ht₀_cubic
    exact hfactor
  have hr_poly : icoDegree6Poly r_ico = 0 := by
    have : icoDegree6Poly r_ico = R₀ ^ 3 - 52 * R₀ ^ 2 + 48 * R₀ + 16 := by
      simp only [icoDegree6Poly]
      calc r_ico ^ 6 - 52 * r_ico ^ 4 + 48 * r_ico ^ 2 + 16
          = (r_ico ^ 2) ^ 3 - 52 * (r_ico ^ 2) ^ 2 + 48 * (r_ico ^ 2) + 16 := by ring
        _ = R₀ ^ 3 - 52 * R₀ ^ 2 + 48 * R₀ + 16 := by rw [hr_sq]
    rw [this, hpoly_R₀]
  have huniq : ∀ r ∈ Set.Icc (1 : ℝ) 5, icoDegree6Poly r = 0 → r = r_ico := by
    intro r ⟨hr1, hr5⟩ hr0
    set R : ℝ := r ^ 2
    have hR1 : 1 ≤ R := by dsimp [R]; nlinarith
    have hR25 : R ≤ 25 := by dsimp [R]; nlinarith
    have hR₀_1 : 1 ≤ R₀ := by nlinarith [hR₀_lo]
    have hR₀_25 : R₀ ≤ 25 := by nlinarith [hR₀_hi]
    have hR_poly : R ^ 3 - 52 * R ^ 2 + 48 * R + 16 = 0 := by
      have : R ^ 3 - 52 * R ^ 2 + 48 * R + 16 = icoDegree6Poly r := by
        simp only [icoDegree6Poly, R]; ring
      rw [this, hr0]
    have hdiff : (R - R₀) * (R ^ 2 + R * R₀ + R₀ ^ 2 - 52 * (R + R₀) + 48) = 0 := by
      linear_combination hR_poly - hpoly_R₀
    have hquad_neg : R ^ 2 + R * R₀ + R₀ ^ 2 - 52 * (R + R₀) + 48 < 0 := by
      -- Since 1 ≤ R ≤ 25 and 1 ≤ R₀ ≤ 2.0, R^2 ≤ 25 R, R*R₀ ≤ 2 R, R₀^2 ≤ 2 R₀:
      have hR₀_lt2 : R₀ < 2 := by nlinarith [hR₀_hi]
      nlinarith
    have hR_eq : R = R₀ := by
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · linarith
      · linarith
    have : (r - r_ico) * (r + r_ico) = 0 := by
      calc (r - r_ico) * (r + r_ico) = r ^ 2 - r_ico ^ 2 := by ring
        _ = R - R₀ := by dsimp [R]; rw [hr_sq]
        _ = 0 := by linarith only [hR_eq]
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith only [h1]
    · linarith only [h2, hr1, hr_nn]
  refine ⟨r_ico, hr_mem, hr_lo, hr_hi, hr_poly, huniq, ?_⟩
  intro μ B₂ u v hμ hB₂ hu hv
  have htsir := theorem2_spatial_tsirelson_bound μ hμ u v hu hv
  obtain ⟨aw, bw, haw, hbw, hwit⟩ := theorem4_planar_witness_attained μ hμ
  have hB₂_ge_wit : planarWitnessCurve μ ≤ B₂ := by
    rw [← hwit]
    exact hB₂ aw bw haw hbw
  suffices hcurve : 6 * (Real.sqrt 5 + μ) ≤ r_ico * planarWitnessCurve μ by
    have hr_pos : 0 < r_ico := by linarith only [hr_lo]
    have hmul_le : r_ico * planarWitnessCurve μ ≤ r_ico * B₂ :=
      mul_le_mul_of_nonneg_left hB₂_ge_wit hr_pos.le
    linarith only [htsir, hcurve, hmul_le]
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases hregime : μ ≤ Real.sqrt 2 - 1
  · simp only [planarWitnessCurve, hregime, ↓reduceIte]
    set t : ℝ := μ / Real.sqrt 5
    have ht_nn : 0 ≤ t := div_nonneg hμ hs5_pos.le
    have hμ_eq : μ = Real.sqrt 5 * t := by dsimp [t]; field_simp [hs5_pos.ne']
    have h1_5t2_pos : 0 < 1 - μ ^ 2 := by
      have hs2_lt2 : Real.sqrt 2 < 2 := by nlinarith [hs2_sq, hs2_pos]
      nlinarith [hμ, hregime, hs2_lt2]
    have h5_mu2_pos : 0 < 5 - μ ^ 2 := by linarith only [h1_5t2_pos]
    have hkey_ident :
        R₀ * (1 - t) - (1 + t) * (1 - 5 * t ^ 2) =
          5 * (t - t₀) ^ 2 * (t + 2 * t₀ + 1) - 2 * icoCubicT t₀ := by
      dsimp [R₀, icoCubicT]; ring
    rw [ht₀_cubic] at hkey_ident
    have hkey_nonneg : (1 + t) * (1 - 5 * t ^ 2) ≤ R₀ * (1 - t) := by
      have hpos_lin : 0 < t + 2 * t₀ + 1 := by linarith only [ht_nn, ht₀_lo]
      have hsq_nn : 0 ≤ 5 * (t - t₀) ^ 2 * (t + 2 * t₀ + 1) := by positivity
      linarith only [hkey_ident, hsq_nn]
    have h5t2_eq : 5 * t ^ 2 = μ ^ 2 := by
      calc 5 * t ^ 2 = Real.sqrt 5 ^ 2 * t ^ 2 := by rw [hs5_sq]
        _ = (Real.sqrt 5 * t) ^ 2 := by ring
        _ = μ ^ 2 := by rw [← hμ_eq]
    have hsq_bound :
        (6 * (Real.sqrt 5 + μ)) ^ 2 ≤
          (r_ico * (6 * Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2)))) ^ 2 := by
      have hsqrt_sq :
          Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2)) ^ 2 = (5 - μ ^ 2) / (1 - μ ^ 2) :=
        Real.sq_sqrt (div_nonneg h5_mu2_pos.le h1_5t2_pos.le)
      have hrhs_sq :
          (r_ico * (6 * Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2)))) ^ 2 =
            36 * R₀ * ((5 - μ ^ 2) / (1 - μ ^ 2)) := by
        calc (r_ico * (6 * Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2)))) ^ 2
            = 36 * r_ico ^ 2 * Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2)) ^ 2 := by ring
          _ = 36 * R₀ * ((5 - μ ^ 2) / (1 - μ ^ 2)) := by rw [hr_sq, hsqrt_sq]
      have hlhs_sq :
          (6 * (Real.sqrt 5 + μ)) ^ 2 = 36 * 5 * (1 + t) ^ 2 := by
        rw [hμ_eq]
        calc (6 * (Real.sqrt 5 + Real.sqrt 5 * t)) ^ 2
            = 36 * Real.sqrt 5 ^ 2 * (1 + t) ^ 2 := by ring
          _ = 36 * 5 * (1 + t) ^ 2 := by rw [hs5_sq]
      rw [hlhs_sq, hrhs_sq]
      have hdiv_eq : 36 * R₀ * ((5 - μ ^ 2) / (1 - μ ^ 2)) =
          (36 * R₀ * (5 - μ ^ 2)) / (1 - μ ^ 2) := by ring
      rw [hdiv_eq, le_div_iff₀ h1_5t2_pos]
      have h5_sub : 5 - μ ^ 2 = 5 * (1 - t) * (1 + t) := by
        rw [← h5t2_eq]; ring
      have h1_sub : 1 - μ ^ 2 = 1 - 5 * t ^ 2 := by rw [h5t2_eq]
      rw [h5_sub, h1_sub]
      have h180_nn : 0 ≤ 180 * (1 + t) := by linarith only [ht_nn]
      have hmul_key := mul_le_mul_of_nonneg_left hkey_nonneg h180_nn
      calc 36 * 5 * (1 + t) ^ 2 * (1 - 5 * t ^ 2)
          = 180 * (1 + t) * ((1 + t) * (1 - 5 * t ^ 2)) := by ring
        _ ≤ 180 * (1 + t) * (R₀ * (1 - t)) := hmul_key
        _ = 36 * R₀ * (5 * (1 - t) * (1 + t)) := by ring
    have hrhs_nn : 0 ≤ r_ico * (6 * Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2))) := by positivity
    by_contra hlt
    have hgt : r_ico * (6 * Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2))) < 6 * (Real.sqrt 5 + μ) :=
      lt_of_not_ge hlt
    have hsum_pos :
        0 < 6 * (Real.sqrt 5 + μ) + r_ico * (6 * Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2))) := by
      linarith only [hs5_pos, hμ, hrhs_nn]
    have hdiff_pos :
        0 < (6 * (Real.sqrt 5 + μ) - r_ico * (6 * Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2)))) *
            (6 * (Real.sqrt 5 + μ) + r_ico * (6 * Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2)))) :=
      mul_pos (sub_pos.mpr hgt) hsum_pos
    have hdiff_eq :
        (6 * (Real.sqrt 5 + μ) - r_ico * (6 * Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2)))) *
            (6 * (Real.sqrt 5 + μ) + r_ico * (6 * Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2)))) =
          (6 * (Real.sqrt 5 + μ)) ^ 2 -
            (r_ico * (6 * Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2)))) ^ 2 := by ring
    linarith only [hsq_bound, hdiff_pos, hdiff_eq]
  · simp only [planarWitnessCurve, hregime, ↓reduceIte]
    have hμ_gt : Real.sqrt 2 - 1 < μ := lt_of_not_ge hregime
    have hs5_lt : Real.sqrt 5 < 22361 / 10000 := by
      nlinarith [hs5_sq, hs5_pos]
    have hs2_gt : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
      nlinarith [hs2_sq, hs2_pos]
    have hstep1 : 6 * (Real.sqrt 5 + μ) ≤ (1098 / 1000 : ℝ) * (12 + 6 * μ) := by
      linarith only [hμ_gt, hs5_lt, hs2_gt]
    have hpos_12 : 0 ≤ 12 + 6 * μ := by linarith only [hμ]
    have hstep2 : (1098 / 1000 : ℝ) * (12 + 6 * μ) ≤ r_ico * (12 + 6 * μ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hr_lo]) hpos_12
    linarith only [hstep1, hstep2]

end IcosahedralGrothendieck
