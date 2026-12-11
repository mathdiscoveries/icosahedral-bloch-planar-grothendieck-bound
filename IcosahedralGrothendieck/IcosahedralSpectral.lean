/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import IcosahedralGrothendieck.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorems 2 & 3: Universal Icosahedral Tsirelson Bound (`d ≥ 1`) & Exact Classical LHV Curve

Formalizes:
1. Conference properties of `seidelS`: `seidelSᵀ = seidelS` and `seidelS * seidelS = 5 • 1`.
2. **Theorem 2:** Exact matrix-square identity
   `((√5 + μ)^2) • 1 - M_μ^2 = (μ / √5) • ((√5 • 1 - S)^2)`, universal upper bound
   `quantumDBellVal (icosahedralBellMat μ) u v ≤ 6 * (√5 + μ)` across all dimensions `d ≥ 1`
   and `μ ≥ 0`, and exact algebraic attainment in every dimension `d ≥ 3` (via explicit
   trig-free icosahedral Bloch vectors in `ℝ^3` padded with zeros).
3. **Theorem 3:** Exact classical LHV curve `SDP_1(S + μ I_6) = max 12 (10 + 6 μ)` for all
   `μ ≥ 0`, phase transition at `μ = 1 / 3`, and specialization `SDP_1(5 S + 2 I_6) = 62`.
-/

@[expose] public section

namespace IcosahedralGrothendieck

/-- Symmetry `Sᵀ = S` of the `6 × 6` Seidel conference matrix. -/
theorem seidelS_transpose : seidelS.transpose = seidelS := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [seidelS]

/-- Conference identity `S^2 = 5 I_6` of the `6 × 6` Seidel matrix. -/
theorem seidelS_sq : seidelS * seidelS = (5 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [seidelS, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num

/-- Theorem 2 (Matrix-Square SOS Identity):
`((√5 + μ)^2) I_6 - (S + μ I_6)^2 = (μ / √5) (√5 I_6 - S)^2`. -/
theorem theorem2_matrix_square_identity (μ : ℝ) :
    ((Real.sqrt 5 + μ) ^ 2) • (1 : Matrix (Fin 6) (Fin 6) ℝ) -
        icosahedralBellMat μ * icosahedralBellMat μ =
      (μ / Real.sqrt 5) •
        ((Real.sqrt 5 • (1 : Matrix (Fin 6) (Fin 6) ℝ) - seidelS) *
          (Real.sqrt 5 • (1 : Matrix (Fin 6) (Fin 6) ℝ) - seidelS)) := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_ne : Real.sqrt 5 ≠ 0 := hs5_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [icosahedralBellMat, seidelS, Matrix.mul_apply, Fin.sum_univ_six]
      field_simp [hs5_ne]
      try nlinarith [hs5]

/-- Coordinatewise quadratic inequality underlying Theorem 2: for any `x, y : Fin 6 → ℝ` and
`μ ≥ 0`, `2 * ∑_{i,j} (M_μ)_{ij} x_i y_j ≤ (√5 + μ) * (∑_i x_i^2 + ∑_j y_j^2)`. -/
private theorem coord_icosahedral_quad_bound (μ : ℝ) (hμ : 0 ≤ μ) (x y : Fin 6 → ℝ) :
    2 * (∑ i : Fin 6, ∑ j : Fin 6, icosahedralBellMat μ i j * (x i * y j)) ≤
      (Real.sqrt 5 + μ) * ((∑ i : Fin 6, (x i) ^ 2) + (∑ j : Fin 6, (y j) ^ 2)) := by
  set s5 : ℝ := Real.sqrt 5
  have hs5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  set c : ℝ := s5 + μ
  have hc_pos : 0 < c := by linarith
  have hprod_pos : 0 < s5 * c := mul_pos hs5_pos hc_pos
  let z : Fin 6 → ℝ := fun i => ∑ j : Fin 6, icosahedralBellMat μ i j * y j
  let w : Fin 6 → ℝ := fun i =>
    ∑ j : Fin 6, (s5 * (if i = j then 1 else 0) - seidelS i j) * y j
  have hdiff_ident :
      (s5 * c) *
        (c * ((∑ i : Fin 6, (x i) ^ 2) + (∑ j : Fin 6, (y j) ^ 2)) -
          2 * (∑ i : Fin 6, ∑ j : Fin 6, icosahedralBellMat μ i j * (x i * y j))) =
      s5 * (∑ i : Fin 6, (c * x i - z i) ^ 2) + μ * (∑ i : Fin 6, (w i) ^ 2) := by
    simp only [c, z, w, icosahedralBellMat, seidelS, Fin.sum_univ_six,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
    norm_num
    linear_combination
      ((s5 + μ) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2)) * hs5_sq
  have hrhs_nonneg :
      0 ≤ s5 * (∑ i : Fin 6, (c * x i - z i) ^ 2) + μ * (∑ i : Fin 6, (w i) ^ 2) := by
    have hsq1 : 0 ≤ ∑ i : Fin 6, (c * x i - z i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq2 : 0 ≤ ∑ i : Fin 6, (w i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hprod_nonneg :
      0 ≤ (s5 * c) *
        (c * ((∑ i : Fin 6, (x i) ^ 2) + (∑ j : Fin 6, (y j) ^ 2)) -
          2 * (∑ i : Fin 6, ∑ j : Fin 6, icosahedralBellMat μ i j * (x i * y j))) := by
    rw [hdiff_ident]
    exact hrhs_nonneg
  have hinner :
      0 ≤ c * ((∑ i : Fin 6, (x i) ^ 2) + (∑ j : Fin 6, (y j) ^ 2)) -
          2 * (∑ i : Fin 6, ∑ j : Fin 6, icosahedralBellMat μ i j * (x i * y j)) :=
    nonneg_of_mul_nonneg_right hprod_nonneg hprod_pos
  linarith

/-- Theorem 2 (Universal Tsirelson Upper Bound across All Dimensions `d ≥ 1`):
for every dimension `d : ℕ`, every `μ ≥ 0`, and all unit vectors `u, v : Fin 6 → Fin d → ℝ`,
`quantumDBellVal (icosahedralBellMat μ) u v ≤ 6 * (√5 + μ)`. -/
theorem theorem2_universal_tsirelson_upper (d : ℕ) (μ : ℝ) (hμ : 0 ≤ μ)
    (u v : Fin 6 → Fin d → ℝ) (hu : ∀ i, unitVecD (u i)) (hv : ∀ j, unitVecD (v j)) :
    quantumDBellVal (icosahedralBellMat μ) u v ≤ 6 * (Real.sqrt 5 + μ) := by
  have hswap :
      quantumDBellVal (icosahedralBellMat μ) u v =
        ∑ k : Fin d, ∑ i : Fin 6, ∑ j : Fin 6,
          icosahedralBellMat μ i j * (u i k * v j k) := by
    calc quantumDBellVal (icosahedralBellMat μ) u v
        = ∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin d,
            icosahedralBellMat μ i j * (u i k * v j k) := by
          simp only [quantumDBellVal, dotD, Finset.mul_sum]
      _ = ∑ i : Fin 6, ∑ k : Fin d, ∑ j : Fin 6,
            icosahedralBellMat μ i j * (u i k * v j k) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin d, ∑ i : Fin 6, ∑ j : Fin 6,
            icosahedralBellMat μ i j * (u i k * v j k) := Finset.sum_comm
  have hsum2 :
      2 * quantumDBellVal (icosahedralBellMat μ) u v ≤
        ∑ k : Fin d, (Real.sqrt 5 + μ) *
          ((∑ i : Fin 6, (u i k) ^ 2) + (∑ j : Fin 6, (v j k) ^ 2)) := by
    rw [hswap, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => coord_icosahedral_quad_bound μ hμ (fun i => u i k) (fun j => v j k)
  have hnorm_u : (∑ k : Fin d, ∑ i : Fin 6, (u i k) ^ 2) = 6 := by
    rw [Finset.sum_comm]
    have : (∑ i : Fin 6, ∑ k : Fin d, (u i k) ^ 2) = ∑ _i : Fin 6, (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ => hu i
    rw [this]
    norm_num
  have hnorm_v : (∑ k : Fin d, ∑ j : Fin 6, (v j k) ^ 2) = 6 := by
    rw [Finset.sum_comm]
    have : (∑ j : Fin 6, ∑ k : Fin d, (v j k) ^ 2) = ∑ _j : Fin 6, (1 : ℝ) :=
      Finset.sum_congr rfl fun j _ => hv j
    rw [this]
    norm_num
  have hrhs :
      (∑ k : Fin d, (Real.sqrt 5 + μ) *
        ((∑ i : Fin 6, (u i k) ^ 2) + (∑ j : Fin 6, (v j k) ^ 2))) =
      12 * (Real.sqrt 5 + μ) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hnorm_u, hnorm_v]
    ring
  linarith

private noncomputable def icoNumAux (s5 q1 q2 : ℝ) (i : Fin 6) : Fin 3 → ℝ :=
  let c1 := (s5 - 1) / 4
  let c2 := (-s5 - 1) / 4
  match i with
  | 0 => ![0, 0, s5]
  | 1 => ![2, 0, 1]
  | 2 => ![2 * c1, 2 * q1, 1]
  | 3 => ![2 * c2, 2 * q2, 1]
  | 4 => ![2 * c2, -(2 * q2), 1]
  | 5 => ![2 * c1, -(2 * q1), 1]

/-- Explicit algebraic 3D icosahedral Bloch unit vectors (zero trigonometric functions). -/
private noncomputable def icoVec3 (i : Fin 6) (k : Fin 3) : ℝ :=
  let s5 := Real.sqrt 5
  let q1 := Real.sqrt (10 + 2 * s5) / 4
  let q2 := Real.sqrt (10 - 2 * s5) / 4
  icoNumAux s5 q1 q2 i k / s5

private theorem icoVec3_gram (i j : Fin 6) :
    dot3 (icoVec3 i) (icoVec3 j) =
      (if i = j then (1 : ℝ) else 0) + seidelS i j / Real.sqrt 5 := by
  set s5 : ℝ := Real.sqrt 5
  have hs5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_ne : s5 ≠ 0 := hs5_pos.ne'
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h10_pos : 0 ≤ 10 + 2 * s5 := by linarith
  have h10_neg : 0 ≤ 10 - 2 * s5 := by nlinarith [hs5_sq, hs5_pos]
  set q1 : ℝ := Real.sqrt (10 + 2 * s5) / 4
  set q2 : ℝ := Real.sqrt (10 - 2 * s5) / 4
  have hq1_nonneg : 0 ≤ q1 := by positivity
  have hq2_nonneg : 0 ≤ q2 := by positivity
  have hq1_sq : q1 ^ 2 = (10 + 2 * s5) / 16 := by
    dsimp [q1]
    rw [div_pow, Real.sq_sqrt h10_pos]
    norm_num
  have hq2_sq : q2 ^ 2 = (10 - 2 * s5) / 16 := by
    dsimp [q2]
    rw [div_pow, Real.sq_sqrt h10_neg]
    norm_num
  have hq12 : q1 * q2 = s5 / 4 := by
    have hprod_sq : (q1 * q2) ^ 2 = (s5 / 4) ^ 2 := by
      calc (q1 * q2) ^ 2 = q1 ^ 2 * q2 ^ 2 := by ring
        _ = ((10 + 2 * s5) / 16) * ((10 - 2 * s5) / 16) := by rw [hq1_sq, hq2_sq]
        _ = (100 - 4 * s5 ^ 2) / 256 := by ring
        _ = 80 / 256 := by rw [hs5_sq]; norm_num
        _ = 5 / 16 := by norm_num
        _ = (s5 / 4) ^ 2 := by rw [div_pow, hs5_sq]; norm_num
    have hsum_pos : 0 < q1 * q2 + s5 / 4 := by
      have : 0 ≤ q1 * q2 := mul_nonneg hq1_nonneg hq2_nonneg
      linarith
    nlinarith [hprod_sq, hsum_pos]
  have hpair : ∀ a b : ℝ, (2 * a) * (2 * b) = 4 * (a * b) := fun a b => by ring
  have h11 : q1 * q1 = (10 + 2 * s5) / 16 := by linear_combination hq1_sq
  have h22 : q2 * q2 = (10 - 2 * s5) / 16 := by linear_combination hq2_sq
  have h21 : q2 * q1 = s5 / 4 := by linear_combination hq12
  have hnum :
      dot3 (icoNumAux s5 q1 q2 i) (icoNumAux s5 q1 q2 j) =
        if i = j then 5 else s5 * seidelS i j := by
    have hs5_sq' : Real.sqrt 5 ^ 2 = 5 := hs5_sq
    fin_cases i <;> fin_cases j
    all_goals simp [icoNumAux, dot3, seidelS, Fin.sum_univ_three, hpair, h11, h22, hq12, h21]
    all_goals try dsimp only [s5]
    all_goals try norm_num
    all_goals (try ring_nf; try (rw [hs5_sq']; ring))
  have hdiv :
      dot3 (icoVec3 i) (icoVec3 j) =
        dot3 (icoNumAux s5 q1 q2 i) (icoNumAux s5 q1 q2 j) / 5 := by
    simp only [dot3, icoVec3, Fin.sum_univ_three]
    have hs5_2 : s5 * s5 = 5 := by linear_combination hs5_sq
    calc (icoNumAux s5 q1 q2 i 0 / s5) * (icoNumAux s5 q1 q2 j 0 / s5) +
          (icoNumAux s5 q1 q2 i 1 / s5) * (icoNumAux s5 q1 q2 j 1 / s5) +
          (icoNumAux s5 q1 q2 i 2 / s5) * (icoNumAux s5 q1 q2 j 2 / s5)
        = (icoNumAux s5 q1 q2 i 0 * icoNumAux s5 q1 q2 j 0 +
            icoNumAux s5 q1 q2 i 1 * icoNumAux s5 q1 q2 j 1 +
            icoNumAux s5 q1 q2 i 2 * icoNumAux s5 q1 q2 j 2) / (s5 * s5) := by
          field_simp [hs5_ne]
      _ = (icoNumAux s5 q1 q2 i 0 * icoNumAux s5 q1 q2 j 0 +
            icoNumAux s5 q1 q2 i 1 * icoNumAux s5 q1 q2 j 1 +
            icoNumAux s5 q1 q2 i 2 * icoNumAux s5 q1 q2 j 2) / 5 := by
          rw [hs5_2]
  rw [hdiv, hnum]
  by_cases hij : i = j
  · subst hij
    have hdiag : seidelS i i = 0 := by fin_cases i <;> simp [seidelS]
    simp [hdiag]
  · simp only [hij, ↓reduceIte, zero_add]
    calc s5 * seidelS i j / 5
        = s5 * seidelS i j / (s5 ^ 2) := by rw [hs5_sq]
      _ = seidelS i j / s5 := by field_simp [hs5_ne]

/-- Theorem 2 (Exact Attainment for Every Dimension `d ≥ 3`):
for every `d ≥ 3` and every `μ ∈ ℝ`, there exist unit vectors `u, v : Fin 6 → Fin d → ℝ`
achieving `quantumDBellVal (icosahedralBellMat μ) u v = 6 * (√5 + μ)`. -/
theorem theorem2_universal_tsirelson_attained (d : ℕ) (hd : 3 ≤ d) (μ : ℝ) :
    ∃ (u v : Fin 6 → Fin d → ℝ),
      (∀ i, unitVecD (u i)) ∧
      (∀ j, unitVecD (v j)) ∧
      quantumDBellVal (icosahedralBellMat μ) u v = 6 * (Real.sqrt 5 + μ) := by
  let emb : (Fin 3 → ℝ) → (Fin d → ℝ) := fun w k =>
    if hk : k.1 < 3 then w ⟨k.1, hk⟩ else 0
  have hemb_dot : ∀ w z : Fin 3 → ℝ, dotD (emb w) (emb z) = dot3 w z := by
    intro w z
    let k0 : Fin d := ⟨0, by omega⟩
    let k1 : Fin d := ⟨1, by omega⟩
    let k2 : Fin d := ⟨2, by omega⟩
    let s3 : Finset (Fin d) := {k0, k1, k2}
    have h012 : k0 ∉ ({k1, k2} : Finset (Fin d)) := by
      simp [k0, k1, k2, Fin.ext_iff]
    have h12 : k1 ∉ ({k2} : Finset (Fin d)) := by
      simp [k1, k2, Fin.ext_iff]
    simp only [dotD, dot3]
    have hsub : (∑ k : Fin d, emb w k * emb z k) = ∑ k ∈ s3, emb w k * emb z k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ s3) ?_
      intro k _ hk_not
      have hk3 : ¬ k.1 < 3 := by
        intro hklt
        apply hk_not
        have hcases : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · simp [s3, k0, Fin.ext_iff, h0]
        · simp [s3, k1, Fin.ext_iff, h1]
        · simp [s3, k2, Fin.ext_iff, h2]
      simp [emb, hk3]
    rw [hsub]
    dsimp [s3]
    rw [Finset.sum_insert h012, Finset.sum_insert h12, Finset.sum_singleton, Fin.sum_univ_three]
    dsimp [emb, k0, k1, k2]
    ring
  refine ⟨fun i => emb (icoVec3 i), fun i => emb (icoVec3 i), ?_, ?_, ?_⟩
  · intro i
    have h := hemb_dot (icoVec3 i) (icoVec3 i)
    simp only [unitVecD, dotD] at h ⊢
    have hg := icoVec3_gram i i
    have hdiag : seidelS i i = 0 := by fin_cases i <;> simp [seidelS]
    simp [hdiag] at hg
    simpa [dot3, sq] using h.trans hg
  · intro j
    have h := hemb_dot (icoVec3 j) (icoVec3 j)
    simp only [unitVecD, dotD] at h ⊢
    have hg := icoVec3_gram j j
    have hdiag : seidelS j j = 0 := by fin_cases j <;> simp [seidelS]
    simp [hdiag] at hg
    simpa [dot3, sq] using h.trans hg
  · simp only [quantumDBellVal, hemb_dot, icoVec3_gram]
    set s5 : ℝ := Real.sqrt 5
    have hs5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
    have hs5_ne : s5 ≠ 0 := hs5_pos.ne'
    have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    simp [icosahedralBellMat, seidelS, Fin.sum_univ_six]
    field_simp [hs5_ne]
    nlinarith [hs5_sq]

/-- Specialization of Theorem 2 to `d = 3` (`quantum3BellVal`). -/
theorem theorem2_spatial_tsirelson_bound (μ : ℝ) (hμ : 0 ≤ μ)
    (u v : Fin 6 → Fin 3 → ℝ) (hu : ∀ i, unitVec3 (u i)) (hv : ∀ j, unitVec3 (v j)) :
    quantum3BellVal (icosahedralBellMat μ) u v ≤ 6 * (Real.sqrt 5 + μ) :=
  theorem2_universal_tsirelson_upper 3 μ hμ u v hu hv

/-! ## Theorem 3: Exact Classical LHV Bound `SDP_1(S + μ I_6) = max 12 (10 + 6 μ)` -/

private def signInt (b : Bool) : ℤ :=
  if b then 1 else -1

private def seidelIntEntry (i j : Fin 6) : ℤ :=
  (![ ![0, 1, 1, 1, 1, 1],
      ![1, 0, 1, -1, -1, 1],
      ![1, 1, 0, 1, -1, -1],
      ![1, -1, 1, 0, 1, -1],
      ![1, -1, -1, 1, 0, 1],
      ![1, 1, -1, -1, 1, 0] ] : Fin 6 → Fin 6 → ℤ) i j

private def sumFin6Int (f : Fin 6 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

private def seidelIntForm (a b : Fin 6 → Bool) : ℤ :=
  sumFin6Int fun i => sumFin6Int fun j => seidelIntEntry i j * signInt (a i) * signInt (b j)

private def diagIntForm (a b : Fin 6 → Bool) : ℤ :=
  sumFin6Int fun i => signInt (a i) * signInt (b i)

private def lhvParetoOk (a b : Fin 6 → Bool) : Bool :=
  let d := diagIntForm a b
  let s := seidelIntForm a b
  (decide (d ≤ 0) && decide (s ≤ 12)) ||
  (decide (d = 2) && decide (s ≤ 10)) ||
  (decide (d = 4) && decide (s ≤ 8)) ||
  (decide (d = 6) && decide (s ≤ 10))

private def allVecBool : (n : ℕ) → ((Fin n → Bool) → Bool) → Bool
  | 0, p => p ![]
  | n + 1, p =>
    allVecBool n (fun v => p (Fin.cons false v)) &&
    allVecBool n (fun v => p (Fin.cons true v))

private theorem allVecBool_iff :
    ∀ (n : ℕ) (p : (Fin n → Bool) → Bool), allVecBool n p = true ↔ ∀ v : Fin n → Bool, p v = true
  | 0, p => by
    constructor
    · intro hp v
      have hv : v = ![] := by ext i; exact Fin.elim0 i
      rwa [hv]
    · intro h
      exact h ![]
  | n + 1, p => by
    simp only [allVecBool, Bool.and_eq_true, allVecBool_iff n]
    constructor
    · rintro ⟨hf, ht⟩ v
      have hv := Fin.cons_self_tail v
      rw [← hv]
      cases v 0
      · exact hf (Fin.tail v)
      · exact ht (Fin.tail v)
    · intro h
      exact ⟨fun v => h (Fin.cons false v), fun v => h (Fin.cons true v)⟩

private theorem lhvPareto_all_bool6 :
    allVecBool 6 (fun a => allVecBool 6 (fun b => lhvParetoOk a b)) = true := by
  decide +kernel

private theorem classicalBellVal_eq_intForms (μ : ℝ) (a b : Fin 6 → Bool) :
    classicalBellVal (icosahedralBellMat μ) a b =
      (seidelIntForm a b : ℝ) + μ * (diagIntForm a b : ℝ) := by
  have hsign : ∀ s : Bool, signVal s = (signInt s : ℝ) := by
    intro s; cases s <;> simp [signVal, signInt]
  simp only [classicalBellVal, icosahedralBellMat, seidelIntForm, diagIntForm, sumFin6Int,
    seidelIntEntry, seidelS, hsign, Fin.sum_univ_six,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  ring

private theorem classicalBellVal_neg_bob {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin m → Bool) (b : Fin n → Bool) :
    classicalBellVal M a (fun j => !(b j)) = -classicalBellVal M a b := by
  have hneg : ∀ s : Bool, signVal (!s) = -signVal s := by
    intro s; cases s <;> simp [signVal]
  simp only [classicalBellVal, hneg, mul_neg, Finset.sum_neg_distrib]

/-- Theorem 3 (Exact Classical LHV Upper Bound for All `μ ≥ 0`):
`HasClassicalBound (icosahedralBellMat μ) (max 12 (10 + 6 * μ))`. -/
theorem theorem3_classical_lhv_bound (μ : ℝ) (hμ : 0 ≤ μ)
    (a b : Fin 6 → Bool) :
    |classicalBellVal (icosahedralBellMat μ) a b| ≤ max 12 (10 + 6 * μ) := by
  have hone_side : ∀ a' b' : Fin 6 → Bool,
      classicalBellVal (icosahedralBellMat μ) a' b' ≤ max 12 (10 + 6 * μ) := by
    intro a' b'
    have hall := (allVecBool_iff 6 _).mp lhvPareto_all_bool6 a'
    have hpair := (allVecBool_iff 6 _).mp hall b'
    rw [classicalBellVal_eq_intForms]
    simp only [lhvParetoOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpair
    rcases hpair with (((⟨hd, hs⟩ | ⟨hd, hs⟩) | ⟨hd, hs⟩) | ⟨hd, hs⟩)
    · have hdR : (diagIntForm a' b' : ℝ) ≤ 0 := by exact_mod_cast hd
      have hsR : (seidelIntForm a' b' : ℝ) ≤ 12 := by exact_mod_cast hs
      have hle : (seidelIntForm a' b' : ℝ) + μ * (diagIntForm a' b' : ℝ) ≤ 12 := by nlinarith
      exact hle.trans (le_max_left _ _)
    · have hdR : (diagIntForm a' b' : ℝ) = 2 := by exact_mod_cast hd
      have hsR : (seidelIntForm a' b' : ℝ) ≤ 10 := by exact_mod_cast hs
      have hle : (seidelIntForm a' b' : ℝ) + μ * (diagIntForm a' b' : ℝ) ≤ 10 + 6 * μ := by
        rw [hdR]; linarith
      exact hle.trans (le_max_right _ _)
    · have hdR : (diagIntForm a' b' : ℝ) = 4 := by exact_mod_cast hd
      have hsR : (seidelIntForm a' b' : ℝ) ≤ 8 := by exact_mod_cast hs
      have hle : (seidelIntForm a' b' : ℝ) + μ * (diagIntForm a' b' : ℝ) ≤ 10 + 6 * μ := by
        rw [hdR]; linarith
      exact hle.trans (le_max_right _ _)
    · have hdR : (diagIntForm a' b' : ℝ) = 6 := by exact_mod_cast hd
      have hsR : (seidelIntForm a' b' : ℝ) ≤ 10 := by exact_mod_cast hs
      have hle : (seidelIntForm a' b' : ℝ) + μ * (diagIntForm a' b' : ℝ) ≤ 10 + 6 * μ := by
        rw [hdR]; linarith
      exact hle.trans (le_max_right _ _)
  rw [abs_le]
  refine ⟨?_, hone_side a b⟩
  have hneg := hone_side a (fun j => !(b j))
  rw [classicalBellVal_neg_bob] at hneg
  linarith

/-- Theorem 3 (Exact Classical LHV Attainment & Phase Transition at `μ = 1/3`):
for every `μ ≥ 0`, there exist explicit sign strategies `(a, b)` achieving `max 12 (10 + 6 * μ)`,
with regime crossover `max 12 (10 + 6 * μ) = 12` for `μ ≤ 1/3` and `= 10 + 6 * μ` for `1/3 ≤ μ`. -/
theorem theorem3_classical_lhv_attained_and_crossover (μ : ℝ) (hμ : 0 ≤ μ) :
    HasClassicalBound (icosahedralBellMat μ) (max 12 (10 + 6 * μ)) ∧
    (∃ a b : Fin 6 → Bool, classicalBellVal (icosahedralBellMat μ) a b = max 12 (10 + 6 * μ)) ∧
    (μ ≤ 1 / 3 → max 12 (10 + 6 * μ) = 12) ∧
    (1 / 3 ≤ μ → max 12 (10 + 6 * μ) = 10 + 6 * μ) := by
  refine ⟨theorem3_classical_lhv_bound μ hμ, ?_, ?_, ?_⟩
  · by_cases hcross : μ ≤ 1 / 3
    · refine ⟨![false, true, false, false, false, false],
              ![false, false, true, false, false, true], ?_⟩
      have hmax : max (12 : ℝ) (10 + 6 * μ) = 12 := max_eq_left (by linarith)
      rw [hmax, classicalBellVal_eq_intForms]
      simp [seidelIntForm, diagIntForm, sumFin6Int, seidelIntEntry, signInt]
    · refine ⟨![true, true, true, false, false, true],
              ![true, true, true, false, false, true], ?_⟩
      have hmax : max (12 : ℝ) (10 + 6 * μ) = 10 + 6 * μ := max_eq_right (by linarith)
      rw [hmax, classicalBellVal_eq_intForms]
      simp [seidelIntForm, diagIntForm, sumFin6Int, seidelIntEntry, signInt]
      ring
  · intro hle
    exact max_eq_left (by linarith)
  · intro hge
    exact max_eq_right (by linarith)

/-- Exact classical LHV bound and attainment `SDP_1(5 S + 2 I_6) = 62` for `icosahedral52Mat`. -/
theorem theorem3_icosahedral52_classical_exact :
    HasClassicalBound icosahedral52Mat 62 ∧
    classicalBellVal icosahedral52Mat
      ![true, true, true, false, false, true]
      ![true, true, true, false, false, true] = 62 := by
  have hscale : ∀ a b : Fin 6 → Bool,
      classicalBellVal icosahedral52Mat a b =
        5 * classicalBellVal (icosahedralBellMat (2 / 5 : ℝ)) a b := by
    intro a b
    simp only [classicalBellVal, icosahedral52Mat, icosahedralBellMat, Finset.mul_sum,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  constructor
  · intro a b
    rw [hscale a b, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hb := theorem3_classical_lhv_bound (2 / 5 : ℝ) (by norm_num) a b
    have hmax : max (12 : ℝ) (10 + 6 * (2 / 5 : ℝ)) = 62 / 5 := by
      rw [max_eq_right (by norm_num)]
      norm_num
    rw [hmax] at hb
    linarith
  · rw [hscale, classicalBellVal_eq_intForms]
    simp [seidelIntForm, diagIntForm, sumFin6Int, seidelIntEntry, signInt]
    norm_num

end IcosahedralGrothendieck
