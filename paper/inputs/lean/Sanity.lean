/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import IcosahedralGrothendieck

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses for `IcosahedralGrothendieck`

Provides:
1. Affirmative and negative (mutant) tests for all 36 public definitions in `Defs.lean` /
   `Challenge.lean`, naming each tested symbol in the theorem conclusion.
2. Concrete hypothesis-satisfiability witnesses (`∃ b₁, …, ∃ bₙ, True`) for all 29 binder-bearing compared
   theorems in `Challenge.lean` (the remaining 9 compared theorems have no outer binders).

Named theorems only (no `example`), zero `sorry`, zero `native_decide`, standard axioms only.
Generated and checked by AI systems.
-/

@[expose] public section

namespace IcosahedralGrothendieck.Sanity

open IcosahedralGrothendieck

/-! ## 1. Affirmative and Negative Tests for All 36 Public Definitions -/

-- 1. unitVecD
theorem unitVecD_pos : unitVecD (![1, 0, 0, 0] : Fin 4 → ℝ) := by
  simp [unitVecD, Fin.sum_univ_four]

theorem unitVecD_neg : ¬ unitVecD (![1, 1, 0, 0] : Fin 4 → ℝ) := by
  simp [unitVecD, Fin.sum_univ_four]

-- 2. dotD
theorem dotD_pos : dotD (![1, 2] : Fin 2 → ℝ) ![3, 4] = 11 := by
  simp [dotD, Fin.sum_univ_two]; norm_num

theorem dotD_neg : dotD (![1, 0] : Fin 2 → ℝ) ![0, 1] ≠ 1 := by
  simp [dotD, Fin.sum_univ_two]

-- 3. unitVec3
theorem unitVec3_pos : unitVec3 ![0, 0, 1] := by
  simp [unitVec3, Fin.sum_univ_three]

theorem unitVec3_neg : ¬ unitVec3 ![1, 1, 1] := by
  simp [unitVec3, Fin.sum_univ_three]

-- 4. dot3
theorem dot3_pos : dot3 ![1, 2, 3] ![4, 5, 6] = 32 := by
  simp [dot3, Fin.sum_univ_three]; norm_num

theorem dot3_neg : dot3 ![1, 0, 0] ![0, 1, 0] ≠ 1 := by
  simp [dot3, Fin.sum_univ_three]

-- 5. unitVec2
theorem unitVec2_pos : unitVec2 ![3 / 5, 4 / 5] := by
  simp [unitVec2, Fin.sum_univ_two]; norm_num

theorem unitVec2_neg : ¬ unitVec2 ![1, 1] := by
  simp [unitVec2, Fin.sum_univ_two]

-- 6. dot2
theorem dot2_pos : dot2 ![2, 3] ![4, 5] = 23 := by
  simp [dot2, Fin.sum_univ_two]; norm_num

theorem dot2_neg : dot2 ![1, 0] ![0, 1] ≠ 1 := by
  simp [dot2, Fin.sum_univ_two]

-- 7. signVal
theorem signVal_pos : signVal true = 1 ∧ signVal false = -1 := by
  simp [signVal]

theorem signVal_neg : signVal false ≠ 1 := by
  simp [signVal]; norm_num

-- 8. classicalBellVal
theorem classicalBellVal_pos :
    classicalBellVal chshMat ![true, true] ![true, false] = 2 := by
  simp [classicalBellVal, chshMat, signVal, Fin.sum_univ_two]; norm_num

theorem classicalBellVal_neg :
    classicalBellVal chshMat ![true, true] ![true, true] ≠ 4 := by
  simp [classicalBellVal, chshMat, signVal, Fin.sum_univ_two]; norm_num

-- 9. quantum2BellVal
theorem quantum2BellVal_pos :
    quantum2BellVal chshMat ![ ![1, 0], ![1, 0] ] ![ ![1, 0], ![1, 0] ] = 2 := by
  simp [quantum2BellVal, dot2, chshMat, Fin.sum_univ_two]; norm_num

theorem quantum2BellVal_neg :
    quantum2BellVal chshMat ![ ![1, 0], ![0, 1] ] ![ ![1, 0], ![0, 1] ] ≠ 2 := by
  simp [quantum2BellVal, dot2, chshMat, Fin.sum_univ_two]

-- 10. quantum3BellVal
theorem quantum3BellVal_pos :
    quantum3BellVal chshMat ![ ![1, 0, 0], ![1, 0, 0] ] ![ ![1, 0, 0], ![1, 0, 0] ] = 2 := by
  simp [quantum3BellVal, dot3, chshMat, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num

theorem quantum3BellVal_neg :
    quantum3BellVal chshMat ![ ![1, 0, 0], ![0, 1, 0] ] ![ ![1, 0, 0], ![0, 1, 0] ] ≠ 2 := by
  simp [quantum3BellVal, dot3, chshMat, Fin.sum_univ_two, Fin.sum_univ_three]

-- 11. quantumDBellVal
theorem quantumDBellVal_pos :
    quantumDBellVal chshMat (![ ![1], ![1] ] : Fin 2 → Fin 1 → ℝ) ![ ![1], ![1] ] = 2 := by
  simp [quantumDBellVal, dotD, chshMat, Fin.sum_univ_two]; norm_num

theorem quantumDBellVal_neg :
    quantumDBellVal chshMat (![ ![1], ![-1] ] : Fin 2 → Fin 1 → ℝ) ![ ![1], ![-1] ] ≠ 2 := by
  simp [quantumDBellVal, dotD, chshMat, Fin.sum_univ_two]; norm_num

-- 12. HasClassicalBound
theorem hasClassicalBound_pos : HasClassicalBound chshMat 2 :=
  theorem6_chsh_planar_ratio_sqrt2.1

theorem hasClassicalBound_neg : ¬ HasClassicalBound chshMat 1 := by
  intro h
  have h2 := h ![true, true] ![true, false]
  simp [classicalBellVal, chshMat, signVal, Fin.sum_univ_two] at h2
  norm_num at h2

-- 13. HasPlanarBound
theorem hasPlanarBound_pos : HasPlanarBound icosahedral52Mat (226029 / 3125 : ℝ) :=
  theorem5_icosahedral52_planar_bound

theorem hasPlanarBound_neg : ¬ HasPlanarBound chshMat 1 := by
  intro h
  have h2 := h ![ ![1, 0], ![1, 0] ] ![ ![1, 0], ![1, 0] ]
    (by intro i; fin_cases i <;> simp [unitVec2, Fin.sum_univ_two])
    (by intro j; fin_cases j <;> simp [unitVec2, Fin.sum_univ_two])
  simp [quantum2BellVal, dot2, chshMat, Fin.sum_univ_two] at h2
  norm_num at h2

-- 14. AreCoplanarInR3
theorem areCoplanarInR3_pos :
    AreCoplanarInR3 (![ ![1, 0, 0], ![0, 0, 1] ] : Fin 2 → Fin 3 → ℝ)
      (![ ![1, 0, 0], ![0, 0, 1] ] : Fin 2 → Fin 3 → ℝ) := by
  refine ⟨![1, 0, 0], ![0, 0, 1], ?_, ?_, ?_, ?_, ?_⟩
  · simp [unitVec3, Fin.sum_univ_three]
  · simp [unitVec3, Fin.sum_univ_three]
  · simp [dot3, Fin.sum_univ_three]
  · intro i
    fin_cases i
    · exact ⟨1, 0, by ext k; fin_cases k <;> simp⟩
    · exact ⟨0, 1, by ext k; fin_cases k <;> simp⟩
  · intro j
    fin_cases j
    · exact ⟨1, 0, by ext k; fin_cases k <;> simp⟩
    · exact ⟨0, 1, by ext k; fin_cases k <;> simp⟩

theorem areCoplanarInR3_neg : ¬ AreCoplanarInR3 uWit uWit := by
  have h5 := theorem5_icosahedral52_witness_ratio_exceeds_32_div_3pi_sq
  have hgap : (226029 / 3125 : ℝ) < quantum3BellVal icosahedral52Mat uWit uWit := by
    rw [theorem5_uWit_quantum3_exact]; norm_num
  exact (theorem1_complex_over_real_witness icosahedral52Mat (226029 / 3125 : ℝ) 1
    zero_lt_one h5.1 uWit uWit h5.2.1 h5.2.1 hgap).2.2

-- 15. rotBy
theorem rotBy_pos : rotBy ![0, 1] ![0, 1] = ![1, 0] := by
  ext k; fin_cases k <;> simp [rotBy]

theorem rotBy_neg : rotBy ![0, 1] ![1, 0] ≠ ![1, 0] := by
  intro h
  have h0 := congr_fun h 0
  simp [rotBy] at h0

-- 16. seidelS
theorem seidelS_pos : seidelS 0 1 = 1 ∧ seidelS 1 3 = -1 := by
  simp [seidelS]

theorem seidelS_neg : seidelS 0 0 ≠ 1 := by
  simp [seidelS]

-- 17. icosahedralBellMat
theorem icosahedralBellMat_pos : icosahedralBellMat 3 0 0 = 3 ∧ icosahedralBellMat 3 0 1 = 1 := by
  simp [icosahedralBellMat, seidelS]

theorem icosahedralBellMat_neg : icosahedralBellMat 0 0 0 ≠ 1 := by
  simp [icosahedralBellMat, seidelS]

-- 18. icosahedral52Mat
theorem icosahedral52Mat_pos : icosahedral52Mat 0 0 = 2 ∧ icosahedral52Mat 0 1 = 5 := by
  simp [icosahedral52Mat, seidelS]

theorem icosahedral52Mat_neg : icosahedral52Mat 1 3 ≠ 5 := by
  simp [icosahedral52Mat, seidelS]; norm_num

-- 19. chshMat
theorem chshMat_pos : chshMat 0 0 = 1 ∧ chshMat 1 1 = -1 := by
  simp [chshMat]

theorem chshMat_neg : chshMat 1 1 ≠ 1 := by
  simp [chshMat]; norm_num

-- 20. uWit
theorem uWit_pos : uWit 0 2 = 1 ∧ uWit 1 0 = 25632 / 28657 := by
  simp [uWit]

theorem uWit_neg : uWit 2 1 ≠ 0 := by
  simp [uWit]

-- 21. pauliObs
theorem pauliObs_pos : pauliObs ![0, 0, 1] 0 0 = 1 := by
  simp [pauliObs]

theorem pauliObs_neg : (pauliObs ![0, 1, 0] 0 1).im ≠ 0 := by
  simp [pauliObs]

-- 22. unsharpPauliObs
theorem unsharpPauliObs_pos : unsharpPauliObs (1 / 2) ![0, 0, 1] 0 0 = (1 / 2 : ℂ) := by
  simp [unsharpPauliObs, pauliObs]

theorem unsharpPauliObs_neg : unsharpPauliObs 0 ![0, 0, 1] 0 0 ≠ 1 := by
  simp [unsharpPauliObs, pauliObs]

-- 23. kron2
theorem kron2_pos : kron2 (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
  simp [kron2]

theorem kron2_neg : kron2 (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 1 := by
  simp [kron2]

-- 24. singletProj
theorem singletProj_pos : singletProj 1 2 = -(1 / 2 : ℂ) := by
  simp [singletProj]

theorem singletProj_neg : singletProj 0 0 ≠ 1 := by
  simp [singletProj]

-- 25. wernerState
theorem wernerState_pos : wernerState 1 1 1 = (1 / 2 : ℂ) := by
  simp [wernerState, singletProj]

theorem wernerState_neg : wernerState 1 0 0 ≠ (1 / 4 : ℂ) := by
  simp [wernerState, singletProj]

-- 26. wernerBellCorr
theorem wernerBellCorr_pos :
    wernerBellCorr chshMat 1 ![ ![0, 0, 1], ![0, 0, 1] ] ![ ![0, 0, -1], ![0, 0, -1] ] = 2 := by
  rw [wernerBellCorr_eq_quantum3]
  simp [quantum3BellVal, dot3, chshMat, Fin.sum_univ_two, Fin.sum_univ_three]
  norm_num

theorem wernerBellCorr_neg :
    wernerBellCorr chshMat 0 ![ ![0, 0, 1], ![0, 0, 1] ] ![ ![0, 0, -1], ![0, 0, -1] ] ≠ 2 := by
  rw [wernerBellCorr_eq_quantum3]
  norm_num

-- 27. unsharpWernerBellCorr
theorem unsharpWernerBellCorr_pos :
    unsharpWernerBellCorr chshMat 1 (1 / 2) 1
      ![ ![0, 0, 1], ![0, 0, 1] ] ![ ![0, 0, -1], ![0, 0, -1] ] = 1 := by
  rw [unsharpWernerBellCorr_eq_quantum3]
  simp [quantum3BellVal, dot3, chshMat, Fin.sum_univ_two, Fin.sum_univ_three]
  norm_num

theorem unsharpWernerBellCorr_neg :
    unsharpWernerBellCorr chshMat 1 0 1
      ![ ![0, 0, 1], ![0, 0, 1] ] ![ ![0, 0, -1], ![0, 0, -1] ] ≠ 1 := by
  rw [unsharpWernerBellCorr_eq_quantum3]
  norm_num

-- 28. planarWitnessCurve
theorem planarWitnessCurve_pos : planarWitnessCurve 1 = 18 := by
  have h : ¬ (1 : ℝ) ≤ Real.sqrt 2 - 1 := by
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_lt2 : Real.sqrt 2 < 2 := by nlinarith [hs2_sq, Real.sqrt_nonneg 2]
    linarith
  simp [planarWitnessCurve, h]
  norm_num

theorem planarWitnessCurve_neg : planarWitnessCurve 0 ≠ 12 := by
  have h : (0 : ℝ) ≤ Real.sqrt 2 - 1 := by
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_gt1 : 1 < Real.sqrt 2 := by nlinarith [hs2_sq, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  simp only [planarWitnessCurve, h, ↓reduceIte]
  norm_num
  intro heq
  have hsq : (6 * Real.sqrt 5) ^ 2 = (12 : ℝ) ^ 2 := by rw [heq]
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
  norm_num at hsq

-- 29. icoCubicT
theorem icoCubicT_pos : icoCubicT 0 = 1 := by
  norm_num [icoCubicT]

theorem icoCubicT_neg : icoCubicT 1 ≠ 0 := by
  norm_num [icoCubicT]

-- 30. icoDegree6Poly
theorem icoDegree6Poly_pos : icoDegree6Poly 0 = 16 := by
  norm_num [icoDegree6Poly]

theorem icoDegree6Poly_neg : icoDegree6Poly 1 ≠ 0 := by
  norm_num [icoDegree6Poly]

-- 31. sdp1
theorem sdp1_pos : sdp1 (!![(1 : ℝ)]) = 1 := by
  unfold sdp1
  apply le_antisymm
  · refine csSup_le ⟨1, fun _ => true, fun _ => true, by
      simp [classicalBellVal, signVal, Fin.sum_univ_one]⟩ ?_
    rintro _ ⟨a, b, rfl⟩
    simp only [classicalBellVal, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
    cases a 0 <;> cases b 0 <;> norm_num [signVal]
  · refine le_csSup ?_ ⟨fun _ => true, fun _ => true, by
      simp [classicalBellVal, signVal, Fin.sum_univ_one]⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨a, b, rfl⟩
    simp only [classicalBellVal, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
    cases a 0 <;> cases b 0 <;> norm_num [signVal]

theorem sdp1_neg : sdp1 (!![(1 : ℝ)]) ≠ 0 := by
  rw [sdp1_pos]; norm_num

-- 32. sdp2
theorem sdp2_pos : sdp2 (!![(1 : ℝ)]) = 1 := by
  unfold sdp2
  have hle : ∀ (a b : Fin 1 → Fin 2 → ℝ),
      (∀ i, unitVec2 (a i)) → (∀ j, unitVec2 (b j)) → quantum2BellVal (!![(1 : ℝ)]) a b ≤ 1 := by
    intro a b ha hb
    have h1 := ha 0; have h2 := hb 0
    simp only [unitVec2, Fin.sum_univ_two] at h1 h2
    simp only [quantum2BellVal, dot2, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, one_mul, Fin.sum_univ_two]
    nlinarith [sq_nonneg (a 0 0 - b 0 0), sq_nonneg (a 0 1 - b 0 1)]
  apply le_antisymm
  · refine csSup_le ⟨1, fun _ => ![1, 0], fun _ => ![1, 0],
      fun _ => by simp [unitVec2, Fin.sum_univ_two],
      fun _ => by simp [unitVec2, Fin.sum_univ_two],
      by simp [quantum2BellVal, dot2, Fin.sum_univ_one, Fin.sum_univ_two]⟩ ?_
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact hle a b ha hb
  · refine le_csSup ⟨1, by rintro _ ⟨a, b, ha, hb, rfl⟩; exact hle a b ha hb⟩
      ⟨fun _ => ![1, 0], fun _ => ![1, 0],
        fun _ => by simp [unitVec2, Fin.sum_univ_two],
        fun _ => by simp [unitVec2, Fin.sum_univ_two],
        by simp [quantum2BellVal, dot2, Fin.sum_univ_one, Fin.sum_univ_two]⟩

theorem sdp2_neg : sdp2 (!![(1 : ℝ)]) ≠ 0 := by
  rw [sdp2_pos]; norm_num

-- 33. sdp3
theorem sdp3_pos : sdp3 (!![(1 : ℝ)]) = 1 := by
  unfold sdp3
  have hle : ∀ (u v : Fin 1 → Fin 3 → ℝ),
      (∀ i, unitVec3 (u i)) → (∀ j, unitVec3 (v j)) → quantum3BellVal (!![(1 : ℝ)]) u v ≤ 1 := by
    intro u v hu hv
    have h1 := hu 0; have h2 := hv 0
    simp only [unitVec3, Fin.sum_univ_three] at h1 h2
    simp only [quantum3BellVal, dot3, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, one_mul, Fin.sum_univ_three]
    nlinarith [sq_nonneg (u 0 0 - v 0 0), sq_nonneg (u 0 1 - v 0 1), sq_nonneg (u 0 2 - v 0 2)]
  apply le_antisymm
  · refine csSup_le ⟨1, fun _ => ![1, 0, 0], fun _ => ![1, 0, 0],
      fun _ => by simp [unitVec3, Fin.sum_univ_three],
      fun _ => by simp [unitVec3, Fin.sum_univ_three],
      by simp [quantum3BellVal, dot3, Fin.sum_univ_one, Fin.sum_univ_three]⟩ ?_
    rintro _ ⟨u, v, hu, hv, rfl⟩
    exact hle u v hu hv
  · refine le_csSup ⟨1, by rintro _ ⟨u, v, hu, hv, rfl⟩; exact hle u v hu hv⟩
      ⟨fun _ => ![1, 0, 0], fun _ => ![1, 0, 0],
        fun _ => by simp [unitVec3, Fin.sum_univ_three],
        fun _ => by simp [unitVec3, Fin.sum_univ_three],
        by simp [quantum3BellVal, dot3, Fin.sum_univ_one, Fin.sum_univ_three]⟩

theorem sdp3_neg : sdp3 (!![(1 : ℝ)]) ≠ 0 := by
  rw [sdp3_pos]; norm_num

-- 34. kgFixed3to2
theorem kgFixed3to2_pos : (109336 / 100000 : ℝ) < kgFixed3to2 6 6 :=
  theorem5_kg3to2_supremum_lower.1

theorem kgFixed3to2_neg : kgFixed3to2 6 6 ≠ 1 := by
  linarith [theorem5_kg3to2_supremum_lower.1]

-- 35. kg3to2
theorem kg3to2_pos : (109336 / 100000 : ℝ) < kg3to2 :=
  lt_of_lt_of_le theorem5_kg3to2_supremum_lower.1 theorem5_kg3to2_supremum_lower.2.1

theorem kg3to2_neg : kg3to2 ≠ 1 := by
  linarith [theorem5_kg3to2_supremum_lower.1, theorem5_kg3to2_supremum_lower.2.1]

-- 36. kg2
theorem kg2_pos : (0 : ℝ) < kg2 := by
  have hprod := (theorem6_strict_submultiplicativity_gap 0 (by norm_num)).2.1
  have hkg6 : (0 : ℝ) < kgFixed3to2 6 6 := by linarith [theorem5_kg3to2_supremum_lower.1]
  nlinarith

theorem kg2_neg : kg2 ≠ 0 :=
  ne_of_gt kg2_pos

/-! ## 2. Hypothesis-Satisfiability Witnesses for All 29 Binder-Bearing Compared Theorems -/

theorem pauliObs_conjTranspose_nonvacuous :
    ∃ (_u : Fin 3 → ℝ), True :=
  ⟨![0, 0, 1], trivial⟩

theorem pauliObs_trace_nonvacuous :
    ∃ (_u : Fin 3 → ℝ), True :=
  ⟨![0, 0, 1], trivial⟩

theorem pauliObs_sq_nonvacuous :
    ∃ (u : Fin 3 → ℝ) (_hu : unitVec3 u), True :=
  ⟨![0, 0, 1], unitVec3_pos, trivial⟩

theorem theorem1_pauliObs_real_iff_nonvacuous :
    ∃ (_u : Fin 3 → ℝ), True :=
  ⟨![1, 0, 0], trivial⟩

theorem wernerState_trace_nonvacuous :
    ∃ (_V : ℝ), True :=
  ⟨1, trivial⟩

theorem wernerState_conjTranspose_nonvacuous :
    ∃ (_V : ℝ), True :=
  ⟨1, trivial⟩

theorem theorem1_wernerState_posSemidef_iff_nonvacuous :
    ∃ (_V : ℝ), True :=
  ⟨1, trivial⟩

theorem theorem1_werner_pauli_born_trace_nonvacuous :
    ∃ (_V : ℝ) (_u _v : Fin 3 → ℝ), True :=
  ⟨1, ![0, 0, 1], ![0, 0, 1], trivial⟩

theorem unsharp_werner_pauli_born_trace_nonvacuous :
    ∃ (_V _ηA _ηB : ℝ) (_u _v : Fin 3 → ℝ), True :=
  ⟨1, 1, 1, ![0, 0, 1], ![0, 0, 1], trivial⟩

theorem wernerBellCorr_eq_quantum3_nonvacuous :
    ∃ (m n : ℕ) (_M : Matrix (Fin m) (Fin n) ℝ) (_V : ℝ)
      (_u : Fin m → Fin 3 → ℝ) (_v : Fin n → Fin 3 → ℝ), True :=
  ⟨2, 2, chshMat, 1, fun _ => ![0, 0, 1], fun _ => ![0, 0, 1], trivial⟩

theorem unsharpWernerBellCorr_eq_quantum3_nonvacuous :
    ∃ (m n : ℕ) (_M : Matrix (Fin m) (Fin n) ℝ) (_V _ηA _ηB : ℝ)
      (_u : Fin m → Fin 3 → ℝ) (_v : Fin n → Fin 3 → ℝ), True :=
  ⟨2, 2, chshMat, 1, 1, 1, fun _ => ![0, 0, 1], fun _ => ![0, 0, 1], trivial⟩

theorem coplanar_quantum3_le_planarBound_nonvacuous :
    ∃ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (B₂ : ℝ)
      (_hB : HasPlanarBound M B₂)
      (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ)
      (_hu : ∀ i, unitVec3 (u i)) (_hv : ∀ j, unitVec3 (v j))
      (_hcop : AreCoplanarInR3 u v), True := by
  refine ⟨2, 2, 0, 0, ?_, ![ ![1, 0, 0], ![0, 0, 1] ], ![ ![1, 0, 0], ![0, 0, 1] ],
    ?_, ?_, areCoplanarInR3_pos, trivial⟩
  · intro a b _ _
    simp [quantum2BellVal]
  · intro i; fin_cases i <;> simp [unitVec3, Fin.sum_univ_three]
  · intro j; fin_cases j <;> simp [unitVec3, Fin.sum_univ_three]

theorem real_pauli_areCoplanar_nonvacuous :
    ∃ (m n : ℕ) (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ)
      (_hu_real : ∀ i k l, (pauliObs (u i) k l).im = 0)
      (_hv_real : ∀ j k l, (pauliObs (v j) k l).im = 0), True := by
  refine ⟨1, 1, fun _ => ![1, 0, 0], fun _ => ![0, 0, 1], ?_, ?_, trivial⟩
  · intro _ k l; fin_cases k <;> fin_cases l <;> simp [pauliObs]
  · intro _ k l; fin_cases k <;> fin_cases l <;> simp [pauliObs]

theorem theorem1_complex_over_real_witness_nonvacuous :
    ∃ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (B₂ V : ℝ)
      (_hV : 0 < V) (_hB : HasPlanarBound M B₂)
      (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ)
      (_hu : ∀ i, unitVec3 (u i)) (_hv : ∀ j, unitVec3 (v j))
      (_hgap : B₂ < quantum3BellVal M u v), True := by
  have hgap : (226029 / 3125 : ℝ) < quantum3BellVal icosahedral52Mat uWit uWit := by
    rw [theorem5_uWit_quantum3_exact]; norm_num
  exact ⟨6, 6, icosahedral52Mat, 226029 / 3125, 1, zero_lt_one,
    theorem5_icosahedral52_planar_bound, uWit, uWit, uWit_unitVec3, uWit_unitVec3, hgap, trivial⟩

theorem theorem2_matrix_square_identity_nonvacuous :
    ∃ (_μ : ℝ), True :=
  ⟨1, trivial⟩

theorem theorem2_universal_tsirelson_upper_nonvacuous :
    ∃ (d : ℕ) (μ : ℝ) (_hμ : 0 ≤ μ)
      (u v : Fin 6 → Fin d → ℝ)
      (_hu : ∀ i, unitVecD (u i)) (_hv : ∀ j, unitVecD (v j)), True :=
  ⟨3, 0, le_rfl, uWit, uWit, uWit_unitVec3, uWit_unitVec3, trivial⟩

theorem theorem2_universal_tsirelson_attained_nonvacuous :
    ∃ (d : ℕ) (_hd : 3 ≤ d) (_μ : ℝ), True :=
  ⟨3, le_rfl, 0, trivial⟩

theorem theorem2_spatial_tsirelson_bound_nonvacuous :
    ∃ (μ : ℝ) (_hμ : 0 ≤ μ)
      (u v : Fin 6 → Fin 3 → ℝ)
      (_hu : ∀ i, unitVec3 (u i)) (_hv : ∀ j, unitVec3 (v j)), True :=
  ⟨0, le_rfl, uWit, uWit, uWit_unitVec3, uWit_unitVec3, trivial⟩

theorem theorem3_classical_lhv_bound_nonvacuous :
    ∃ (μ : ℝ) (_hμ : 0 ≤ μ) (_a _b : Fin 6 → Bool), True :=
  ⟨0, le_rfl, fun _ => true, fun _ => true, trivial⟩

theorem theorem3_classical_lhv_attained_and_crossover_nonvacuous :
    ∃ (μ : ℝ) (_hμ : 0 ≤ μ), True :=
  ⟨0, le_rfl, trivial⟩

theorem theorem4_planar_witness_attained_nonvacuous :
    ∃ (μ : ℝ) (_hμ : 0 ≤ μ), True :=
  ⟨0, le_rfl, trivial⟩

theorem theorem4_bifurcation_at_sqrt2_sub_one_nonvacuous :
    ∃ (_μ : ℝ), True :=
  ⟨0, trivial⟩

theorem rotBy_self_nonvacuous :
    ∃ (c : Fin 2 → ℝ) (_hc : unitVec2 c), True :=
  ⟨![1, 0], by simp [unitVec2, Fin.sum_univ_two], trivial⟩

theorem rotBy_unitVec2_nonvacuous :
    ∃ (c w : Fin 2 → ℝ) (_hc : unitVec2 c) (_hw : unitVec2 w), True :=
  ⟨![1, 0], ![0, 1],
    by simp [unitVec2, Fin.sum_univ_two],
    by simp [unitVec2, Fin.sum_univ_two], trivial⟩

theorem rotBy_dot2_nonvacuous :
    ∃ (c _w _z : Fin 2 → ℝ) (_hc : unitVec2 c), True :=
  ⟨![1, 0], ![1, 0], ![0, 1], by simp [unitVec2, Fin.sum_univ_two], trivial⟩

theorem uWit_unitVec3_nonvacuous :
    ∃ (_i : Fin 6), True :=
  ⟨0, trivial⟩

theorem theorem5_icosahedral52_planar_bound_nonvacuous :
    ∃ (a b : Fin 6 → Fin 2 → ℝ)
      (_ha : ∀ i, unitVec2 (a i)) (_hb : ∀ j, unitVec2 (b j)), True :=
  ⟨fun _ => ![1, 0], fun _ => ![1, 0],
    fun _ => by simp [unitVec2, Fin.sum_univ_two],
    fun _ => by simp [unitVec2, Fin.sum_univ_two], trivial⟩

theorem theorem6_strict_submultiplicativity_gap_nonvacuous :
    ∃ (K3 : ℝ) (_hK3 : K3 ≤ 1455 / 1000), True :=
  ⟨1455 / 1000, le_rfl, trivial⟩

theorem theorem7_unsharp_three_tier_hierarchy_nonvacuous :
    ∃ (V ηA ηB : ℝ) (_hV0 : 0 ≤ V) (_hV1 : V ≤ 1)
      (_hA0 : 0 ≤ ηA) (_hA1 : ηA ≤ 1) (_hB0 : 0 ≤ ηB) (_hB1 : ηB ≤ 1)
      (u v : Fin 6 → Fin 3 → ℝ)
      (_hu : ∀ i, unitVec3 (u i)) (_hv : ∀ j, unitVec3 (v j)), True :=
  ⟨1, 1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, zero_le_one, le_rfl,
    uWit, uWit, uWit_unitVec3, uWit_unitVec3, trivial⟩

end IcosahedralGrothendieck.Sanity
