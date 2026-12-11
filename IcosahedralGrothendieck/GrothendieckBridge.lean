/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import IcosahedralGrothendieck.Defs
public import IcosahedralGrothendieck.RationalSOSCertificate
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Matrix-to-Supremum Grothendieck Constant Bridge

Pure-kernel proofs connecting the certified `5 S + 2 I_6` rational witness ratio and the CHSH
planar-to-classical witness directly to the canonical suprema
`kgFixed3to2 6 6 = K_G^{(6,6)}(3 ↦ 2)`, `kg3to2 = K_G(3 ↦ 2)`, and `kg2 = K_G(2)`:
1. Nonzero-matrix positivity `0 < sdp1 M ≤ sdp2 M ≤ sdp3 M` and universal upper bounds
   `sdp2 M ≤ 2 * sdp1 M`, `sdp3 M ≤ 3 * sdp2 M` (certifying `BddAbove` for all suprema).
2. `theorem5_kg3to2_supremum_lower`:
   `109336 / 100000 < kgFixed3to2 6 6 ≤ kg3to2` and `32 / (3 * π^2) < kgFixed3to2 6 6`,
   `√3 * (√5 - 1) / 2 < kgFixed3to2 6 6`.
3. `theorem6_strict_submultiplicativity_gap`:
   for any real upper bound `K3 ≤ 1455 / 1000`, `K3 < kg2 * kgFixed3to2 6 6 ≤ kg2 * kg3to2`.
-/

public section

namespace IcosahedralGrothendieck

private lemma signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> simp [signVal]

private lemma classicalBellVal_not_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin m → Bool) (b : Fin n → Bool) :
    classicalBellVal M a (fun j => !(b j)) = -classicalBellVal M a b := by
  unfold classicalBellVal
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [signVal_not]
  ring

private lemma sdp1_bddAbove {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove {x : ℝ | ∃ (a : Fin m → Bool) (b : Fin n → Bool), classicalBellVal M a b = x} := by
  refine ⟨∑ i : Fin m, ∑ j : Fin n, |M i j|, ?_⟩
  rintro _ ⟨a, b, rfl⟩
  unfold classicalBellVal
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  cases a i <;> cases b j <;> simp [signVal] <;>
    linarith [le_abs_self (M i j), neg_le_abs (M i j)]

private lemma classicalBellVal_le_sdp1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin m → Bool) (b : Fin n → Bool) :
    classicalBellVal M a b ≤ sdp1 M :=
  le_csSup (sdp1_bddAbove M) ⟨a, b, rfl⟩

private lemma exists_bool_ge_linear {m : ℕ} (x c : Fin m → ℝ)
    (hx : ∀ i, -1 ≤ x i ∧ x i ≤ 1) :
    ∃ a : Fin m → Bool, ∑ i : Fin m, x i * c i ≤ ∑ i : Fin m, signVal (a i) * c i := by
  classical
  refine ⟨fun i => decide (0 ≤ c i), Finset.sum_le_sum fun i _ => ?_⟩
  by_cases hc : 0 ≤ c i
  · simp [hc, signVal]
    nlinarith [(hx i).2]
  · simp [hc, signVal]
    nlinarith [(hx i).1]

private lemma bilinear_le_sdp1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ)
    (hx : ∀ i, -1 ≤ x i ∧ x i ≤ 1) (hy : ∀ j, -1 ≤ y j ∧ y j ≤ 1) :
    ∑ i : Fin m, ∑ j : Fin n, M i j * (x i * y j) ≤ sdp1 M := by
  obtain ⟨a, ha⟩ := exists_bool_ge_linear x (fun i => ∑ j : Fin n, M i j * y j) hx
  obtain ⟨b, hb⟩ := exists_bool_ge_linear y (fun j => ∑ i : Fin m, M i j * signVal (a i)) hy
  have h1 : ∑ i : Fin m, ∑ j : Fin n, M i j * (x i * y j) =
      ∑ i : Fin m, x i * (∑ j : Fin n, M i j * y j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i : Fin m, signVal (a i) * (∑ j : Fin n, M i j * y j) =
      ∑ j : Fin n, y j * (∑ i : Fin m, M i j * signVal (a i)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ j : Fin n, signVal (b j) * (∑ i : Fin m, M i j * signVal (a i)) =
      classicalBellVal M a b := by
    unfold classicalBellVal
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith [classicalBellVal_le_sdp1 M a b]

private lemma unitVec2_coord_bounds (a : Fin 2 → ℝ) (ha : unitVec2 a) (k : Fin 2) :
    -1 ≤ a k ∧ a k ≤ 1 := by
  simp only [unitVec2, Fin.sum_univ_two] at ha
  match k with
  | 0 => constructor <;> nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  | 1 => constructor <;> nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]

private lemma unitVec3_coord_bounds (u : Fin 3 → ℝ) (hu : unitVec3 u) (k : Fin 3) :
    -1 ≤ u k ∧ u k ≤ 1 := by
  simp only [unitVec3, Fin.sum_univ_three] at hu
  match k with
  | 0 => constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  | 1 => constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  | 2 => constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

private lemma quantum2BellVal_le_two_mul_sdp1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin m → Fin 2 → ℝ) (b : Fin n → Fin 2 → ℝ)
    (ha : ∀ i, unitVec2 (a i)) (hb : ∀ j, unitVec2 (b j)) :
    quantum2BellVal M a b ≤ 2 * sdp1 M := by
  have hsplit : quantum2BellVal M a b =
      (∑ i : Fin m, ∑ j : Fin n, M i j * (a i 0 * b j 0)) +
      (∑ i : Fin m, ∑ j : Fin n, M i j * (a i 1 * b j 1)) := by
    unfold quantum2BellVal dot2
    simp only [Fin.sum_univ_two, mul_add, Finset.sum_add_distrib]
  have h0 := bilinear_le_sdp1 M (fun i => a i 0) (fun j => b j 0)
    (fun i => unitVec2_coord_bounds (a i) (ha i) 0)
    (fun j => unitVec2_coord_bounds (b j) (hb j) 0)
  have h1 := bilinear_le_sdp1 M (fun i => a i 1) (fun j => b j 1)
    (fun i => unitVec2_coord_bounds (a i) (ha i) 1)
    (fun j => unitVec2_coord_bounds (b j) (hb j) 1)
  linarith

private lemma quantum3BellVal_le_three_mul_sdp1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ)
    (hu : ∀ i, unitVec3 (u i)) (hv : ∀ j, unitVec3 (v j)) :
    quantum3BellVal M u v ≤ 3 * sdp1 M := by
  have hsplit : quantum3BellVal M u v =
      (∑ i : Fin m, ∑ j : Fin n, M i j * (u i 0 * v j 0)) +
      (∑ i : Fin m, ∑ j : Fin n, M i j * (u i 1 * v j 1)) +
      (∑ i : Fin m, ∑ j : Fin n, M i j * (u i 2 * v j 2)) := by
    unfold quantum3BellVal dot3
    simp only [Fin.sum_univ_three, mul_add, Finset.sum_add_distrib]
  have h0 := bilinear_le_sdp1 M (fun i => u i 0) (fun j => v j 0)
    (fun i => unitVec3_coord_bounds (u i) (hu i) 0)
    (fun j => unitVec3_coord_bounds (v j) (hv j) 0)
  have h1 := bilinear_le_sdp1 M (fun i => u i 1) (fun j => v j 1)
    (fun i => unitVec3_coord_bounds (u i) (hu i) 1)
    (fun j => unitVec3_coord_bounds (v j) (hv j) 1)
  have h2 := bilinear_le_sdp1 M (fun i => u i 2) (fun j => v j 2)
    (fun i => unitVec3_coord_bounds (u i) (hu i) 2)
    (fun j => unitVec3_coord_bounds (v j) (hv j) 2)
  linarith

private lemma sdp2_bddAbove {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove {x : ℝ | ∃ (a : Fin m → Fin 2 → ℝ) (b : Fin n → Fin 2 → ℝ),
      (∀ i, unitVec2 (a i)) ∧ (∀ j, unitVec2 (b j)) ∧ quantum2BellVal M a b = x} := by
  refine ⟨2 * sdp1 M, ?_⟩
  rintro _ ⟨a, b, ha, hb, rfl⟩
  exact quantum2BellVal_le_two_mul_sdp1 M a b ha hb

private lemma sdp3_bddAbove {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove {x : ℝ | ∃ (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ),
      (∀ i, unitVec3 (u i)) ∧ (∀ j, unitVec3 (v j)) ∧ quantum3BellVal M u v = x} := by
  refine ⟨3 * sdp1 M, ?_⟩
  rintro _ ⟨u, v, hu, hv, rfl⟩
  exact quantum3BellVal_le_three_mul_sdp1 M u v hu hv

private lemma sdp2_nonempty {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    {x : ℝ | ∃ (a : Fin m → Fin 2 → ℝ) (b : Fin n → Fin 2 → ℝ),
      (∀ i, unitVec2 (a i)) ∧ (∀ j, unitVec2 (b j)) ∧ quantum2BellVal M a b = x}.Nonempty :=
  ⟨quantum2BellVal M (fun _ => ![1, 0]) (fun _ => ![1, 0]),
    fun _ => ![1, 0], fun _ => ![1, 0],
    fun _ => by simp [unitVec2, Fin.sum_univ_two],
    fun _ => by simp [unitVec2, Fin.sum_univ_two], rfl⟩

private lemma sdp3_nonempty {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    {x : ℝ | ∃ (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ),
      (∀ i, unitVec3 (u i)) ∧ (∀ j, unitVec3 (v j)) ∧ quantum3BellVal M u v = x}.Nonempty :=
  ⟨quantum3BellVal M (fun _ => ![1, 0, 0]) (fun _ => ![1, 0, 0]),
    fun _ => ![1, 0, 0], fun _ => ![1, 0, 0],
    fun _ => by simp [unitVec3, Fin.sum_univ_three],
    fun _ => by simp [unitVec3, Fin.sum_univ_three], rfl⟩

private lemma sdp1_le_sdp2 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : sdp1 M ≤ sdp2 M := by
  unfold sdp1
  refine csSup_le ⟨classicalBellVal M (fun _ => true) (fun _ => true),
    fun _ => true, fun _ => true, rfl⟩ ?_
  rintro _ ⟨a, b, rfl⟩
  refine le_csSup (sdp2_bddAbove M) ⟨fun i => ![signVal (a i), 0], fun j => ![signVal (b j), 0],
    ?_, ?_, ?_⟩
  · intro i; cases a i <;> simp [unitVec2, Fin.sum_univ_two, signVal]
  · intro j; cases b j <;> simp [unitVec2, Fin.sum_univ_two, signVal]
  · unfold quantum2BellVal classicalBellVal dot2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.sum_univ_two]; ring

private lemma sdp2_le_two_mul_sdp1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    sdp2 M ≤ 2 * sdp1 M := by
  unfold sdp2
  refine csSup_le (sdp2_nonempty M) ?_
  rintro _ ⟨a, b, ha, hb, rfl⟩
  exact quantum2BellVal_le_two_mul_sdp1 M a b ha hb

private lemma sdp3_le_three_mul_sdp2 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    sdp3 M ≤ 3 * sdp2 M := by
  have h31 : sdp3 M ≤ 3 * sdp1 M := by
    unfold sdp3
    refine csSup_le (sdp3_nonempty M) ?_
    rintro _ ⟨u, v, hu, hv, rfl⟩
    exact quantum3BellVal_le_three_mul_sdp1 M u v hu hv
  linarith [sdp1_le_sdp2 M]

private lemma sdp1_pos_of_ne_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (hM : M ≠ 0) :
    0 < sdp1 M := by
  have hij : ∃ i0 : Fin m, ∃ j0 : Fin n, M i0 j0 ≠ 0 := by
    by_contra h
    apply hM
    ext i j
    simp only [Matrix.zero_apply]
    by_contra hne
    exact h ⟨i, j, hne⟩
  obtain ⟨i0, j0, hne⟩ := hij
  let a0 : Fin m → Bool := fun _ => true
  let a1 : Fin m → Bool := Function.update a0 i0 false
  let b0 : Fin n → Bool := fun _ => true
  let b1 : Fin n → Bool := Function.update b0 j0 false
  have h_eval :
      classicalBellVal M a0 b0 +
      classicalBellVal M a1 (fun j => !(b0 j)) +
      classicalBellVal M a0 (fun j => !(b1 j)) +
      classicalBellVal M a1 b1 = 4 * M i0 j0 := by
    rw [classicalBellVal_not_right M a1 b0, classicalBellVal_not_right M a0 b1]
    unfold classicalBellVal
    have hmerge :
        (∑ i : Fin m, ∑ j : Fin n, M i j * signVal (a0 i) * signVal (b0 j)) +
        -(∑ i : Fin m, ∑ j : Fin n, M i j * signVal (a1 i) * signVal (b0 j)) +
        -(∑ i : Fin m, ∑ j : Fin n, M i j * signVal (a0 i) * signVal (b1 j)) +
        (∑ i : Fin m, ∑ j : Fin n, M i j * signVal (a1 i) * signVal (b1 j)) =
        ∑ i : Fin m, ∑ j : Fin n,
          M i j * (signVal (a0 i) - signVal (a1 i)) * (signVal (b0 j) - signVal (b1 j)) := by
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hmerge]
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single j0]
      · simp [a0, a1, b0, b1, signVal]; ring
      · intro j _ hj
        simp [b0, b1, Function.update_of_ne hj, signVal]
      · intro h; exact absurd (Finset.mem_univ j0) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [a0, a1, Function.update_of_ne hi, signVal]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have h_pos_bound : 4 * M i0 j0 ≤ 4 * sdp1 M := by
    have h1 := classicalBellVal_le_sdp1 M a0 b0
    have h2 := classicalBellVal_le_sdp1 M a1 (fun j => !(b0 j))
    have h3 := classicalBellVal_le_sdp1 M a0 (fun j => !(b1 j))
    have h4 := classicalBellVal_le_sdp1 M a1 b1
    linarith
  have h_neg_bound : -(4 * M i0 j0) ≤ 4 * sdp1 M := by
    have h1 := classicalBellVal_le_sdp1 M a0 (fun j => !(b0 j))
    rw [classicalBellVal_not_right] at h1
    have h2 := classicalBellVal_le_sdp1 M a1 b0
    have h2' : -classicalBellVal M a1 (fun j => !(b0 j)) ≤ sdp1 M := by
      rw [classicalBellVal_not_right]; linarith
    have h3 := classicalBellVal_le_sdp1 M a0 b1
    have h3' : -classicalBellVal M a0 (fun j => !(b1 j)) ≤ sdp1 M := by
      rw [classicalBellVal_not_right]; linarith
    have h4 := classicalBellVal_le_sdp1 M a1 (fun j => !(b1 j))
    rw [classicalBellVal_not_right] at h4
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith

private lemma sdp2_pos_of_ne_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (hM : M ≠ 0) :
    0 < sdp2 M :=
  lt_of_lt_of_le (sdp1_pos_of_ne_zero M hM) (sdp1_le_sdp2 M)

private lemma kgFixed3to2_bddAbove (m n : ℕ) :
    BddAbove {r : ℝ | ∃ (M : Matrix (Fin m) (Fin n) ℝ), M ≠ 0 ∧ sdp3 M / sdp2 M = r} := by
  refine ⟨3, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  exact (div_le_iff₀ (sdp2_pos_of_ne_zero M hM)).mpr (sdp3_le_three_mul_sdp2 M)

private lemma kg3to2_bddAbove :
    BddAbove {r : ℝ | ∃ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), M ≠ 0 ∧ sdp3 M / sdp2 M = r} := by
  refine ⟨3, ?_⟩
  rintro _ ⟨_, _, M, hM, rfl⟩
  exact (div_le_iff₀ (sdp2_pos_of_ne_zero M hM)).mpr (sdp3_le_three_mul_sdp2 M)

private lemma kg2_bddAbove :
    BddAbove {r : ℝ | ∃ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), M ≠ 0 ∧ sdp2 M / sdp1 M = r} := by
  refine ⟨2, ?_⟩
  rintro _ ⟨_, _, M, hM, rfl⟩
  exact (div_le_iff₀ (sdp1_pos_of_ne_zero M hM)).mpr (sdp2_le_two_mul_sdp1 M)

private lemma icosahedral52Mat_ne_zero : icosahedral52Mat ≠ 0 := by
  intro h
  have h00 : icosahedral52Mat 0 0 = 0 := congrFun (congrFun h 0) 0
  have hval : icosahedral52Mat 0 0 = 2 := by
    simp [icosahedral52Mat, seidelS]
  linarith

private lemma chshMat_ne_zero : chshMat ≠ 0 := by
  intro h
  have h00 : chshMat 0 0 = 0 := congrFun (congrFun h 0) 0
  have hval : chshMat 0 0 = 1 := by
    simp [chshMat]
  linarith

private lemma sqrt2_le_kg2 : Real.sqrt 2 ≤ kg2 := by
  have hchsh := theorem6_chsh_planar_ratio_sqrt2
  have hsdp1_pos : 0 < sdp1 chshMat := sdp1_pos_of_ne_zero chshMat chshMat_ne_zero
  have hsdp1_le : sdp1 chshMat ≤ 2 := by
    unfold sdp1
    refine csSup_le ⟨classicalBellVal chshMat (fun _ => true) (fun _ => true),
      fun _ => true, fun _ => true, rfl⟩ ?_
    rintro _ ⟨a, b, rfl⟩
    exact (abs_le.mp (hchsh.1 a b)).2
  obtain ⟨a, b, ha, hb, hab⟩ := hchsh.2
  have hsdp2_ge : 2 * Real.sqrt 2 ≤ sdp2 chshMat := by
    rw [← hab]
    exact le_csSup (sdp2_bddAbove chshMat) ⟨a, b, ha, hb, rfl⟩
  have hratio : Real.sqrt 2 ≤ sdp2 chshMat / sdp1 chshMat := by
    rw [le_div_iff₀ hsdp1_pos]
    have hs2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  exact le_trans hratio (le_csSup kg2_bddAbove ⟨2, 2, chshMat, chshMat_ne_zero, rfl⟩)

/-- Main Theorem (Certified Spatial-to-Planar Grothendieck Supremum Lower Bound):
`109336 / 100000 < K_G^{(6,6)}(3 ↦ 2) ≤ K_G(3 ↦ 2)`, strictly exceeding both the continuum
bound `32 / (3 π^2)` and Gisin's `3 × 4` bound `√3 (√5 - 1) / 2`. -/
theorem theorem5_kg3to2_supremum_lower :
    (109336 / 100000 : ℝ) < kgFixed3to2 6 6 ∧
    kgFixed3to2 6 6 ≤ kg3to2 ∧
    32 / (3 * Real.pi ^ 2) < kgFixed3to2 6 6 ∧
    Real.sqrt 3 * (Real.sqrt 5 - 1) / 2 < kgFixed3to2 6 6 := by
  have hmain := theorem5_icosahedral52_witness_ratio_exceeds_32_div_3pi_sq
  have hne : icosahedral52Mat ≠ 0 := icosahedral52Mat_ne_zero
  have hsdp2_pos : 0 < sdp2 icosahedral52Mat := sdp2_pos_of_ne_zero icosahedral52Mat hne
  have hsdp2_le : sdp2 icosahedral52Mat ≤ (226029 / 3125 : ℝ) := by
    unfold sdp2
    refine csSup_le (sdp2_nonempty icosahedral52Mat) ?_
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact theorem5_icosahedral52_planar_bound a b ha hb
  have hq3_le : quantum3BellVal icosahedral52Mat uWit uWit ≤ sdp3 icosahedral52Mat :=
    le_csSup (sdp3_bddAbove icosahedral52Mat) ⟨uWit, uWit, uWit_unitVec3, uWit_unitVec3, rfl⟩
  have hq3_pos : 0 < quantum3BellVal icosahedral52Mat uWit uWit := by
    rw [theorem5_uWit_quantum3_exact]; norm_num
  have hrat_le :
      quantum3BellVal icosahedral52Mat uWit uWit / (226029 / 3125 : ℝ) ≤
        sdp3 icosahedral52Mat / sdp2 icosahedral52Mat := by
    calc quantum3BellVal icosahedral52Mat uWit uWit / (226029 / 3125 : ℝ)
        ≤ quantum3BellVal icosahedral52Mat uWit uWit / sdp2 icosahedral52Mat :=
          div_le_div_of_nonneg_left (le_of_lt hq3_pos) hsdp2_pos hsdp2_le
      _ ≤ sdp3 icosahedral52Mat / sdp2 icosahedral52Mat :=
          div_le_div_of_nonneg_right hq3_le (le_of_lt hsdp2_pos)
  have hfixed_ge : sdp3 icosahedral52Mat / sdp2 icosahedral52Mat ≤ kgFixed3to2 6 6 :=
    le_csSup (kgFixed3to2_bddAbove 6 6) ⟨icosahedral52Mat, hne, rfl⟩
  have hlt_floor : (109336 / 100000 : ℝ) < kgFixed3to2 6 6 :=
    lt_of_lt_of_le hmain.2.2.1 (le_trans hrat_le hfixed_ge)
  have hfixed_le : kgFixed3to2 6 6 ≤ kg3to2 := by
    unfold kgFixed3to2
    refine csSup_le
      ⟨sdp3 icosahedral52Mat / sdp2 icosahedral52Mat, icosahedral52Mat, hne, rfl⟩ ?_
    rintro _ ⟨M, hM, rfl⟩
    exact le_csSup kg3to2_bddAbove ⟨6, 6, M, hM, rfl⟩
  refine ⟨hlt_floor, hfixed_le, lt_trans hmain.2.2.2.1 hlt_floor, lt_trans hmain.2.2.2.2 hlt_floor⟩

/-- Main Theorem (Strict Non-Factorization Gap Conditional on Atomic `K_G(3)` Upper Bound):
for any real `K3 ≤ 1455 / 1000` (such as the published upper bound `K_G(3) ≤ 1.455`),
`K3 < 154624 / 100000 < K_G(2) * K_G^{(6,6)}(3 ↦ 2) ≤ K_G(2) * K_G(3 ↦ 2)`. -/
theorem theorem6_strict_submultiplicativity_gap (K3 : ℝ) (hK3 : K3 ≤ 1455 / 1000) :
    K3 < (154624 / 100000 : ℝ) ∧
    (154624 / 100000 : ℝ) < kg2 * kgFixed3to2 6 6 ∧
    kg2 * kgFixed3to2 6 6 ≤ kg2 * kg3to2 := by
  have hkg2 : Real.sqrt 2 ≤ kg2 := sqrt2_le_kg2
  have hkg6 : (109336 / 100000 : ℝ) < kgFixed3to2 6 6 := theorem5_kg3to2_supremum_lower.1
  have hkg_mono : kgFixed3to2 6 6 ≤ kg3to2 := theorem5_kg3to2_supremum_lower.2.1
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbase : (154624 / 100000 : ℝ) < Real.sqrt 2 * (109336 / 100000 : ℝ) := by
    have hsq : (154624 / 100000 : ℝ) ^ 2 < (Real.sqrt 2 * (109336 / 100000 : ℝ)) ^ 2 := by
      calc (154624 / 100000 : ℝ) ^ 2 < 2 * (109336 / 100000 : ℝ) ^ 2 := by norm_num
        _ = (Real.sqrt 2 * (109336 / 100000 : ℝ)) ^ 2 := by rw [mul_pow, hs2_sq]
    have hnn : 0 ≤ Real.sqrt 2 * (109336 / 100000 : ℝ) := by positivity
    nlinarith [hsq, hnn]
  have hkg2_pos : 0 < kg2 := lt_of_lt_of_le hs2_pos hkg2
  have hprod_lt : (154624 / 100000 : ℝ) < kg2 * kgFixed3to2 6 6 := by
    have h1 : Real.sqrt 2 * (109336 / 100000 : ℝ) ≤ kg2 * (109336 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right hkg2 (by norm_num)
    have h2 : kg2 * (109336 / 100000 : ℝ) < kg2 * kgFixed3to2 6 6 :=
      mul_lt_mul_of_pos_left hkg6 hkg2_pos
    linarith
  exact ⟨by linarith, hprod_lt, mul_le_mul_of_nonneg_left hkg_mono (le_of_lt hkg2_pos)⟩

end IcosahedralGrothendieck
