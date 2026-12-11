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
# Theorem 1 & Unsharp Born Bridge: Two-Qubit Werner States and Complex vs. Real Pauli Correlations

Formalizes:
1. Single-qubit Pauli observable properties: Hermiticity, trace zero, involution `A(u)^2 = I_2`
   on `S^2`, and real-entry characterization `(∀ k l, (A(u)_{kl}).im = 0) ↔ u_1 = 0`.
2. Two-qubit Werner density matrix properties: Hermiticity, unit trace, and exact Hermitian
   quadratic-form positivity `0 ≤ ψ† ρ_V ψ ↔ V ∈ [-1/3, 1]`.
3. Exact Born-rule trace correlation `Tr[(A(u) ⊗ A(v)) ρ_V] = -V ⟨u, v⟩` (and unsharp Lüders
   extension `Tr[(A_{η_A}(u) ⊗ A_{η_B}(v)) ρ_V] = -V η_A η_B ⟨u, v⟩`).
4. Reduction of all real-Pauli (`u_1 = 0`) and arbitrary shared-plane (`AreCoplanarInR3`)
   measurement strategies to `HasPlanarBound`, showing that under local qubit Pauli observables
   on two-qubit Werner states with `V > 0`, a strategy scoring `Q_3 > B_2` yields Werner
   correlation exceeding the calibrated planar cap `V * B_2` (or exceeding `B_2` uncalibrated
   in Theorem 7) and thereby excludes coplanar and real-Pauli explanations.
-/

@[expose] public section

namespace IcosahedralGrothendieck

/-- Every Pauli observable `pauliObs u` is Hermitian (`A(u)† = A(u)`). -/
theorem pauliObs_conjTranspose (u : Fin 3 → ℝ) :
    (pauliObs u).conjTranspose = pauliObs u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · apply Complex.ext <;>
        simp [pauliObs, Matrix.conjTranspose_apply]

/-- Every Pauli observable `pauliObs u` is traceless (`Tr A(u) = 0`). -/
theorem pauliObs_trace (u : Fin 3 → ℝ) :
    Matrix.trace (pauliObs u) = 0 := by
  simp [pauliObs, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- On the Bloch sphere `unitVec3 u`, `pauliObs u` is an involution (`A(u)^2 = I_2`). -/
theorem pauliObs_sq (u : Fin 3 → ℝ) (hu : unitVec3 u) :
    pauliObs u * pauliObs u = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [unitVec3, Fin.sum_univ_three, add_assoc] using hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    · apply Complex.ext <;>
        simp [pauliObs, Matrix.mul_apply, Fin.sum_univ_two] <;>
        nlinarith [hu']

/-- Exact characterization of real-valued ("rebit" / equatorial) Pauli observables:
every matrix entry of `pauliObs u` has zero imaginary part if and only if `u 1 = 0`. -/
theorem theorem1_pauliObs_real_iff (u : Fin 3 → ℝ) :
    (∀ k l : Fin 2, (pauliObs u k l).im = 0) ↔ u 1 = 0 := by
  constructor
  · intro h
    have h01 := h 0 1
    simp [pauliObs] at h01
    linarith
  · intro hu1 k l
    fin_cases k <;> fin_cases l <;> simp [pauliObs, hu1]

/-- Unit trace `Tr ρ_V = 1` of the two-qubit Werner state for every `V ∈ ℝ`. -/
theorem wernerState_trace (V : ℝ) :
    Matrix.trace (wernerState V) = 1 := by
  apply Complex.ext
  · simp [wernerState, singletProj, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
    norm_num
    ring
  · simp [wernerState, singletProj, Matrix.trace, Matrix.diag, Fin.sum_univ_four]

/-- Hermiticity `ρ_V† = ρ_V` of the two-qubit Werner state. -/
theorem wernerState_conjTranspose (V : ℝ) :
    (wernerState V).conjTranspose = wernerState V := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · apply Complex.ext <;>
        simp [wernerState, singletProj, Matrix.conjTranspose_apply]

/-- Exact Hermitian quadratic-form positivity characterization of `wernerState V`:
`ψ† ρ_V ψ` is real and nonnegative for all `ψ ∈ ℂ^4` if and only if `-1/3 ≤ V ∧ V ≤ 1`. -/
theorem theorem1_wernerState_posSemidef_iff (V : ℝ) :
    (∀ ψ : Fin 4 → ℂ,
      0 ≤ (∑ i : Fin 4, ∑ j : Fin 4, star (ψ i) * wernerState V i j * ψ j).re ∧
      (∑ i : Fin 4, ∑ j : Fin 4, star (ψ i) * wernerState V i j * ψ j).im = 0) ↔
    (-1 / 3 : ℝ) ≤ V ∧ V ≤ 1 := by
  constructor
  · intro h
    have h0 := (h ![1, 0, 0, 0]).1
    have h1 := (h ![0, 1, -1, 0]).1
    simp [Fin.sum_univ_four, wernerState, singletProj] at h0 h1
    constructor <;> linarith
  · rintro ⟨hV_lo, hV_hi⟩ ψ
    constructor
    · have hre :
        (∑ i : Fin 4, ∑ j : Fin 4, star (ψ i) * wernerState V i j * ψ j).re =
          ((1 - V) / 4) *
            ((ψ 0).re ^ 2 + (ψ 0).im ^ 2 + (ψ 3).re ^ 2 + (ψ 3).im ^ 2 +
              (((ψ 1).re + (ψ 2).re) ^ 2 + ((ψ 1).im + (ψ 2).im) ^ 2) / 2) +
          ((1 + 3 * V) / 8) *
            (((ψ 1).re - (ψ 2).re) ^ 2 + ((ψ 1).im - (ψ 2).im) ^ 2) := by
        simp [Fin.sum_univ_four, wernerState, singletProj]
        ring
      rw [hre]
      have h1 : 0 ≤ (1 - V) / 4 := by linarith
      have h2 : 0 ≤ (1 + 3 * V) / 8 := by linarith
      positivity
    · simp [Fin.sum_univ_four, wernerState, singletProj]
      ring

/-- Theorem 1 (Born-Rule Correlation Bridge): on `wernerState V`, local Pauli observables
`pauliObs u` and `pauliObs v` satisfy `Tr[(A(u) ⊗ A(v)) ρ_V] = -(V ⟨u, v⟩)`. -/
theorem theorem1_werner_pauli_born_trace (V : ℝ) (u v : Fin 3 → ℝ) :
    Matrix.trace (kron2 (pauliObs u) (pauliObs v) * wernerState V) =
      -((V * dot3 u v : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [kron2, pauliObs, wernerState, singletProj, dot3,
      Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_three]
    ring
  · simp [kron2, pauliObs, wernerState, singletProj, dot3,
      Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_three]
    ring

/-- Unsharp Lüders Born-rule trace correlation:
`Tr[(A_{η_A}(u) ⊗ A_{η_B}(v)) ρ_V] = -(V η_A η_B ⟨u, v⟩)`. -/
theorem unsharp_werner_pauli_born_trace (V ηA ηB : ℝ) (u v : Fin 3 → ℝ) :
    Matrix.trace (kron2 (unsharpPauliObs ηA u) (unsharpPauliObs ηB v) * wernerState V) =
      -((V * ηA * ηB * dot3 u v : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [kron2, unsharpPauliObs, pauliObs, wernerState, singletProj, dot3,
      Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_three]
    ring
  · simp [kron2, unsharpPauliObs, pauliObs, wernerState, singletProj, dot3,
      Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_three]
    ring

/-- Identity relating `wernerBellCorr M V u v` to `quantum3BellVal` via antipodal Bob settings `-v`. -/
theorem wernerBellCorr_eq_quantum3 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (V : ℝ)
    (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ) :
    wernerBellCorr M V u v = V * quantum3BellVal M u (fun j k => -(v j k)) := by
  simp only [wernerBellCorr, quantum3BellVal, theorem1_werner_pauli_born_trace,
    Complex.neg_re, Complex.ofReal_re, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [dot3, Fin.sum_univ_three]
  ring

/-- Identity relating `unsharpWernerBellCorr M V ηA ηB u v` to `quantum3BellVal`. -/
theorem unsharpWernerBellCorr_eq_quantum3 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (V ηA ηB : ℝ) (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ) :
    unsharpWernerBellCorr M V ηA ηB u v =
      (V * ηA * ηB) * quantum3BellVal M u (fun j k => -(v j k)) := by
  simp only [unsharpWernerBellCorr, quantum3BellVal, unsharp_werner_pauli_born_trace,
    Complex.neg_re, Complex.ofReal_re, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [dot3, Fin.sum_univ_three]
  ring

/-- Every shared-plane Bloch strategy (`AreCoplanarInR3 u v`) reduces isometrically to `S¹` and
therefore obeys any `HasPlanarBound M B₂`. -/
theorem coplanar_quantum3_le_planarBound {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (B₂ : ℝ)
    (hB : HasPlanarBound M B₂)
    (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ)
    (hu : ∀ i, unitVec3 (u i)) (hv : ∀ j, unitVec3 (v j))
    (hcop : AreCoplanarInR3 u v) :
    quantum3BellVal M u v ≤ B₂ := by
  rcases hcop with ⟨e₁, e₂, he₁, he₂, horth, hau, hbv⟩
  choose a₀ a₁ ha_eq using hau
  choose b₀ b₁ hb_eq using hbv
  let a : Fin m → Fin 2 → ℝ := fun i => ![a₀ i, a₁ i]
  let b : Fin n → Fin 2 → ℝ := fun j => ![b₀ j, b₁ j]
  have he₁' : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by
    simpa [unitVec3, Fin.sum_univ_three, add_assoc] using he₁
  have he₂' : e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2 = 1 := by
    simpa [unitVec3, Fin.sum_univ_three, add_assoc] using he₂
  have horth' : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2 = 0 := by
    simpa [dot3, Fin.sum_univ_three, add_assoc] using horth
  have ha_unit : ∀ i, unitVec2 (a i) := by
    intro i
    have hui := hu i
    rw [ha_eq i] at hui
    simp only [unitVec3, Fin.sum_univ_three] at hui
    simp only [unitVec2, Fin.sum_univ_two, a, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc a₀ i ^ 2 + a₁ i ^ 2
        = a₀ i ^ 2 * (e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2) +
            a₁ i ^ 2 * (e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2) +
            2 * a₀ i * a₁ i * (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2) := by
          rw [he₁', he₂', horth']; ring
      _ = (a₀ i * e₁ 0 + a₁ i * e₂ 0) ^ 2 + (a₀ i * e₁ 1 + a₁ i * e₂ 1) ^ 2 +
            (a₀ i * e₁ 2 + a₁ i * e₂ 2) ^ 2 := by ring
      _ = 1 := hui
  have hb_unit : ∀ j, unitVec2 (b j) := by
    intro j
    have hvj := hv j
    rw [hb_eq j] at hvj
    simp only [unitVec3, Fin.sum_univ_three] at hvj
    simp only [unitVec2, Fin.sum_univ_two, b, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc b₀ j ^ 2 + b₁ j ^ 2
        = b₀ j ^ 2 * (e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2) +
            b₁ j ^ 2 * (e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2) +
            2 * b₀ j * b₁ j * (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2) := by
          rw [he₁', he₂', horth']; ring
      _ = (b₀ j * e₁ 0 + b₁ j * e₂ 0) ^ 2 + (b₀ j * e₁ 1 + b₁ j * e₂ 1) ^ 2 +
            (b₀ j * e₁ 2 + b₁ j * e₂ 2) ^ 2 := by ring
      _ = 1 := hvj
  have hval : quantum3BellVal M u v = quantum2BellVal M a b := by
    simp only [quantum3BellVal, quantum2BellVal]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [ha_eq i, hb_eq j]
    simp only [dot3, dot2, Fin.sum_univ_three, Fin.sum_univ_two, a, b,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (a₀ i * e₁ 0 + a₁ i * e₂ 0) * (b₀ j * e₁ 0 + b₁ j * e₂ 0) +
           (a₀ i * e₁ 1 + a₁ i * e₂ 1) * (b₀ j * e₁ 1 + b₁ j * e₂ 1) +
           (a₀ i * e₁ 2 + a₁ i * e₂ 2) * (b₀ j * e₁ 2 + b₁ j * e₂ 2)
        = a₀ i * b₀ j * (e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2) +
            a₁ i * b₁ j * (e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2) +
            (a₀ i * b₁ j + a₁ i * b₀ j) * (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2) := by ring
      _ = a₀ i * b₀ j + a₁ i * b₁ j := by rw [he₁', he₂', horth']; ring
  rw [hval]
  exact hB a b ha_unit hb_unit

/-- Real Pauli observables (`Im A(u_i) = 0`, `Im A(v_j) = 0`) lie in the equatorial `xz`-plane
and therefore satisfy `AreCoplanarInR3 u (fun j k => -(v j k))`. -/
theorem real_pauli_areCoplanar {m n : ℕ}
    (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ)
    (hu_real : ∀ i k l, (pauliObs (u i) k l).im = 0)
    (hv_real : ∀ j k l, (pauliObs (v j) k l).im = 0) :
    AreCoplanarInR3 u (fun j k => -(v j k)) := by
  refine ⟨![1, 0, 0], ![0, 0, 1], ?_, ?_, ?_, ?_, ?_⟩
  · simp [unitVec3, Fin.sum_univ_three]
  · simp [unitVec3, Fin.sum_univ_three]
  · simp [dot3, Fin.sum_univ_three]
  · intro i
    have hi1 : u i 1 = 0 := (theorem1_pauliObs_real_iff (u i)).mp (hu_real i)
    refine ⟨u i 0, u i 2, ?_⟩
    ext k
    fin_cases k <;> simp [hi1]
  · intro j
    have hj1 : v j 1 = 0 := (theorem1_pauliObs_real_iff (v j)).mp (hv_real j)
    refine ⟨-(v j 0), -(v j 2), ?_⟩
    ext k
    fin_cases k <;> simp [hj1]

/-- Theorem 1 (Real-Qubit & Coplanar Werner Bound + Complex-over-Real Separation):
for `V ≥ 0` and any `HasPlanarBound M B₂`, all real-Pauli strategies obey `wernerBellCorr M V u v ≤ V * B₂`;
conversely, if `V > 0` and `quantum3BellVal M u v > B₂` on Bloch unit vectors, then `(u, -v)`
strictly exceeds `V * B₂` and rules out both real-Pauli observables and shared-plane coplanarity. -/
theorem theorem1_complex_over_real_witness {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (B₂ V : ℝ) (hV : 0 < V) (hB : HasPlanarBound M B₂)
    (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ)
    (hu : ∀ i, unitVec3 (u i)) (hv : ∀ j, unitVec3 (v j))
    (hgap : B₂ < quantum3BellVal M u v) :
    V * B₂ < wernerBellCorr M V u (fun j k => -(v j k)) ∧
    ¬ ((∀ i k l, (pauliObs (u i) k l).im = 0) ∧
        (∀ j k l, (pauliObs (fun k' => -(v j k')) k l).im = 0)) ∧
    ¬ AreCoplanarInR3 u v := by
  have hneg_neg : (fun j k => - -(v j k)) = v := by
    ext j k; ring
  have hw : wernerBellCorr M V u (fun j k => -(v j k)) = V * quantum3BellVal M u v := by
    rw [wernerBellCorr_eq_quantum3, hneg_neg]
  have hstrict : V * B₂ < wernerBellCorr M V u (fun j k => -(v j k)) := by
    rw [hw]
    exact mul_lt_mul_of_pos_left hgap hV
  refine ⟨hstrict, ?_, ?_⟩
  · rintro ⟨hu_real, hv_real⟩
    have hcop := real_pauli_areCoplanar u (fun j k => -(v j k)) hu_real hv_real
    rw [hneg_neg] at hcop
    have hle := coplanar_quantum3_le_planarBound M B₂ hB u v hu hv hcop
    linarith
  · intro hcop
    have hle := coplanar_quantum3_le_planarBound M B₂ hB u v hu hv hcop
    linarith

end IcosahedralGrothendieck
