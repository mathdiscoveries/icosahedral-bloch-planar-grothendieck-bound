/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Palomar Challenge: Certified Six-Setting Bounds and Planar Witness Bifurcation for the Spatial-to-Planar Grothendieck Constant `K_G(3 ↦ 2)` and Complex-over-Real Qubit Nonlocality

Standalone Palomar challenge specification exposing all 36 public definitions and all 38 compared
theorems of `IcosahedralGrothendieck` (covering Theorems 1–7 and supporting lemmas) with zero
proof-helper leakage and zero tactic blocks inside definitions.
-/

@[expose] public section

namespace IcosahedralGrothendieck

/-- Unit sphere condition `∑_{k=0}^{d-1} u_k^2 = 1` in `ℝ^d`. -/
def unitVecD {d : ℕ} (u : Fin d → ℝ) : Prop :=
  ∑ k : Fin d, (u k) ^ 2 = 1

/-- Standard Euclidean inner product `∑_{k=0}^{d-1} u_k v_k` in `ℝ^d`. -/
def dotD {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, u k * v k

/-- Bloch unit sphere condition `u_0^2 + u_1^2 + u_2^2 = 1` in `ℝ^3`. -/
def unitVec3 (u : Fin 3 → ℝ) : Prop :=
  ∑ k : Fin 3, (u k) ^ 2 = 1

/-- Euclidean inner product in `ℝ^3`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ k : Fin 3, u k * v k

/-- Planar unit circle condition `a_0^2 + a_1^2 = 1` in `ℝ^2`. -/
def unitVec2 (a : Fin 2 → ℝ) : Prop :=
  ∑ k : Fin 2, (a k) ^ 2 = 1

/-- Euclidean inner product in `ℝ^2`. -/
def dot2 (a b : Fin 2 → ℝ) : ℝ :=
  ∑ k : Fin 2, a k * b k

/-- Binary classical outcome `±1` associated with a Boolean value (`true ↦ 1`, `false ↦ -1`). -/
def signVal (s : Bool) : ℝ :=
  if s then 1 else -1

/-- Classical deterministic local hidden-variable (LHV) Bell bilinear form on `{±1}^m × {±1}^n`. -/
def classicalBellVal {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin m → Bool) (b : Fin n → Bool) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, M i j * signVal (a i) * signVal (b j)

/-- Planar (`S¹`, real-qubit / equatorial) Bell correlation functional. -/
def quantum2BellVal {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin m → Fin 2 → ℝ) (b : Fin n → Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, M i j * dot2 (a i) (b j)

/-- Spatial (`S²`, full complex qubit Bloch sphere) Bell correlation functional. -/
def quantum3BellVal {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, M i j * dot3 (u i) (v j)

/-- General `d`-dimensional (`S^{d-1}`, rank-`d` Tsirelson) Bell correlation functional. -/
def quantumDBellVal {d m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → Fin d → ℝ) (v : Fin n → Fin d → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, M i j * dotD (u i) (v j)

/-- Two-sided classical LHV bound `|classicalBellVal M a b| ≤ B` over all sign assignments. -/
def HasClassicalBound {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (B : ℝ) : Prop :=
  ∀ (a : Fin m → Bool) (b : Fin n → Bool), |classicalBellVal M a b| ≤ B

/-- Planar (`S¹`) Bell upper bound `quantum2BellVal M a b ≤ B₂` over all unit-circle strategies. -/
def HasPlanarBound {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (B₂ : ℝ) : Prop :=
  ∀ (a : Fin m → Fin 2 → ℝ) (b : Fin n → Fin 2 → ℝ),
    (∀ i, unitVec2 (a i)) → (∀ j, unitVec2 (b j)) → quantum2BellVal M a b ≤ B₂

/-- Shared-plane coplanarity in `ℝ^3`: all measurement directions `u i` and `v j` lie in a common
2D linear subspace spanned by an orthonormal pair `(e₁, e₂)`. -/
def AreCoplanarInR3 {m n : ℕ} (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ) : Prop :=
  ∃ (e₁ e₂ : Fin 3 → ℝ),
    unitVec3 e₁ ∧ unitVec3 e₂ ∧ dot3 e₁ e₂ = 0 ∧
    (∀ i : Fin m, ∃ a₀ a₁ : ℝ, u i = fun k => a₀ * e₁ k + a₁ * e₂ k) ∧
    (∀ j : Fin n, ∃ b₀ b₁ : ℝ, v j = fun k => b₀ * e₁ k + b₁ * e₂ k)

/-- Algebraic `SO(2)` gauge rotation sending `c ∈ S¹` to `(1, 0)` without trigonometric functions. -/
def rotBy (c w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![c 0 * w 0 + c 1 * w 1, -c 1 * w 0 + c 0 * w 1]

/-- Symmetric `6 × 6` 5-wheel Seidel conference matrix `S` satisfying `S^2 = 5 I_6`. -/
def seidelS : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 1, 1, 1, 1, 1;
     1, 0, 1, -1, -1, 1;
     1, 1, 0, 1, -1, -1;
     1, -1, 1, 0, 1, -1;
     1, -1, -1, 1, 0, 1;
     1, 1, -1, -1, 1, 0]

/-- One-parameter icosahedral conference Bell family `M_μ = S + μ I_6`. -/
def icosahedralBellMat (μ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  seidelS + μ • (1 : Matrix (Fin 6) (Fin 6) ℝ)

/-- Explicit integer Bell witness matrix `M_{5,2} = 5 S + 2 I_6`. -/
def icosahedral52Mat : Matrix (Fin 6) (Fin 6) ℝ :=
  (5 : ℝ) • seidelS + (2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)

/-- Standard `2 × 2` CHSH Bell matrix `[[1, 1], [1, -1]]`. -/
def chshMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1;
     1, -1]

/-- Six exact rational stereographic Bloch unit vectors `u_0, …, u_5 ∈ ℚ^3 ∩ S^2`. -/
noncomputable def uWit : Fin 6 → Fin 3 → ℝ :=
  ![ ![0, 0, 1],
     ![25632 / 28657, 0, 12815 / 28657],
     ![5202 / 18827, 16014 / 18827, 8423 / 18827],
     ![-8586 / 11863, 6237 / 11863, 5302 / 11863],
     ![-8586 / 11863, -6237 / 11863, 5302 / 11863],
     ![5202 / 18827, -16014 / 18827, 8423 / 18827] ]

/-- Traceless single-qubit Pauli observable `A(u) = u_0 σ_x + u_1 σ_y + u_2 σ_z ∈ ℂ^{2 × 2}`. -/
noncomputable def pauliObs (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(u 2 : ℂ), (u 0 : ℂ) - Complex.I * (u 1 : ℂ);
     (u 0 : ℂ) + Complex.I * (u 1 : ℂ), -((u 2 : ℂ))]

/-- Unbiased unsharp dichotomic Pauli observable `A_η(u) = η A(u)` for sharpness `η ∈ ℝ`. -/
noncomputable def unsharpPauliObs (η : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (η : ℂ) • pauliObs u

/-- Explicit `4 × 4` Kronecker product `A ⊗ B` in the computational basis `(|00⟩, |01⟩, |10⟩, |11⟩)`. -/
def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![A 0 0 * B 0 0, A 0 0 * B 0 1, A 0 1 * B 0 0, A 0 1 * B 0 1;
     A 0 0 * B 1 0, A 0 0 * B 1 1, A 0 1 * B 1 0, A 0 1 * B 1 1;
     A 1 0 * B 0 0, A 1 0 * B 0 1, A 1 1 * B 0 0, A 1 1 * B 0 1;
     A 1 0 * B 1 0, A 1 0 * B 1 1, A 1 1 * B 1 0, A 1 1 * B 1 1]

/-- Two-qubit singlet projector `|ψ⁻⟩⟨ψ⁻|` with `|ψ⁻⟩ = (|01⟩ - |10⟩) / √2`. -/
noncomputable def singletProj : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(0 : ℂ), 0, 0, 0;
     0, (1 / 2 : ℂ), -(1 / 2 : ℂ), 0;
     0, -(1 / 2 : ℂ), (1 / 2 : ℂ), 0;
     0, 0, 0, 0]

/-- Two-qubit Werner density matrix `ρ_V = V |ψ⁻⟩⟨ψ⁻| + ((1 - V) / 4) I_4`. -/
noncomputable def wernerState (V : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (V : ℂ) • singletProj + (((1 - V) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

/-- Expected Bell value on `wernerState V` under projective Pauli measurements `A(u_i) ⊗ A(v_j)`. -/
noncomputable def wernerBellCorr {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (V : ℝ)
    (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n,
    M i j * (Matrix.trace (kron2 (pauliObs (u i)) (pauliObs (v j)) * wernerState V)).re

/-- Expected Bell value on `wernerState V` under unsharp Pauli measurements `A_{η_A}(u_i) ⊗ A_{η_B}(v_j)`. -/
noncomputable def unsharpWernerBellCorr {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (V ηA ηB : ℝ)
    (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n,
    M i j *
      (Matrix.trace (kron2 (unsharpPauliObs ηA (u i)) (unsharpPauliObs ηB (v j)) * wernerState V)).re

/-- Piecewise analytical planar witness curve for `M_μ = S + μ I_6`:
`6 √((5 - μ^2) / (1 - μ^2))` for `μ ≤ √2 - 1` and `12 + 6 μ` for `μ > √2 - 1`. -/
noncomputable def planarWitnessCurve (μ : ℝ) : ℝ :=
  if μ ≤ Real.sqrt 2 - 1 then
    6 * Real.sqrt ((5 - μ ^ 2) / (1 - μ ^ 2))
  else
    12 + 6 * μ

/-- Auxiliary cubic polynomial `5 t^3 - 5 t^2 - 5 t + 1` used in the degree-6 ceiling proof. -/
def icoCubicT (t : ℝ) : ℝ :=
  5 * t ^ 3 - 5 * t ^ 2 - 5 * t + 1

/-- Degree-6 polynomial `r^6 - 52 r^4 + 48 r^2 + 16` whose unique root in `[1, 5]` is `r_ico`. -/
def icoDegree6Poly (r : ℝ) : ℝ :=
  r ^ 6 - 52 * r ^ 4 + 48 * r ^ 2 + 16

/-- Exact classical LHV optimum `SDP_1(M) = sup_{a,b ∈ {±1}} classicalBellVal M a b`. -/
noncomputable def sdp1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup {x : ℝ | ∃ (a : Fin m → Bool) (b : Fin n → Bool), classicalBellVal M a b = x}

/-- Exact planar optimum `SDP_2(M) = sup_{a_i,b_j ∈ S¹} quantum2BellVal M a b`. -/
noncomputable def sdp2 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup {x : ℝ | ∃ (a : Fin m → Fin 2 → ℝ) (b : Fin n → Fin 2 → ℝ),
    (∀ i, unitVec2 (a i)) ∧ (∀ j, unitVec2 (b j)) ∧ quantum2BellVal M a b = x}

/-- Exact spatial Bloch optimum `SDP_3(M) = sup_{u_i,v_j ∈ S²} quantum3BellVal M u v`. -/
noncomputable def sdp3 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup {x : ℝ | ∃ (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ),
    (∀ i, unitVec3 (u i)) ∧ (∀ j, unitVec3 (v j)) ∧ quantum3BellVal M u v = x}

/-- Fixed-dimension spatial-to-planar Grothendieck constant
`K_G^{(m,n)}(3 ↦ 2) = sup_{M ≠ 0} SDP_3(M) / SDP_2(M)`. -/
noncomputable def kgFixed3to2 (m n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (M : Matrix (Fin m) (Fin n) ℝ), M ≠ 0 ∧ sdp3 M / sdp2 M = r}

/-- Spatial-to-planar Grothendieck constant
`K_G(3 ↦ 2) = sup_{m,n} sup_{M ≠ 0} SDP_3(M) / SDP_2(M)`. -/
noncomputable def kg3to2 : ℝ :=
  sSup {r : ℝ | ∃ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), M ≠ 0 ∧ sdp3 M / sdp2 M = r}

/-- Planar-to-classical Grothendieck constant
`K_G(2) = sup_{m,n} sup_{M ≠ 0} SDP_2(M) / SDP_1(M)`. -/
noncomputable def kg2 : ℝ :=
  sSup {r : ℝ | ∃ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), M ≠ 0 ∧ sdp2 M / sdp1 M = r}


/-! ## Compared Theorems -/

/-- Every Pauli observable `pauliObs u` is Hermitian (`A(u)† = A(u)`). -/
theorem pauliObs_conjTranspose (u : Fin 3 → ℝ) :
    (pauliObs u).conjTranspose = pauliObs u := by
  sorry

/-- Every Pauli observable `pauliObs u` is traceless (`Tr A(u) = 0`). -/
theorem pauliObs_trace (u : Fin 3 → ℝ) :
    Matrix.trace (pauliObs u) = 0 := by
  sorry

/-- On the Bloch sphere `unitVec3 u`, `pauliObs u` is an involution (`A(u)^2 = I_2`). -/
theorem pauliObs_sq (u : Fin 3 → ℝ) (hu : unitVec3 u) :
    pauliObs u * pauliObs u = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  sorry

/-- Exact characterization of real-valued ("rebit" / equatorial) Pauli observables:
every matrix entry of `pauliObs u` has zero imaginary part if and only if `u 1 = 0`. -/
theorem theorem1_pauliObs_real_iff (u : Fin 3 → ℝ) :
    (∀ k l : Fin 2, (pauliObs u k l).im = 0) ↔ u 1 = 0 := by
  sorry

/-- Unit trace `Tr ρ_V = 1` of the two-qubit Werner state for every `V ∈ ℝ`. -/
theorem wernerState_trace (V : ℝ) :
    Matrix.trace (wernerState V) = 1 := by
  sorry

/-- Hermiticity `ρ_V† = ρ_V` of the two-qubit Werner state. -/
theorem wernerState_conjTranspose (V : ℝ) :
    (wernerState V).conjTranspose = wernerState V := by
  sorry

/-- Exact Hermitian quadratic-form positivity characterization of `wernerState V`:
`ψ† ρ_V ψ` is real and nonnegative for all `ψ ∈ ℂ^4` if and only if `-1/3 ≤ V ∧ V ≤ 1`. -/
theorem theorem1_wernerState_posSemidef_iff (V : ℝ) :
    (∀ ψ : Fin 4 → ℂ,
      0 ≤ (∑ i : Fin 4, ∑ j : Fin 4, star (ψ i) * wernerState V i j * ψ j).re ∧
      (∑ i : Fin 4, ∑ j : Fin 4, star (ψ i) * wernerState V i j * ψ j).im = 0) ↔
    (-1 / 3 : ℝ) ≤ V ∧ V ≤ 1 := by
  sorry

/-- Theorem 1 (Born-Rule Correlation Bridge): on `wernerState V`, local Pauli observables
`pauliObs u` and `pauliObs v` satisfy `Tr[(A(u) ⊗ A(v)) ρ_V] = -(V ⟨u, v⟩)`. -/
theorem theorem1_werner_pauli_born_trace (V : ℝ) (u v : Fin 3 → ℝ) :
    Matrix.trace (kron2 (pauliObs u) (pauliObs v) * wernerState V) =
      -((V * dot3 u v : ℝ) : ℂ) := by
  sorry

/-- Unbiased unsharp Pauli Born-rule trace correlation:
`Tr[(A_{η_A}(u) ⊗ A_{η_B}(v)) ρ_V] = -(V η_A η_B ⟨u, v⟩)`. -/
theorem unsharp_werner_pauli_born_trace (V ηA ηB : ℝ) (u v : Fin 3 → ℝ) :
    Matrix.trace (kron2 (unsharpPauliObs ηA u) (unsharpPauliObs ηB v) * wernerState V) =
      -((V * ηA * ηB * dot3 u v : ℝ) : ℂ) := by
  sorry

/-- Identity relating `wernerBellCorr M V u v` to `quantum3BellVal` via antipodal Bob settings `-v`. -/
theorem wernerBellCorr_eq_quantum3 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (V : ℝ)
    (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ) :
    wernerBellCorr M V u v = V * quantum3BellVal M u (fun j k => -(v j k)) := by
  sorry

/-- Identity relating `unsharpWernerBellCorr M V ηA ηB u v` to `quantum3BellVal`. -/
theorem unsharpWernerBellCorr_eq_quantum3 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (V ηA ηB : ℝ) (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ) :
    unsharpWernerBellCorr M V ηA ηB u v =
      (V * ηA * ηB) * quantum3BellVal M u (fun j k => -(v j k)) := by
  sorry

/-- Every shared-plane Bloch strategy (`AreCoplanarInR3 u v`) reduces isometrically to `S¹` and
therefore obeys any `HasPlanarBound M B₂`. -/
theorem coplanar_quantum3_le_planarBound {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (B₂ : ℝ)
    (hB : HasPlanarBound M B₂)
    (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ)
    (hu : ∀ i, unitVec3 (u i)) (hv : ∀ j, unitVec3 (v j))
    (hcop : AreCoplanarInR3 u v) :
    quantum3BellVal M u v ≤ B₂ := by
  sorry

/-- Real Pauli observables (`Im A(u_i) = 0`, `Im A(v_j) = 0`) lie in the equatorial `xz`-plane
and therefore satisfy `AreCoplanarInR3 u (fun j k => -(v j k))`. -/
theorem real_pauli_areCoplanar {m n : ℕ}
    (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ)
    (hu_real : ∀ i k l, (pauliObs (u i) k l).im = 0)
    (hv_real : ∀ j k l, (pauliObs (v j) k l).im = 0) :
    AreCoplanarInR3 u (fun j k => -(v j k)) := by
  sorry

/-- Theorem 1 (Complex-over-Real & Non-Coplanar Separation):
if `V > 0`, `HasPlanarBound M B₂`, and `B₂ < quantum3BellVal M u v` on Bloch unit-vector families,
then `(u, -v)` satisfies `V * B₂ < wernerBellCorr M V u (fun j k => -(v j k))`, rules out jointly
real Pauli observables at `(u, -v)`, and certifies `¬ AreCoplanarInR3 u v`
(combining `wernerBellCorr_eq_quantum3`, `coplanar_quantum3_le_planarBound`, and
`real_pauli_areCoplanar` separately yields `wernerBellCorr M V u v ≤ V * B₂` for `V ≥ 0` on real Pauli settings). -/
theorem theorem1_complex_over_real_witness {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (B₂ V : ℝ) (hV : 0 < V) (hB : HasPlanarBound M B₂)
    (u : Fin m → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ)
    (hu : ∀ i, unitVec3 (u i)) (hv : ∀ j, unitVec3 (v j))
    (hgap : B₂ < quantum3BellVal M u v) :
    V * B₂ < wernerBellCorr M V u (fun j k => -(v j k)) ∧
    ¬ ((∀ i k l, (pauliObs (u i) k l).im = 0) ∧
        (∀ j k l, (pauliObs (fun k' => -(v j k')) k l).im = 0)) ∧
    ¬ AreCoplanarInR3 u v := by
  sorry

/-- Symmetry `Sᵀ = S` of the `6 × 6` Seidel conference matrix. -/
theorem seidelS_transpose : seidelS.transpose = seidelS := by
  sorry

/-- Conference identity `S^2 = 5 I_6` of the `6 × 6` Seidel matrix. -/
theorem seidelS_sq : seidelS * seidelS = (5 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  sorry

/-- Theorem 2 (Matrix-Square SOS Identity):
`((√5 + μ)^2) I_6 - (S + μ I_6)^2 = (μ / √5) (√5 I_6 - S)^2`. -/
theorem theorem2_matrix_square_identity (μ : ℝ) :
    ((Real.sqrt 5 + μ) ^ 2) • (1 : Matrix (Fin 6) (Fin 6) ℝ) -
        icosahedralBellMat μ * icosahedralBellMat μ =
      (μ / Real.sqrt 5) •
        ((Real.sqrt 5 • (1 : Matrix (Fin 6) (Fin 6) ℝ) - seidelS) *
          (Real.sqrt 5 • (1 : Matrix (Fin 6) (Fin 6) ℝ) - seidelS)) := by
  sorry

/-- Theorem 2 (Universal Tsirelson Upper Bound across All Natural Dimensions `d`):
for every dimension `d : ℕ`, every `μ ≥ 0`, and all unit vectors `u, v : Fin 6 → Fin d → ℝ`,
`quantumDBellVal (icosahedralBellMat μ) u v ≤ 6 * (√5 + μ)`. -/
theorem theorem2_universal_tsirelson_upper (d : ℕ) (μ : ℝ) (hμ : 0 ≤ μ)
    (u v : Fin 6 → Fin d → ℝ) (hu : ∀ i, unitVecD (u i)) (hv : ∀ j, unitVecD (v j)) :
    quantumDBellVal (icosahedralBellMat μ) u v ≤ 6 * (Real.sqrt 5 + μ) := by
  sorry

/-- Theorem 2 (Exact Attainment for Every Dimension `d ≥ 3`):
for every `d ≥ 3` and every `μ ∈ ℝ`, there exist unit vectors `u, v : Fin 6 → Fin d → ℝ`
achieving `quantumDBellVal (icosahedralBellMat μ) u v = 6 * (√5 + μ)`. -/
theorem theorem2_universal_tsirelson_attained (d : ℕ) (hd : 3 ≤ d) (μ : ℝ) :
    ∃ (u v : Fin 6 → Fin d → ℝ),
      (∀ i, unitVecD (u i)) ∧
      (∀ j, unitVecD (v j)) ∧
      quantumDBellVal (icosahedralBellMat μ) u v = 6 * (Real.sqrt 5 + μ) := by
  sorry

/-- Specialization of Theorem 2 to `d = 3` (`quantum3BellVal`). -/
theorem theorem2_spatial_tsirelson_bound (μ : ℝ) (hμ : 0 ≤ μ)
    (u v : Fin 6 → Fin 3 → ℝ) (hu : ∀ i, unitVec3 (u i)) (hv : ∀ j, unitVec3 (v j)) :
    quantum3BellVal (icosahedralBellMat μ) u v ≤ 6 * (Real.sqrt 5 + μ) := by
  sorry

/-- Theorem 3 (Exact Classical LHV Upper Bound for All `μ ≥ 0`):
`HasClassicalBound (icosahedralBellMat μ) (max 12 (10 + 6 * μ))`. -/
theorem theorem3_classical_lhv_bound (μ : ℝ) (hμ : 0 ≤ μ)
    (a b : Fin 6 → Bool) :
    |classicalBellVal (icosahedralBellMat μ) a b| ≤ max 12 (10 + 6 * μ) := by
  sorry

/-- Theorem 3 (Classical LHV Attainment & Crossover at `μ = 1/3`):
for every `μ ≥ 0`, `HasClassicalBound (icosahedralBellMat μ) (max 12 (10 + 6 * μ))` holds and
some Boolean sign assignments `(a, b)` achieve `max 12 (10 + 6 * μ)`,
with regime crossover `max 12 (10 + 6 * μ) = 12` for `μ ≤ 1/3` and `= 10 + 6 * μ` for `1/3 ≤ μ`. -/
theorem theorem3_classical_lhv_attained_and_crossover (μ : ℝ) (hμ : 0 ≤ μ) :
    HasClassicalBound (icosahedralBellMat μ) (max 12 (10 + 6 * μ)) ∧
    (∃ a b : Fin 6 → Bool, classicalBellVal (icosahedralBellMat μ) a b = max 12 (10 + 6 * μ)) ∧
    (μ ≤ 1 / 3 → max 12 (10 + 6 * μ) = 12) ∧
    (1 / 3 ≤ μ → max 12 (10 + 6 * μ) = 10 + 6 * μ) := by
  sorry

/-- Exact classical LHV bound and attainment `SDP_1(5 S + 2 I_6) = 62` for `icosahedral52Mat`. -/
theorem theorem3_icosahedral52_classical_exact :
    HasClassicalBound icosahedral52Mat 62 ∧
    classicalBellVal icosahedral52Mat
      ![true, true, true, false, false, true]
      ![true, true, true, false, false, true] = 62 := by
  sorry

/-- Theorem 4 (Planar Witness Curve Attainment for All `μ ≥ 0`):
for every `μ ≥ 0`, there exist unit-circle configurations `(a, b) ∈ (S¹)^6 × (S¹)^6` achieving
`quantum2BellVal (icosahedralBellMat μ) a b = planarWitnessCurve μ`. -/
theorem theorem4_planar_witness_attained (μ : ℝ) (hμ : 0 ≤ μ) :
    ∃ (a b : Fin 6 → Fin 2 → ℝ),
      (∀ i, unitVec2 (a i)) ∧
      (∀ j, unitVec2 (b j)) ∧
      quantum2BellVal (icosahedralBellMat μ) a b = planarWitnessCurve μ := by
  sorry

/-- Theorem 4 (Branch Agreement & Scalar Sign Change at `μ_* = √2 - 1`):
at `μ_* = √2 - 1`, the two branch expressions `6 √((5 - μ_*^2)/(1 - μ_*^2))` and
`12 + 6 μ_*` agree, and the scalar `2 - 2 √2 + 2 μ`
is `< 0` for `μ < √2 - 1`, `= 0` at `μ = √2 - 1`, and `> 0` for `μ > √2 - 1`. -/
theorem theorem4_bifurcation_at_sqrt2_sub_one (μ : ℝ) :
    6 * Real.sqrt ((5 - (Real.sqrt 2 - 1) ^ 2) / (1 - (Real.sqrt 2 - 1) ^ 2)) =
      12 + 6 * (Real.sqrt 2 - 1) ∧
    (2 - 2 * Real.sqrt 2 + 2 * μ < 0 ↔ μ < Real.sqrt 2 - 1) ∧
    (2 - 2 * Real.sqrt 2 + 2 * μ = 0 ↔ μ = Real.sqrt 2 - 1) ∧
    (0 < 2 - 2 * Real.sqrt 2 + 2 * μ ↔ Real.sqrt 2 - 1 < μ) := by
  sorry

/-- Theorem 4 (Degree-6 Algebraic Ceiling Across the Icosahedral Family `M_μ`):
there exists a unique root `r_ico ∈ [1, 5]` of `icoDegree6Poly r = r^6 - 52 r^4 + 48 r^2 + 16 = 0`,
lying strictly in `(1098251 / 1000000, 1098252 / 1000000)`, such that for every `μ ≥ 0`, every
planar bound `HasPlanarBound (icosahedralBellMat μ) B₂`, and every spatial configuration
`u, v : Fin 6 → Fin 3 → ℝ` on `S^2`, `quantum3BellVal (icosahedralBellMat μ) u v ≤ r_ico * B₂`. -/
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
  sorry

/-- Theorem 4 (Strict Suboptimality of `planarWitnessCurve` at `μ = 3 / 10`):
there exist unit-circle strategies `a, b : Fin 6 → Fin 2 → ℝ` on `S¹` strictly exceeding
`planarWitnessCurve (3 / 10)` (`6 √(491 / 91)`), proving `planarWitnessCurve (3 / 10)` lies
strictly below the planar optimum for `icosahedralBellMat (3 / 10)`. -/
theorem theorem4_planar_witness_suboptimal_at_3_10 :
    ∃ (a b : Fin 6 → Fin 2 → ℝ),
      (∀ i, unitVec2 (a i)) ∧
      (∀ j, unitVec2 (b j)) ∧
      planarWitnessCurve (3 / 10) < quantum2BellVal (icosahedralBellMat (3 / 10)) a b := by
  sorry

/-- `rotBy c c = ![1, 0]` for every unit vector `c ∈ S¹`. -/
theorem rotBy_self (c : Fin 2 → ℝ) (hc : unitVec2 c) :
    rotBy c c = ![1, 0] := by
  sorry

/-- `rotBy c` preserves `S¹` whenever `unitVec2 c`. -/
theorem rotBy_unitVec2 (c w : Fin 2 → ℝ) (hc : unitVec2 c) (hw : unitVec2 w) :
    unitVec2 (rotBy c w) := by
  sorry

/-- `rotBy c` preserves planar inner products `dot2` whenever `unitVec2 c`. -/
theorem rotBy_dot2 (c w z : Fin 2 → ℝ) (hc : unitVec2 c) :
    dot2 (rotBy c w) (rotBy c z) = dot2 w z := by
  sorry

/-- Exact rational stereographic vectors `uWit` lie on the unit Bloch sphere `S^2`. -/
theorem uWit_unitVec3 (i : Fin 6) : unitVec3 (uWit i) := by
  sorry

/-- Exact rational spatial Bell value of `icosahedral52Mat = 5 S + 2 I_6` at `(uWit, uWit)`. -/
theorem theorem5_uWit_quantum3_exact :
    quantum3BellVal icosahedral52Mat uWit uWit =
      (113047216673478716847534 / 1429492989054183294457 : ℝ) := by
  sorry

/-- Theorem 5 (Certified Rational Planar SOS Upper Bound):
every planar configuration `a, b : Fin 6 → Fin 2 → ℝ` on `S¹` satisfies
`quantum2BellVal icosahedral52Mat a b ≤ 226029 / 3125` (`= 72.32928`). -/
theorem theorem5_icosahedral52_planar_bound
    (a b : Fin 6 → Fin 2 → ℝ) (ha : ∀ i, unitVec2 (a i)) (hb : ∀ j, unitVec2 (b j)) :
    quantum2BellVal icosahedral52Mat a b ≤ (226029 / 3125 : ℝ) := by
  sorry

/-- Supporting Certified Six-Setting Witness Ratio Exceeding `32 / (3 π^2)` and Gisin's `3 × 4` Bound:
`icosahedral52Mat` satisfies `HasPlanarBound icosahedral52Mat (226029 / 3125)`, and the certified
Bloch witness `uWit` achieves ratio
`quantum3BellVal icosahedral52Mat uWit uWit / (226029 / 3125) > 109336 / 100000 > 32 / (3 * π^2)`
as well as `> √3 * (√5 - 1) / 2`. -/
theorem theorem5_icosahedral52_witness_ratio_exceeds_32_div_3pi_sq :
    HasPlanarBound icosahedral52Mat (226029 / 3125 : ℝ) ∧
    (∀ i : Fin 6, unitVec3 (uWit i)) ∧
    (109336 / 100000 : ℝ) <
      quantum3BellVal icosahedral52Mat uWit uWit / (226029 / 3125 : ℝ) ∧
    32 / (3 * Real.pi ^ 2) < (109336 / 100000 : ℝ) ∧
    Real.sqrt 3 * (Real.sqrt 5 - 1) / 2 < (109336 / 100000 : ℝ) := by
  sorry

/-- Main Theorem (Certified Spatial-to-Planar Grothendieck Supremum Lower Bound):
`109336 / 100000 < K_G^{(6,6)}(3 ↦ 2) ≤ K_G(3 ↦ 2)`, strictly exceeding both the continuum
bound `32 / (3 π^2)` and Gisin's `3 × 4` bound `√3 (√5 - 1) / 2`. -/
theorem theorem5_kg3to2_supremum_lower :
    (109336 / 100000 : ℝ) < kgFixed3to2 6 6 ∧
    kgFixed3to2 6 6 ≤ kg3to2 ∧
    32 / (3 * Real.pi ^ 2) < kgFixed3to2 6 6 ∧
    Real.sqrt 3 * (Real.sqrt 5 - 1) / 2 < kgFixed3to2 6 6 := by
  sorry

/-- Classical upper bound `2` and planar `S¹` attainment `2 √2` for `chshMat`. -/
theorem theorem6_chsh_planar_ratio_sqrt2 :
    HasClassicalBound chshMat 2 ∧
    ∃ (a b : Fin 2 → Fin 2 → ℝ),
      (∀ i, unitVec2 (a i)) ∧
      (∀ j, unitVec2 (b j)) ∧
      quantum2BellVal chshMat a b = 2 * Real.sqrt 2 := by
  sorry

/-- Main Theorem (Strict Non-Factorization Gap Conditional on Atomic `K_G(3)` Upper Bound):
for any real `K3 ≤ 1455 / 1000` (such as the published upper bound `K_G(3) ≤ 1.455`),
`K3 < 154624 / 100000 < K_G(2) * K_G^{(6,6)}(3 ↦ 2) ≤ K_G(2) * K_G(3 ↦ 2)`. -/
theorem theorem6_strict_submultiplicativity_gap (K3 : ℝ) (hK3 : K3 ≤ 1455 / 1000) :
    K3 < (154624 / 100000 : ℝ) ∧
    (154624 / 100000 : ℝ) < kg2 * kgFixed3to2 6 6 ∧
    kg2 * kgFixed3to2 6 6 ≤ kg2 * kg3to2 := by
  sorry

/-- Theorem 7 (Unsharp Three-Tier Correlation Witness Thresholds on `icosahedral52Mat`):
for physical visibility `V ∈ [0, 1]`, measurement sharpnesses `ηA, ηB ∈ [0, 1]`, and Bloch unit
vectors `u, v : Fin 6 → Fin 3 → ℝ`:
1. `unsharpWernerBellCorr icosahedral52Mat V ηA ηB u v ≤ 30 * √5 + 12`,
2. whenever `AreCoplanarInR3 u (fun j k => -(v j k))` or all Pauli entries of `u, v` are real,
   `unsharpWernerBellCorr icosahedral52Mat V ηA ηB u v ≤ 226029 / 3125`,
3. any observed value `W = unsharpWernerBellCorr icosahedral52Mat V ηA ηB u v > 226029 / 3125`
   certifies `(226029 / 3125) / (30 * √5 + 12) < V * ηA * ηB`, rules out `AreCoplanarInR3 u (-v)`,
   and rules out real-Pauli measurements, and
4. at `V = ηA = ηB = 1`, `(uWit, -uWit)` strictly exceeds the planar threshold `226029 / 3125`
   (its exact rational value follows from `unsharpWernerBellCorr_eq_quantum3` and
   `theorem5_uWit_quantum3_exact`, while the classical threshold `62` is proved in
   `theorem3_icosahedral52_classical_exact`). -/
theorem theorem7_unsharp_three_tier_hierarchy
    (V ηA ηB : ℝ) (hV0 : 0 ≤ V) (hV1 : V ≤ 1)
    (hA0 : 0 ≤ ηA) (hA1 : ηA ≤ 1) (hB0 : 0 ≤ ηB) (hB1 : ηB ≤ 1)
    (u v : Fin 6 → Fin 3 → ℝ) (hu : ∀ i, unitVec3 (u i)) (hv : ∀ j, unitVec3 (v j)) :
    let vNeg : Fin 6 → Fin 3 → ℝ := fun j k => -(v j k)
    let W : ℝ := unsharpWernerBellCorr icosahedral52Mat V ηA ηB u v
    W ≤ 30 * Real.sqrt 5 + 12 ∧
    (AreCoplanarInR3 u vNeg → W ≤ (226029 / 3125 : ℝ)) ∧
    (((∀ i k l, (pauliObs (u i) k l).im = 0) ∧
      (∀ j k l, (pauliObs (v j) k l).im = 0)) → W ≤ (226029 / 3125 : ℝ)) ∧
    ((226029 / 3125 : ℝ) < W →
      (226029 / 3125 : ℝ) / (30 * Real.sqrt 5 + 12) < V * ηA * ηB ∧
      ¬ AreCoplanarInR3 u vNeg ∧
      ¬ ((∀ i k l, (pauliObs (u i) k l).im = 0) ∧
         (∀ j k l, (pauliObs (v j) k l).im = 0))) ∧
    (226029 / 3125 : ℝ) <
      unsharpWernerBellCorr icosahedral52Mat 1 1 1 uWit (fun j k => -(uWit j k)) := by
  sorry

end IcosahedralGrothendieck
