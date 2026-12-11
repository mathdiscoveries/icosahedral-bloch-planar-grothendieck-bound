/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
# Core Definitions: Icosahedral Conference Bell Family & Spatial-to-Planar Grothendieck Constant

Public specification definitions for two-qubit Werner states, complex vs. real Pauli observables,
unbiased unsharp Pauli measurements, classical (`S⁰`), planar (`S¹`), spatial (`S²`), and `d`-dimensional
(`S^{d-1}`) Bell correlation functionals, the `6 × 6` icosahedral Seidel conference family
`M_μ = S + μ I_6`, the integer witness matrix `M_{5,2} = 5 S + 2 I_6`, the rational stereographic
Bloch witness `uWit`, and the planar bifurcation curve and degree-6 ceiling polynomial.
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

/-- Cubic polynomial `5 t^3 - 5 t^2 - 5 t + 1` governing the optimal scaled shift `t = μ / √5`. -/
def icoCubicT (t : ℝ) : ℝ :=
  5 * t ^ 3 - 5 * t ^ 2 - 5 * t + 1

/-- Degree-6 polynomial `r^6 - 52 r^4 + 48 r^2 + 16` whose root in `(1, 2)` is the icosahedral ceiling `r_ico`. -/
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

end IcosahedralGrothendieck
