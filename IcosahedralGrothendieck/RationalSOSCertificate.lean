/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import IcosahedralGrothendieck.Defs
public import IcosahedralGrothendieck.WernerBridge
public import IcosahedralGrothendieck.IcosahedralSpectral
public import IcosahedralGrothendieck.RationalSOSCertCore
public import IcosahedralGrothendieck.CertEP
public import IcosahedralGrothendieck.CertEM
public import IcosahedralGrothendieck.CertOP
public import IcosahedralGrothendieck.CertOM
public import IcosahedralGrothendieck.CertPoly
public import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorems 5, 6, & 7: Certified Six-Setting Rational Bound on `K_G(3 ↦ 2)`, Submultiplicativity Gap, & Unsharp Witness Hierarchy

Formalizes:
1. Semantic bridge from the zero-Mathlib `CertCore` integer quadratic-form and modulo-circle
   polynomial evaluators (`CertEP`, `CertEM`, `CertOP`, `CertOM`, `CertPoly`) to `ℝ`, proving
   `HasPlanarBound icosahedral52Mat (226029 / 3125)`.
2. **Theorem 5:** Exact rational stereographic Bloch unit vectors `uWit` achieving
   `quantum3BellVal icosahedral52Mat uWit uWit = 113047216673478716847534 / 1429492989054183294457`,
   `SO(2)` gauge invariance of `rotBy`, `HasPlanarBound icosahedral52Mat (226029 / 3125)`, and the
   certified six-setting lower bound
   `quantum3BellVal icosahedral52Mat uWit uWit / (226029 / 3125) > 109336 / 100000 > 32 / (3 * π^2)`
   (and `> √3 * (√5 - 1) / 2`).
3. **Theorem 6:** Exact CHSH planar-to-classical ratio `√2` (`HasClassicalBound chshMat 2` and
   planar attainment `2 * √2`) combined with Theorem 5 to establish the strict multiplicative
   non-factorization gap `√2 * (Q_{3,ℚ} / B_{2,ℚ}) > 154624 / 100000 > 15163 / 10000 > 14546 / 10000`.
4. **Theorem 7:** Three-tier correlation witness hierarchy `(62, 226029 / 3125, 30 √5 + 12]` for
   unsharp Lüders Pauli measurements `A_{η_A}(u_i) ⊗ A_{η_B}(v_j)` on `wernerState V`.
-/

@[expose] public section

namespace IcosahedralGrothendieck

/-! ## Algebraic `SO(2)` Gauge Rotation Lemmas (`rotBy`) -/

/-- `rotBy c c = ![1, 0]` for every unit vector `c ∈ S¹`. -/
theorem rotBy_self (c : Fin 2 → ℝ) (hc : unitVec2 c) :
    rotBy c c = ![1, 0] := by
  ext k
  fin_cases k <;> simp [rotBy, unitVec2, Fin.sum_univ_two] at hc ⊢ <;> linarith

/-- `rotBy c` preserves `S¹` whenever `unitVec2 c`. -/
theorem rotBy_unitVec2 (c w : Fin 2 → ℝ) (hc : unitVec2 c) (hw : unitVec2 w) :
    unitVec2 (rotBy c w) := by
  simp only [unitVec2, Fin.sum_univ_two] at hc hw ⊢
  simp only [rotBy, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc (c 0 * w 0 + c 1 * w 1) ^ 2 + (-c 1 * w 0 + c 0 * w 1) ^ 2
      = (c 0 ^ 2 + c 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
    _ = 1 := by rw [hc, hw]; norm_num

/-- `rotBy c` preserves planar inner products `dot2` whenever `unitVec2 c`. -/
theorem rotBy_dot2 (c w z : Fin 2 → ℝ) (hc : unitVec2 c) :
    dot2 (rotBy c w) (rotBy c z) = dot2 w z := by
  simp only [unitVec2, Fin.sum_univ_two] at hc
  simp only [dot2, Fin.sum_univ_two, rotBy, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc (c 0 * w 0 + c 1 * w 1) * (c 0 * z 0 + c 1 * z 1) +
         (-c 1 * w 0 + c 0 * w 1) * (-c 1 * z 0 + c 0 * z 1)
      = (c 0 ^ 2 + c 1 ^ 2) * (w 0 * z 0 + w 1 * z 1) := by ring
    _ = w 0 * z 0 + w 1 * z 1 := by rw [hc]; ring

/-! ## Semantic Bridge from `CertCore` to `ℝ` -/

private theorem isZeroInt_iff (x : Int) : CertCore.isZeroInt x = true ↔ x = 0 := by
  match x with
  | .ofNat 0 => decide
  | .ofNat (_ + 1) => constructor <;> intro h <;> nomatch h
  | .negSucc _ => constructor <;> intro h <;> nomatch h

private theorem nonnegInt_iff (x : Int) : CertCore.nonnegInt x = true ↔ 0 ≤ x := by
  cases x <;> simp [CertCore.nonnegInt]

private theorem eqInt_iff (x y : Int) : CertCore.eqInt x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [CertCore.eqInt]

private theorem eqListInt_iff :
    ∀ (xs ys : List Int), CertCore.eqListInt xs ys = true ↔ xs = ys
  | [], [] => by simp [CertCore.eqListInt]
  | [], _ :: _ => by simp [CertCore.eqListInt]
  | _ :: _, [] => by simp [CertCore.eqListInt]
  | x :: xs, y :: ys => by
    simp [CertCore.eqListInt, eqInt_iff, eqListInt_iff xs ys]

@[simp]
private theorem strictInt_eq (z : Int) : CertCore.strictInt z = z := by
  cases z <;> rfl

private theorem cast_absInt (x : Int) : ((CertCore.absInt x : Int) : ℝ) = |(x : ℝ)| := by
  cases x with
  | ofNat n =>
    simp [CertCore.absInt]
  | negSucc n =>
    have hneg : (Int.negSucc n : ℝ) < 0 := by exact_mod_cast Int.negSucc_lt_zero n
    rw [abs_of_neg hneg]
    simp [CertCore.absInt, Int.negSucc_eq]

private def evalRowReal : List ℝ → List Int → ℝ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, q :: qs => (q : ℝ) * x + evalRowReal xs qs

private def evalQuadReal (vFull : List ℝ) : List ℝ → List (List Int) → ℝ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, row :: rows => x * evalRowReal vFull row + evalQuadReal vFull xs rows

private def sumSqRows (vFull : List ℝ) : List (List Int) → ℝ
  | [] => 0
  | r :: rs => (evalRowReal vFull r) ^ 2 + sumSqRows vFull rs

private def evalPenReal : List ℝ → List Int → ℝ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, p :: ps => (p : ℝ) * x ^ 2 + evalPenReal xs ps

@[simp]
private theorem evalRowReal_nil (v : List ℝ) : evalRowReal v [] = 0 := by
  cases v <;> rfl

@[simp]
private theorem evalQuadReal_nil (v u : List ℝ) : evalQuadReal v u [] = 0 := by
  cases u <;> rfl

@[simp]
private theorem evalPenReal_nil (v : List ℝ) : evalPenReal v [] = 0 := by
  cases v <;> rfl

private theorem sumSqRows_nonneg (vFull : List ℝ) :
    ∀ rs : List (List Int), 0 ≤ sumSqRows vFull rs
  | [] => le_rfl
  | _ :: rs => add_nonneg (sq_nonneg _) (sumSqRows_nonneg vFull rs)

private theorem evalRowReal_scaleRow (c : Int) :
    ∀ (v : List ℝ) (row : List Int),
      evalRowReal v (CertCore.scaleRow c row) = (c : ℝ) * evalRowReal v row
  | [], _ => by cases ‹List Int› <;> simp [evalRowReal]
  | _ :: _, [] => by simp [CertCore.scaleRow]
  | x :: xs, q :: qs => by
    simp only [CertCore.scaleRow, strictInt_eq, evalRowReal, Int.cast_mul,
      evalRowReal_scaleRow c xs qs]
    ring

private theorem evalQuadReal_scaleMat (c : Int) (v : List ℝ) :
    ∀ (u : List ℝ) (Q : List (List Int)),
      evalQuadReal v u (CertCore.scaleMat c Q) = (c : ℝ) * evalQuadReal v u Q
  | [], _ => by cases ‹List (List Int)› <;> simp [evalQuadReal]
  | _ :: _, [] => by simp [CertCore.scaleMat]
  | x :: xs, r :: rs => by
    simp only [CertCore.scaleMat, evalQuadReal, evalRowReal_scaleRow,
      evalQuadReal_scaleMat c v xs rs]
    ring

private theorem evalRowReal_subMulRow (c : Int) :
    ∀ (r mrow : List Int) (v : List ℝ),
      evalRowReal v (CertCore.subMulRow c r mrow) =
        evalRowReal v mrow - (c : ℝ) * evalRowReal v r
  | [], mrow, v => by simp [CertCore.subMulRow]
  | b :: bs, [], [] => by simp [evalRowReal]
  | b :: bs, [], x :: xs => by
    simp only [CertCore.subMulRow, strictInt_eq, evalRowReal, evalRowReal_nil,
      evalRowReal_subMulRow c bs [] xs]
    push_cast; ring
  | b :: bs, m :: ms, [] => by simp [evalRowReal]
  | b :: bs, m :: ms, x :: xs => by
    simp only [CertCore.subMulRow]
    cases hz : CertCore.isZeroInt b
    · simp only [Bool.false_eq_true, ↓reduceIte, strictInt_eq, evalRowReal,
        evalRowReal_subMulRow c bs ms xs]
      push_cast; ring
    · have hb : b = 0 := (isZeroInt_iff b).mp hz
      simp only [hb, ↓reduceIte, evalRowReal, Int.cast_zero, zero_mul, zero_add,
        evalRowReal_subMulRow c bs ms xs]
      ring

private theorem evalQuadReal_subOuter (rFull : List Int) (v : List ℝ) :
    ∀ (cs : List Int) (mrows : List (List Int)) (u : List ℝ),
      evalQuadReal v u (CertCore.subOuter rFull cs mrows) =
        evalQuadReal v u mrows - evalRowReal u cs * evalRowReal v rFull
  | [], mrows, u => by simp [CertCore.subOuter]
  | c :: cs, [], [] => by simp [evalQuadReal, evalRowReal]
  | c :: cs, [], x :: xs => by
    simp only [CertCore.subOuter, evalQuadReal, evalQuadReal_nil, evalRowReal, evalRowReal_nil,
      evalRowReal_subMulRow, evalQuadReal_subOuter rFull v cs [] xs]
    ring
  | c :: cs, mrow :: mrows, [] => by simp [evalQuadReal, evalRowReal]
  | c :: cs, mrow :: mrows, x :: xs => by
    simp only [CertCore.subOuter]
    cases hz : CertCore.isZeroInt c
    · simp only [Bool.false_eq_true, ↓reduceIte, evalQuadReal, evalRowReal,
        evalRowReal_subMulRow, evalQuadReal_subOuter rFull v cs mrows xs]
      ring
    · have hc : c = 0 := (isZeroInt_iff c).mp hz
      simp only [hc, ↓reduceIte, evalQuadReal, evalRowReal,
        Int.cast_zero, zero_mul, zero_add, evalQuadReal_subOuter rFull v cs mrows xs]
      ring

private theorem evalQuadReal_computeDelta (K2 : Int) (Q : List (List Int)) (v : List ℝ) :
    ∀ Rrows : List (List Int),
      (K2 : ℝ) * evalQuadReal v v Q =
        sumSqRows v Rrows + evalQuadReal v v (CertCore.computeDelta K2 Q Rrows)
  | [] => by simp [CertCore.computeDelta, sumSqRows, evalQuadReal_scaleMat]
  | r :: rs => by
    rw [evalQuadReal_computeDelta K2 Q v rs]
    simp only [CertCore.computeDelta, sumSqRows, evalQuadReal_subOuter]
    ring

private theorem splitFirstCol_sound (vHead : ℝ) (vTail : List ℝ) :
    ∀ (rows : List (List Int)) (col : List Int) (sub : List (List Int)) (u : List ℝ),
      CertCore.splitFirstCol rows = some (col, sub) →
      evalQuadReal (vHead :: vTail) u rows =
        vHead * evalRowReal u col + evalQuadReal vTail u sub
  | [], col, sub, u, h => by
    simp only [CertCore.splitFirstCol, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    cases u <;> simp [evalQuadReal, evalRowReal]
  | [] :: _, _, _, _, h => by simp [CertCore.splitFirstCol] at h
  | (c :: r) :: rows, col, sub, u, h => by
    simp only [CertCore.splitFirstCol] at h
    cases hsp : CertCore.splitFirstCol rows with
    | none => rw [hsp] at h; simp at h
    | some p =>
      rcases p with ⟨cs, rs⟩
      rw [hsp] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      cases u with
      | nil => simp [evalQuadReal, evalRowReal]
      | cons y u' =>
        simp only [evalQuadReal, evalRowReal, splitFirstCol_sound vHead vTail rows cs rs u' hsp]
        ring

private theorem evalPenReal_addAbsList :
    ∀ (off ps : List Int) (xs : List ℝ),
      evalPenReal xs (CertCore.addAbsList off ps) =
        evalPenReal xs (off.map CertCore.absInt) + evalPenReal xs ps
  | [], ps, xs => by simp [CertCore.addAbsList]
  | d :: ds, [], [] => by simp [evalPenReal]
  | d :: ds, [], y :: ys => by
    simp only [CertCore.addAbsList, List.map_cons, evalPenReal, evalPenReal_nil,
      evalPenReal_addAbsList ds [] ys]
    ring
  | d :: ds, p :: ps, [] => by simp [evalPenReal]
  | d :: ds, p :: ps, y :: ys => by
    simp only [CertCore.addAbsList, strictInt_eq, List.map_cons, evalPenReal,
      evalPenReal_addAbsList ds ps ys]
    push_cast; ring

private theorem sumAbs_nonneg : ∀ off : List Int, 0 ≤ (CertCore.sumAbs off : ℝ)
  | [] => by simp [CertCore.sumAbs]
  | d :: ds => by
    simp only [CertCore.sumAbs, strictInt_eq, Int.cast_add, cast_absInt]
    exact add_nonneg (abs_nonneg _) (sumAbs_nonneg ds)

private theorem sumAbs_binom_nonneg (x : ℝ) :
    ∀ (off : List Int) (xs : List ℝ),
      0 ≤ (CertCore.sumAbs off : ℝ) * x ^ 2 +
            2 * x * evalRowReal xs off +
            evalPenReal xs (off.map CertCore.absInt)
  | [], xs => by simp [CertCore.sumAbs]
  | d :: ds, [] => by
    simp only [evalRowReal, evalPenReal, mul_zero, add_zero]
    exact mul_nonneg (sumAbs_nonneg (d :: ds)) (sq_nonneg x)
  | d :: ds, y :: ys => by
    simp only [CertCore.sumAbs, strictInt_eq, List.map_cons, evalRowReal, evalPenReal,
      Int.cast_add, cast_absInt]
    have hih := sumAbs_binom_nonneg x ds ys
    have hterm : 0 ≤ |(d : ℝ)| * x ^ 2 + 2 * (d : ℝ) * x * y + |(d : ℝ)| * y ^ 2 := by
      by_cases hd : 0 ≤ (d : ℝ)
      · rw [abs_of_nonneg hd]
        have : (d : ℝ) * x ^ 2 + 2 * (d : ℝ) * x * y + (d : ℝ) * y ^ 2 =
            (d : ℝ) * (x + y) ^ 2 := by ring
        rw [this]
        exact mul_nonneg hd (sq_nonneg _)
      · have hd' : (d : ℝ) < 0 := lt_of_not_ge hd
        rw [abs_of_neg hd']
        have : -(d : ℝ) * x ^ 2 + 2 * (d : ℝ) * x * y + -(d : ℝ) * y ^ 2 =
            (-(d : ℝ)) * (x - y) ^ 2 := by ring
        rw [this]
        exact mul_nonneg (by linarith) (sq_nonneg _)
    linarith

private theorem checkSymDiagDomAux_le :
    ∀ (fuel : Nat) (pen : List Int) (M : List (List Int)) (v : List ℝ),
      CertCore.checkSymDiagDomAux fuel pen M = true →
      evalPenReal v pen ≤ evalQuadReal v v M
  | 0, _, _, _, h => by simp [CertCore.checkSymDiagDomAux] at h
  | _ + 1, [], [], v, _ => by simp
  | _ + 1, _ :: _, [], _, h => by simp [CertCore.checkSymDiagDomAux] at h
  | _ + 1, _, [] :: _, _, h => by cases ‹List Int› <;> simp [CertCore.checkSymDiagDomAux] at h
  | fuel + 1, pen, (d0 :: off) :: rest, v, h => by
    cases v with
    | nil => simp [evalPenReal, evalQuadReal]
    | cons x xs =>
      let p0 : Int := match pen with | [] => 0 | p :: _ => p
      let ps : List Int := match pen with | [] => [] | _ :: ps => ps
      have hstep :
          (match CertCore.splitFirstCol rest with
           | none => false
           | some (col, sub) =>
             CertCore.eqListInt col off && CertCore.nonnegInt (d0 - (p0 + CertCore.sumAbs off)) &&
               CertCore.checkSymDiagDomAux fuel (CertCore.addAbsList off ps) sub) = true := by
        cases pen <;> exact h
      cases hsp : CertCore.splitFirstCol rest with
      | none => rw [hsp] at hstep; simp at hstep
      | some p =>
        rcases p with ⟨col, sub⟩
        rw [hsp] at hstep
        simp only [Bool.and_eq_true, eqListInt_iff, nonnegInt_iff] at hstep
        rcases hstep with ⟨⟨hcol_eq, hdom_sub⟩, hrec⟩
        subst col
        have hdom : p0 + CertCore.sumAbs off ≤ d0 := by omega
        have hpen_eq : evalPenReal (x :: xs) pen = (p0 : ℝ) * x ^ 2 + evalPenReal xs ps := by
          cases pen <;> simp [evalPenReal, p0, ps]
        have hdomR : ((p0 : ℝ) + (CertCore.sumAbs off : ℝ)) * x ^ 2 ≤ (d0 : ℝ) * x ^ 2 := by
          have : (p0 : ℝ) + (CertCore.sumAbs off : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hdom
          exact mul_le_mul_of_nonneg_right this (sq_nonneg x)
        have hih := checkSymDiagDomAux_le fuel (CertCore.addAbsList off ps) sub xs hrec
        rw [evalPenReal_addAbsList] at hih
        have hsplit := splitFirstCol_sound x xs rest off sub xs hsp
        have hbinom := sumAbs_binom_nonneg x off xs
        simp only [evalQuadReal, evalRowReal]
        rw [hsplit, hpen_eq]
        linarith

private theorem checkBlockPSD_nonneg {K2 : Int} {Q Rrows : List (List Int)}
    (hcert : CertCore.checkBlockPSD K2 Q Rrows = true) (v : List ℝ) :
    0 ≤ evalQuadReal v v Q := by
  simp only [CertCore.checkBlockPSD, CertCore.checkSymDiagDom, Bool.and_eq_true,
    nonnegInt_iff] at hcert
  rcases hcert with ⟨hK2_sub, hsym⟩
  have hK2 : (0 : Int) < K2 := by omega
  have hK2_pos : (0 : ℝ) < (K2 : ℝ) := by exact_mod_cast hK2
  have hdelta_nn : 0 ≤ evalQuadReal v v (CertCore.computeDelta K2 Q Rrows) := by
    have h := checkSymDiagDomAux_le _ [] (CertCore.computeDelta K2 Q Rrows) v hsym
    simpa using h
  have hsq_nn : 0 ≤ sumSqRows v Rrows := sumSqRows_nonneg v Rrows
  have hident := evalQuadReal_computeDelta K2 Q v Rrows
  have hprod_nn : 0 ≤ (K2 : ℝ) * evalQuadReal v v Q := by linarith
  exact nonneg_of_mul_nonneg_right hprod_nn hK2_pos

/-! ## Canonical Sorted Circle-Quotient `Poly` Evaluator Bridge Modulo `1 - X_p^2 - Y_p^2 = 0` -/

private def evalX (X : Nat → ℝ) : List Nat → ℝ
  | [] => 1
  | p :: ps => X p * evalX X ps

private def evalY (Y : Nat → ℝ) : List Nat → ℝ
  | [] => 1
  | p :: ps => Y p * evalY Y ps

private def evalMonom (X Y : Nat → ℝ) (m : CertCore.Monom) : ℝ :=
  evalX X m.1 * evalY Y m.2

private def evalPoly (X Y : Nat → ℝ) : CertCore.Poly → ℝ
  | [] => 0
  | (m, c) :: rest => (c : ℝ) * evalMonom X Y m + evalPoly X Y rest

private theorem evalPoly_appendPoly (X Y : Nat → ℝ) :
    ∀ (ps qs : CertCore.Poly),
      evalPoly X Y (CertCore.appendPoly ps qs) = evalPoly X Y ps + evalPoly X Y qs
  | [], qs => by simp [CertCore.appendPoly, evalPoly]
  | (m, c) :: ps, qs => by
    simp only [CertCore.appendPoly, evalPoly, evalPoly_appendPoly X Y ps qs]
    ring

private theorem cmpListNat_eq :
    ∀ (as bs : List Nat), CertCore.cmpListNat as bs = .eq → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [CertCore.cmpListNat] at h
  | _ :: _, [], h => by simp [CertCore.cmpListNat] at h
  | a :: as, b :: bs, h => by
    simp only [CertCore.cmpListNat] at h
    cases hlt : Nat.blt a b
    · rw [hlt] at h
      cases hbeq : Nat.beq a b
      · rw [hbeq] at h; simp at h
      · rw [hbeq] at h
        simp only [↓reduceIte] at h
        have hab : a = b := Nat.eq_of_beq_eq_true hbeq
        rw [hab, cmpListNat_eq as bs h]
    · rw [hlt] at h; simp at h

private theorem cmpMonom_eq {m1 m2 : CertCore.Monom}
    (h : CertCore.cmpMonom m1 m2 = .eq) : m1 = m2 := by
  rcases m1 with ⟨xs1, ys1⟩
  rcases m2 with ⟨xs2, ys2⟩
  simp only [CertCore.cmpMonom] at h
  cases hys : CertCore.cmpListNat ys1 ys2
  · rw [hys] at h; simp at h
  · rw [hys] at h
    rw [cmpListNat_eq xs1 xs2 h, cmpListNat_eq ys1 ys2 hys]
  · rw [hys] at h; simp at h

private theorem evalPoly_mergePolyAux (X Y : Nat → ℝ) :
    ∀ (fuel : Nat) (ps qs : CertCore.Poly),
      evalPoly X Y (CertCore.mergePolyAux fuel ps qs) = evalPoly X Y ps + evalPoly X Y qs
  | 0, ps, qs => evalPoly_appendPoly X Y ps qs
  | _ + 1, [], qs => by simp [CertCore.mergePolyAux, evalPoly]
  | _ + 1, (m, c) :: ps, [] => by simp [CertCore.mergePolyAux, evalPoly]
  | fuel + 1, (m1, c1) :: ps, (m2, c2) :: qs => by
    simp only [CertCore.mergePolyAux]
    cases hcmp : CertCore.cmpMonom m1 m2
    · simp only [evalPoly, evalPoly_mergePolyAux X Y fuel ps ((m2, c2) :: qs)]
      ring
    · have hm : m1 = m2 := cmpMonom_eq hcmp
      subst hm
      dsimp only
      cases hz : CertCore.isZeroInt (CertCore.strictInt (c1 + c2))
      · simp only [Bool.false_eq_true, ↓reduceIte, strictInt_eq, evalPoly,
          evalPoly_mergePolyAux X Y fuel ps qs, Int.cast_add]
        ring
      · have hs0 : CertCore.strictInt (c1 + c2) = 0 := (isZeroInt_iff _).mp hz
        rw [strictInt_eq] at hs0
        have hc_sum : (c1 : ℝ) + (c2 : ℝ) = 0 := by exact_mod_cast hs0
        simp only [↓reduceIte, evalPoly_mergePolyAux X Y fuel ps qs, evalPoly]
        linear_combination -evalMonom X Y m1 * hc_sum
    · simp only [evalPoly, evalPoly_mergePolyAux X Y fuel ((m1, c1) :: ps) qs]
      ring

private theorem evalPoly_mergePoly (X Y : Nat → ℝ) (ps qs : CertCore.Poly) :
    evalPoly X Y (CertCore.mergePoly ps qs) = evalPoly X Y ps + evalPoly X Y qs :=
  evalPoly_mergePolyAux X Y 16384 ps qs

private def sumPolyReal (X Y : Nat → ℝ) : List CertCore.Poly → ℝ
  | [] => 0
  | p :: ps => evalPoly X Y p + sumPolyReal X Y ps

private theorem evalPoly_sumPolyList (X Y : Nat → ℝ) :
    ∀ ps : List CertCore.Poly,
      evalPoly X Y (CertCore.sumPolyList ps) = sumPolyReal X Y ps
  | [] => rfl
  | p :: ps => by
    simp only [CertCore.sumPolyList, evalPoly_mergePoly, evalPoly_sumPolyList X Y ps, sumPolyReal]

private theorem sumPolyReal_mergePolyPairs (X Y : Nat → ℝ) :
    ∀ ps : List CertCore.Poly,
      sumPolyReal X Y (CertCore.mergePolyPairs ps) = sumPolyReal X Y ps
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest => by
    simp only [CertCore.mergePolyPairs, sumPolyReal, evalPoly_mergePoly,
      sumPolyReal_mergePolyPairs X Y rest]
    ring

private theorem evalPoly_sumPolyTree (X Y : Nat → ℝ) :
    ∀ (fuel : Nat) (ps : List CertCore.Poly),
      evalPoly X Y (CertCore.sumPolyTree fuel ps) = sumPolyReal X Y ps
  | 0, ps => evalPoly_sumPolyList X Y ps
  | _ + 1, [] => rfl
  | _ + 1, [p] => by simp [CertCore.sumPolyTree, sumPolyReal]
  | fuel + 1, p :: q :: rest => by
    simp only [CertCore.sumPolyTree, evalPoly_sumPolyTree X Y fuel,
      CertCore.mergePolyPairs, sumPolyReal, evalPoly_mergePoly,
      sumPolyReal_mergePolyPairs X Y rest]
    ring

private theorem evalX_insertX (X : Nat → ℝ) (p : Nat) :
    ∀ xs : List Nat, evalX X (CertCore.insertX p xs) = X p * evalX X xs
  | [] => rfl
  | q :: qs => by
    simp only [CertCore.insertX]
    cases Nat.blt p q
    · simp only [Bool.false_eq_true, ↓reduceIte, evalX, evalX_insertX X p qs]
      ring
    · simp only [↓reduceIte, evalX]

private theorem evalX_insertXs (X : Nat → ℝ) :
    ∀ (ps acc : List Nat), evalX X (CertCore.insertXs ps acc) = evalX X ps * evalX X acc
  | [], acc => by simp [CertCore.insertXs, evalX]
  | p :: ps, acc => by
    simp only [CertCore.insertXs, evalX_insertX, evalX_insertXs X ps acc, evalX]
    ring

private theorem toggleY_eval (Y : Nat → ℝ) (p : Nat) :
    ∀ ys : List Nat,
      if (CertCore.toggleY p ys).1 then
        evalY Y ys = Y p * evalY Y (CertCore.toggleY p ys).2
      else
        evalY Y (CertCore.toggleY p ys).2 = Y p * evalY Y ys
  | [] => by simp [CertCore.toggleY, evalY]
  | q :: qs => by
    simp only [CertCore.toggleY]
    cases hlt : Nat.blt p q
    · cases hbeq : Nat.beq p q
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ih := toggleY_eval Y p qs
        cases hr : (CertCore.toggleY p qs).1 <;> rw [hr] at ih
        · simp only [Bool.false_eq_true, ↓reduceIte, evalY] at ih ⊢
          rw [ih]; ring
        · simp only [↓reduceIte, evalY] at ih ⊢
          rw [ih]; ring
      · have hpq : p = q := Nat.eq_of_beq_eq_true hbeq
        subst hpq
        simp [evalY]
    · simp [evalY]

private theorem evalPoly_mulTermY {X Y : Nat → ℝ}
    (hcirc : ∀ p : Nat, X p ^ 2 + Y p ^ 2 = 1) (p : Nat) (m : CertCore.Monom) (c : Int) :
    evalPoly X Y (CertCore.mulTermY p m c) = (c : ℝ) * (Y p * evalMonom X Y m) := by
  rcases m with ⟨xs, ys⟩
  simp only [CertCore.mulTermY]
  have ht := toggleY_eval Y p ys
  cases hr : (CertCore.toggleY p ys).1 <;> rw [hr] at ht
  · simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
    simp only [evalPoly, evalMonom, ht]
    ring
  · simp only [↓reduceIte] at ht ⊢
    simp only [evalPoly_mergePolyAux, evalPoly, strictInt_eq, Int.cast_neg,
      evalMonom, evalX_insertX, ht]
    have hy2 : Y p ^ 2 = 1 - X p ^ 2 := by linarith [hcirc p]
    linear_combination -(c : ℝ) * evalX X xs * evalY Y (CertCore.toggleY p ys).2 * hy2

private theorem sumPolyReal_mulPolyYTerms {X Y : Nat → ℝ}
    (hcirc : ∀ p : Nat, X p ^ 2 + Y p ^ 2 = 1) (p : Nat) :
    ∀ poly : CertCore.Poly,
      sumPolyReal X Y (CertCore.mulPolyYTerms p poly) = Y p * evalPoly X Y poly
  | [] => by simp [CertCore.mulPolyYTerms, sumPolyReal, evalPoly]
  | (m, c) :: rest => by
    simp only [CertCore.mulPolyYTerms, sumPolyReal, evalPoly_mulTermY hcirc,
      sumPolyReal_mulPolyYTerms hcirc p rest, evalPoly]
    ring

private theorem evalPoly_mulPolyY {X Y : Nat → ℝ}
    (hcirc : ∀ p : Nat, X p ^ 2 + Y p ^ 2 = 1) (p : Nat) (poly : CertCore.Poly) :
    evalPoly X Y (CertCore.mulPolyY p poly) = Y p * evalPoly X Y poly := by
  rw [CertCore.mulPolyY, evalPoly_sumPolyTree, sumPolyReal_mulPolyYTerms hcirc]

private theorem evalPoly_applyYsPoly {X Y : Nat → ℝ}
    (hcirc : ∀ p : Nat, X p ^ 2 + Y p ^ 2 = 1) (acc : CertCore.Poly) :
    ∀ ys : List Nat,
      evalPoly X Y (CertCore.applyYsPoly ys acc) = evalY Y ys * evalPoly X Y acc
  | [] => by simp [CertCore.applyYsPoly, evalY]
  | p :: ps => by
    simp only [CertCore.applyYsPoly, evalPoly_mulPolyY hcirc,
      evalPoly_applyYsPoly hcirc acc ps, evalY]
    ring

private theorem sumPolyReal_applyXsTerms (X Y : Nat → ℝ) (xs : List Nat) :
    ∀ poly : CertCore.Poly,
      sumPolyReal X Y (CertCore.applyXsTerms xs poly) = evalX X xs * evalPoly X Y poly
  | [] => by simp [CertCore.applyXsTerms, sumPolyReal, evalPoly]
  | ((mxs, mys), c) :: rest => by
    simp only [CertCore.applyXsTerms, sumPolyReal, evalPoly, evalMonom,
      evalX_insertXs, sumPolyReal_applyXsTerms X Y xs rest]
    ring

private theorem evalPoly_applyXsPoly (X Y : Nat → ℝ) (xs : List Nat) (poly : CertCore.Poly) :
    evalPoly X Y (CertCore.applyXsPoly xs poly) = evalX X xs * evalPoly X Y poly := by
  cases xs with
  | nil => simp [CertCore.applyXsPoly, evalX]
  | cons p ps =>
    rw [CertCore.applyXsPoly, evalPoly_sumPolyTree, sumPolyReal_applyXsTerms]

private theorem evalPoly_normPoly {X Y : Nat → ℝ}
    (hcirc : ∀ p : Nat, X p ^ 2 + Y p ^ 2 = 1) :
    ∀ poly : CertCore.Poly, evalPoly X Y (CertCore.normPoly poly) = evalPoly X Y poly
  | [] => rfl
  | ((xs, ys), c) :: rest => by
    simp only [CertCore.normPoly]
    cases hz : CertCore.isZeroInt c
    · simp only [Bool.false_eq_true, ↓reduceIte, evalPoly_mergePoly,
        evalPoly_applyXsPoly, evalPoly_applyYsPoly hcirc,
        evalPoly_normPoly hcirc rest, evalPoly, evalMonom, evalX, evalY, strictInt_eq]
      ring
    · have hc0 : c = 0 := (isZeroInt_iff c).mp hz
      simp [hc0, evalPoly_normPoly hcirc rest, evalPoly]

private theorem evalPoly_scalePoly (X Y : Nat → ℝ) (s : Int) :
    ∀ poly : CertCore.Poly,
      evalPoly X Y (CertCore.scalePoly s poly) = (s : ℝ) * evalPoly X Y poly
  | [] => by simp [CertCore.scalePoly, evalPoly]
  | (m, c) :: rest => by
    simp only [CertCore.scalePoly]
    cases hz : CertCore.isZeroInt (CertCore.strictInt (s * c))
    · simp only [Bool.false_eq_true, ↓reduceIte, strictInt_eq, evalPoly,
        evalPoly_scalePoly X Y s rest, Int.cast_mul]
      ring
    · have hsc0 : CertCore.strictInt (s * c) = 0 := (isZeroInt_iff _).mp hz
      rw [strictInt_eq] at hsc0
      have hscR : (s : ℝ) * (c : ℝ) = 0 := by exact_mod_cast hsc0
      simp only [↓reduceIte, evalPoly_scalePoly X Y s rest, evalPoly]
      linear_combination -evalMonom X Y m * hscR

private theorem evalPoly_mulByMonom {X Y : Nat → ℝ}
    (hcirc : ∀ p : Nat, X p ^ 2 + Y p ^ 2 = 1)
    (xs ys : List Nat) (c : Int) (R : CertCore.Poly) :
    evalPoly X Y (CertCore.mulByMonom xs ys c R) =
      ((c : ℝ) * evalMonom X Y (xs, ys)) * evalPoly X Y R := by
  simp only [CertCore.mulByMonom]
  cases hz : CertCore.isZeroInt c
  · simp only [Bool.false_eq_true, ↓reduceIte, evalPoly_applyXsPoly,
      evalPoly_applyYsPoly hcirc, evalPoly_scalePoly, evalMonom]
    ring
  · have hc0 : c = 0 := (isZeroInt_iff c).mp hz
    simp [hc0, evalPoly]

private theorem evalPoly_mulByBasisPoly {X Y : Nat → ℝ}
    (hcirc : ∀ p : Nat, X p ^ 2 + Y p ^ 2 = 1) (R : CertCore.Poly) :
    ∀ bi : CertCore.Poly,
      evalPoly X Y (CertCore.mulByBasisPoly R bi) = evalPoly X Y bi * evalPoly X Y R
  | [] => by simp [CertCore.mulByBasisPoly, evalPoly]
  | [((xs, ys), c)] => by
    simp only [CertCore.mulByBasisPoly, evalPoly_mulByMonom hcirc, evalPoly]
    ring
  | ((xs, ys), c) :: t2 :: rest => by
    simp only [CertCore.mulByBasisPoly, evalPoly_mergePoly, evalPoly_mulByMonom hcirc,
      evalPoly_mulByBasisPoly hcirc R (t2 :: rest), evalPoly]
    ring

private theorem sumPolyReal_rowPolyTerms {X Y : Nat → ℝ}
    (hcirc : ∀ p : Nat, X p ^ 2 + Y p ^ 2 = 1) :
    ∀ (bjs : List CertCore.Poly) (qs : List Int),
      sumPolyReal X Y (CertCore.rowPolyTerms (bjs.map CertCore.normPoly) qs) =
        evalRowReal (bjs.map (evalPoly X Y)) qs
  | [], _ => by simp [CertCore.rowPolyTerms, sumPolyReal, evalRowReal]
  | _ :: _, [] => by simp [CertCore.rowPolyTerms, sumPolyReal]
  | bj :: bjs, qij :: qs => by
    simp only [List.map_cons, CertCore.rowPolyTerms]
    cases hz : CertCore.isZeroInt qij
    · simp only [Bool.false_eq_true, ↓reduceIte, sumPolyReal, evalPoly_scalePoly,
        evalPoly_normPoly hcirc bj, sumPolyReal_rowPolyTerms hcirc bjs qs, evalRowReal]
    · have hq0 : qij = 0 := (isZeroInt_iff qij).mp hz
      simp [hq0, sumPolyReal_rowPolyTerms hcirc bjs qs, evalRowReal]

private theorem sumPolyReal_quadSliceRowTerms {X Y : Nat → ℝ}
    (hcirc : ∀ p : Nat, X p ^ 2 + Y p ^ 2 = 1) (allBs : List CertCore.Poly) :
    ∀ (bis : List CertCore.Poly) (qrows : List (List Int)),
      sumPolyReal X Y (CertCore.quadSliceRowTerms (allBs.map CertCore.normPoly) bis qrows) =
        evalQuadReal (allBs.map (evalPoly X Y)) (bis.map (evalPoly X Y)) qrows
  | [], _ => by simp [CertCore.quadSliceRowTerms, sumPolyReal, evalQuadReal]
  | _ :: _, [] => by simp [CertCore.quadSliceRowTerms, sumPolyReal]
  | bi :: bis, qrow :: qrows => by
    simp only [CertCore.quadSliceRowTerms, sumPolyReal, evalPoly_mulByBasisPoly hcirc,
      evalPoly_sumPolyTree, sumPolyReal_rowPolyTerms hcirc allBs qrow,
      sumPolyReal_quadSliceRowTerms hcirc allBs bis qrows, List.map_cons, evalQuadReal]

private theorem evalPoly_expandQuadSlice {X Y : Nat → ℝ}
    (hcirc : ∀ p : Nat, X p ^ 2 + Y p ^ 2 = 1)
    (allBs bis : List CertCore.Poly) (qrows : List (List Int)) :
    evalPoly X Y (CertCore.expandQuadSlice allBs bis qrows) =
      evalQuadReal (allBs.map (evalPoly X Y)) (bis.map (evalPoly X Y)) qrows := by
  rw [CertCore.expandQuadSlice, evalPoly_sumPolyTree, sumPolyReal_quadSliceRowTerms hcirc]

private theorem splitAtList_map_fst {α β : Type} (f : α → β) :
    ∀ (n : Nat) (xs : List α),
      (CertCore.splitAtList n (xs.map f)).1 = ((CertCore.splitAtList n xs).1).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => by
    simp only [List.map_cons, CertCore.splitAtList, splitAtList_map_fst f n xs]

private theorem splitAtList_map_snd {α β : Type} (f : α → β) :
    ∀ (n : Nat) (xs : List α),
      (CertCore.splitAtList n (xs.map f)).2 = ((CertCore.splitAtList n xs).2).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => by
    simp only [List.map_cons, CertCore.splitAtList, splitAtList_map_snd f n xs]

private theorem evalQuadReal_splitAt (vFull : List ℝ) :
    ∀ (n : Nat) (u : List ℝ) (Q : List (List Int)),
      evalQuadReal vFull u Q =
        evalQuadReal vFull (CertCore.splitAtList n u).1 (CertCore.splitAtList n Q).1 +
          evalQuadReal vFull (CertCore.splitAtList n u).2 (CertCore.splitAtList n Q).2
  | 0, _, _ => by simp [CertCore.splitAtList]
  | _ + 1, [], Q => by cases Q <;> simp [CertCore.splitAtList, evalQuadReal]
  | _ + 1, _ :: _, [] => by simp [CertCore.splitAtList]
  | n + 1, x :: xs, row :: rows => by
    simp only [CertCore.splitAtList, evalQuadReal, evalQuadReal_splitAt vFull n xs rows]
    ring

private theorem evalPoly_quadSlicesAux {X Y : Nat → ℝ}
    (hcirc : ∀ p : Nat, X p ^ 2 + Y p ^ 2 = 1)
    (allBs : List CertCore.Poly) (sz : Nat) :
    ∀ (s : Nat) (bis : List CertCore.Poly) (qrows : List (List Int)),
      evalPoly X Y (CertCore.sumPolyList (CertCore.quadSlicesAux allBs sz s bis qrows)) =
        evalQuadReal (allBs.map (evalPoly X Y)) (bis.map (evalPoly X Y)) qrows
  | 0, bis, qrows => by
    simp [CertCore.quadSlicesAux, CertCore.sumPolyList, evalPoly_mergePoly, evalPoly,
      evalPoly_expandQuadSlice hcirc]
  | s + 1, bis, qrows => by
    simp only [CertCore.quadSlicesAux, CertCore.sumPolyList, evalPoly_mergePoly,
      evalPoly_expandQuadSlice hcirc, evalPoly_quadSlicesAux hcirc allBs sz s]
    rw [← splitAtList_map_fst, ← splitAtList_map_snd, ← evalQuadReal_splitAt]

private theorem evalPoly_expandQuadPoly {X Y : Nat → ℝ}
    (hcirc : ∀ p : Nat, X p ^ 2 + Y p ^ 2 = 1)
    (bs : List CertCore.Poly) (Q : List (List Int)) :
    evalPoly X Y (CertCore.expandQuadPoly bs Q) =
      evalQuadReal (bs.map (evalPoly X Y)) (bs.map (evalPoly X Y)) Q :=
  evalPoly_quadSlicesAux hcirc bs 8 9 bs Q

/-! ## Theorem 5: Certified Planar SOS Upper Bound & Six-Setting Lower Bound on `K_G(3 ↦ 2)` -/

/-- Exact rational stereographic vectors `uWit` lie on the unit Bloch sphere `S^2`. -/
theorem uWit_unitVec3 (i : Fin 6) : unitVec3 (uWit i) := by
  fin_cases i <;> simp [unitVec3, Fin.sum_univ_three, uWit] <;> norm_num

/-- Exact rational spatial Bell value of `icosahedral52Mat = 5 S + 2 I_6` at `(uWit, uWit)`. -/
theorem theorem5_uWit_quantum3_exact :
    quantum3BellVal icosahedral52Mat uWit uWit =
      (113047216673478716847534 / 1429492989054183294457 : ℝ) := by
  simp only [quantum3BellVal, dot3, icosahedral52Mat, seidelS, uWit,
    Fin.sum_univ_six, Fin.sum_univ_three,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
  norm_num

/-- Theorem 5 (Certified Rational Planar SOS Upper Bound):
every planar configuration `a, b : Fin 6 → Fin 2 → ℝ` on `S¹` satisfies
`quantum2BellVal icosahedral52Mat a b ≤ 226029 / 3125` (`= 72.32928`). -/
theorem theorem5_icosahedral52_planar_bound
    (a b : Fin 6 → Fin 2 → ℝ) (ha : ∀ i, unitVec2 (a i)) (hb : ∀ j, unitVec2 (b j)) :
    quantum2BellVal icosahedral52Mat a b ≤ (226029 / 3125 : ℝ) := by
  let a' : Fin 6 → Fin 2 → ℝ := fun i => rotBy (a 0) (a i)
  let b' : Fin 6 → Fin 2 → ℝ := fun j => rotBy (a 0) (b j)
  have ha0 : a' 0 = ![1, 0] := rotBy_self (a 0) (ha 0)
  have ha'_unit : ∀ i, unitVec2 (a' i) := fun i => rotBy_unitVec2 (a 0) (a i) (ha 0) (ha i)
  have hb'_unit : ∀ j, unitVec2 (b' j) := fun j => rotBy_unitVec2 (a 0) (b j) (ha 0) (hb j)
  have hgauge : quantum2BellVal icosahedral52Mat a b = quantum2BellVal icosahedral52Mat a' b' := by
    simp only [quantum2BellVal]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [rotBy_dot2 (a 0) (a i) (b j) (ha 0)]
  rw [hgauge]
  let X : Nat → ℝ := fun p =>
    match p with
    | 0 => a' 1 0 | 1 => a' 2 0 | 2 => a' 3 0 | 3 => a' 4 0 | 4 => a' 5 0
    | 5 => b' 0 0 | 6 => b' 1 0 | 7 => b' 2 0 | 8 => b' 3 0 | 9 => b' 4 0 | 10 => b' 5 0
    | _ => 1
  let Y : Nat → ℝ := fun p =>
    match p with
    | 0 => a' 1 1 | 1 => a' 2 1 | 2 => a' 3 1 | 3 => a' 4 1 | 4 => a' 5 1
    | 5 => b' 0 1 | 6 => b' 1 1 | 7 => b' 2 1 | 8 => b' 3 1 | 9 => b' 4 1 | 10 => b' 5 1
    | _ => 0
  have hcirc : ∀ p : Nat, X p ^ 2 + Y p ^ 2 = 1 := by
    intro p
    match p with
    | 0 => simpa [X, Y, unitVec2, Fin.sum_univ_two] using ha'_unit 1
    | 1 => simpa [X, Y, unitVec2, Fin.sum_univ_two] using ha'_unit 2
    | 2 => simpa [X, Y, unitVec2, Fin.sum_univ_two] using ha'_unit 3
    | 3 => simpa [X, Y, unitVec2, Fin.sum_univ_two] using ha'_unit 4
    | 4 => simpa [X, Y, unitVec2, Fin.sum_univ_two] using ha'_unit 5
    | 5 => simpa [X, Y, unitVec2, Fin.sum_univ_two] using hb'_unit 0
    | 6 => simpa [X, Y, unitVec2, Fin.sum_univ_two] using hb'_unit 1
    | 7 => simpa [X, Y, unitVec2, Fin.sum_univ_two] using hb'_unit 2
    | 8 => simpa [X, Y, unitVec2, Fin.sum_univ_two] using hb'_unit 3
    | 9 => simpa [X, Y, unitVec2, Fin.sum_univ_two] using hb'_unit 4
    | 10 => simpa [X, Y, unitVec2, Fin.sum_univ_two] using hb'_unit 5
    | _ + 11 => norm_num [X, Y]
  have hEP_nn : 0 ≤ evalPoly X Y CertCore.valEP := by
    rw [← CertCore.polyEP_eq, evalPoly_expandQuadPoly hcirc]
    exact checkBlockPSD_nonneg CertCore.psd_EP _
  have hEM_nn : 0 ≤ evalPoly X Y CertCore.valEM := by
    rw [← CertCore.polyEM_eq, evalPoly_expandQuadPoly hcirc]
    exact checkBlockPSD_nonneg CertCore.psd_EM _
  have hOP_nn : 0 ≤ evalPoly X Y CertCore.valOP := by
    rw [← CertCore.polyOP_eq, evalPoly_expandQuadPoly hcirc]
    exact checkBlockPSD_nonneg CertCore.psd_OP _
  have hOM_nn : 0 ≤ evalPoly X Y CertCore.valOM := by
    rw [← CertCore.polyOM_eq, evalPoly_expandQuadPoly hcirc]
    exact checkBlockPSD_nonneg CertCore.psd_OM _
  have hid0 :
      evalPoly X Y
        (CertCore.sumPolyList
          [CertCore.valEP, CertCore.valEM, CertCore.valOP, CertCore.valOM,
           CertCore.normPoly CertCore.negTargetPoly]) = 0 := by
    rw [CertCore.sos_poly_identity]
    rfl
  simp only [CertCore.sumPolyList, evalPoly_mergePoly, evalPoly,
    evalPoly_normPoly hcirc] at hid0
  have hneg_eval :
      evalPoly X Y CertCore.negTargetPoly =
        -(40000000 : ℝ) * ((226029 / 3125 : ℝ) - quantum2BellVal icosahedral52Mat a' b') := by
    have ha0_0 : a' 0 0 = 1 := by rw [ha0]; simp
    have ha0_1 : a' 0 1 = 0 := by rw [ha0]; simp
    simp only [CertCore.negTargetPoly, evalPoly, evalMonom, evalX, evalY,
      quantum2BellVal, dot2, icosahedral52Mat, seidelS,
      Fin.sum_univ_six, Fin.sum_univ_two, ha0_0, ha0_1, X, Y,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
    norm_num
    ring
  rw [hneg_eval] at hid0
  linarith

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
  refine ⟨theorem5_icosahedral52_planar_bound, uWit_unitVec3, ?_, ?_, ?_⟩
  · rw [theorem5_uWit_quantum3_exact]
    norm_num
  · have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have hpi_pos : (0 : ℝ) < Real.pi := by linarith
    have hpi2 : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    have hden_pos : (0 : ℝ) < 3 * Real.pi ^ 2 := by positivity
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  · have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs3_hi : Real.sqrt 3 < 17321 / 10000 := by nlinarith
    have hs5_hi : Real.sqrt 5 < 22361 / 10000 := by nlinarith
    have hs5_gt1 : 1 < Real.sqrt 5 := by nlinarith
    nlinarith

/-! ## Theorem 6: Strict Submultiplicativity Gap `K_G(2) * K_G^{(6,6)}(3 ↦ 2) > 1.54624 > 1.4546` -/

/-- Exact CHSH classical bound `2` and planar `S¹` attainment `2 √2` (ratio `√2`). -/
theorem theorem6_chsh_planar_ratio_sqrt2 :
    HasClassicalBound chshMat 2 ∧
    ∃ (a b : Fin 2 → Fin 2 → ℝ),
      (∀ i, unitVec2 (a i)) ∧
      (∀ j, unitVec2 (b j)) ∧
      quantum2BellVal chshMat a b = 2 * Real.sqrt 2 := by
  constructor
  · intro a b
    simp only [classicalBellVal, chshMat, Fin.sum_univ_two, signVal,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
    cases a 0 <;> cases a 1 <;> cases b 0 <;> cases b 1 <;> norm_num
  · let s : ℝ := (Real.sqrt 2)⁻¹
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs_sq : s ^ 2 = 1 / 2 := by
      dsimp [s]
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    refine ⟨![ ![1, 0], ![0, 1] ], ![ ![s, s], ![s, -s] ], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [unitVec2, Fin.sum_univ_two]
    · intro j
      fin_cases j <;> simp [unitVec2, Fin.sum_univ_two] <;> linarith
    · simp only [quantum2BellVal, dot2, chshMat, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
      dsimp [s]
      field_simp [hs2_pos.ne']
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring

/-- Certified CHSH-times-witness product inequality:
multiplying the CHSH planar-to-classical factor `√2` by the certified six-setting
spatial-to-planar witness ratio `Q_{3,ℚ} / B_{2,ℚ}` gives
`√2 * (Q_{3,ℚ} / B_{2,ℚ}) > 154624 / 100000 > 15163 / 10000 > 14546 / 10000`. -/
theorem theorem6_chsh_times_witness_product :
    (154624 / 100000 : ℝ) <
      Real.sqrt 2 * (quantum3BellVal icosahedral52Mat uWit uWit / (226029 / 3125 : ℝ)) ∧
    (15163 / 10000 : ℝ) < (154624 / 100000 : ℝ) ∧
    (14546 / 10000 : ℝ) < (15163 / 10000 : ℝ) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have hrat : (109336 / 100000 : ℝ) <
      quantum3BellVal icosahedral52Mat uWit uWit / (226029 / 3125 : ℝ) :=
    theorem5_icosahedral52_witness_ratio_exceeds_32_div_3pi_sq.2.2.1
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod_lt :
      Real.sqrt 2 * (109336 / 100000 : ℝ) <
        Real.sqrt 2 * (quantum3BellVal icosahedral52Mat uWit uWit / (226029 / 3125 : ℝ)) :=
    mul_lt_mul_of_pos_left hrat hs2_pos
  have hsq : (154624 / 100000 : ℝ) ^ 2 < (Real.sqrt 2 * (109336 / 100000 : ℝ)) ^ 2 := by
    calc (154624 / 100000 : ℝ) ^ 2 < 2 * (109336 / 100000 : ℝ) ^ 2 := by norm_num
      _ = (Real.sqrt 2 * (109336 / 100000 : ℝ)) ^ 2 := by rw [mul_pow, hs2_sq]
  have hnn : 0 ≤ Real.sqrt 2 * (109336 / 100000 : ℝ) := by positivity
  have hbase : (154624 / 100000 : ℝ) < Real.sqrt 2 * (109336 / 100000 : ℝ) := by
    nlinarith [hsq, hnn]
  linarith

/-! ## Theorem 7: Unsharp Lüders Measurement Sharpness & Three-Tier Witness Hierarchy -/

/-- Theorem 7 (Unsharp Three-Tier Correlation Witness Hierarchy on `icosahedral52Mat`):
for physical visibility `V ∈ [0, 1]`, measurement sharpnesses `ηA, ηB ∈ [0, 1]`, and Bloch unit
vectors `u, v : Fin 6 → Fin 3 → ℝ`:
1. `unsharpWernerBellCorr icosahedral52Mat V ηA ηB u v ≤ 30 * √5 + 12`,
2. whenever `AreCoplanarInR3 u (fun j k => -(v j k))` or all Pauli entries of `u, v` are real,
   `unsharpWernerBellCorr icosahedral52Mat V ηA ηB u v ≤ 226029 / 3125`,
3. any observed value `W = unsharpWernerBellCorr icosahedral52Mat V ηA ηB u v > 226029 / 3125`
   certifies `(226029 / 3125) / (30 * √5 + 12) < V * ηA * ηB`, rules out `AreCoplanarInR3 u (-v)`,
   and rules out real-Pauli measurements, and
4. at `V = ηA = ηB = 1`, `(uWit, -uWit)` achieves `113047216673478716847534 / 1429492989054183294457 > 226029 / 3125 > 62`. -/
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
  intro vNeg W
  have hvNeg_unit : ∀ j, unitVec3 (vNeg j) := by
    intro j
    have hj := hv j
    simpa [unitVec3, vNeg, neg_sq] using hj
  have hprod_nn : 0 ≤ V * ηA * ηB := mul_nonneg (mul_nonneg hV0 hA0) hB0
  have hprod_le1 : V * ηA * ηB ≤ 1 := by
    have hVA : V * ηA ≤ 1 := by nlinarith
    nlinarith
  have hW_eq : W = (V * ηA * ηB) * quantum3BellVal icosahedral52Mat u vNeg :=
    unsharpWernerBellCorr_eq_quantum3 icosahedral52Mat V ηA ηB u v
  have hscale52 :
      quantum3BellVal icosahedral52Mat u vNeg =
        5 * quantum3BellVal (icosahedralBellMat (2 / 5 : ℝ)) u vNeg := by
    simp only [quantum3BellVal, icosahedral52Mat, icosahedralBellMat, Finset.mul_sum,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hq3_ceil : quantum3BellVal icosahedral52Mat u vNeg ≤ 30 * Real.sqrt 5 + 12 := by
    have hb := theorem2_spatial_tsirelson_bound (2 / 5 : ℝ) (by norm_num) u vNeg hu hvNeg_unit
    rw [hscale52]
    linarith
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hceil_pos : 0 < 30 * Real.sqrt 5 + 12 := by linarith
  have hW_ceil : W ≤ 30 * Real.sqrt 5 + 12 := by
    rw [hW_eq]
    by_cases hq_nn : 0 ≤ quantum3BellVal icosahedral52Mat u vNeg
    · calc (V * ηA * ηB) * quantum3BellVal icosahedral52Mat u vNeg
          ≤ 1 * (30 * Real.sqrt 5 + 12) := mul_le_mul hprod_le1 hq3_ceil hq_nn zero_le_one
        _ = 30 * Real.sqrt 5 + 12 := one_mul _
    · have : (V * ηA * ηB) * quantum3BellVal icosahedral52Mat u vNeg ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hprod_nn (le_of_not_ge hq_nn)
      linarith
  have hW_cop : AreCoplanarInR3 u vNeg → W ≤ (226029 / 3125 : ℝ) := by
    intro hcop
    have hq_le := coplanar_quantum3_le_planarBound icosahedral52Mat (226029 / 3125 : ℝ)
      theorem5_icosahedral52_planar_bound u vNeg hu hvNeg_unit hcop
    rw [hW_eq]
    by_cases hq_nn : 0 ≤ quantum3BellVal icosahedral52Mat u vNeg
    · calc (V * ηA * ηB) * quantum3BellVal icosahedral52Mat u vNeg
          ≤ 1 * (226029 / 3125 : ℝ) := mul_le_mul hprod_le1 hq_le hq_nn zero_le_one
        _ = (226029 / 3125 : ℝ) := one_mul _
    · have : (V * ηA * ηB) * quantum3BellVal icosahedral52Mat u vNeg ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hprod_nn (le_of_not_ge hq_nn)
      linarith
  have hW_real :
      ((∀ i k l, (pauliObs (u i) k l).im = 0) ∧
       (∀ j k l, (pauliObs (v j) k l).im = 0)) → W ≤ (226029 / 3125 : ℝ) := by
    rintro ⟨hur, hvr⟩
    exact hW_cop (real_pauli_areCoplanar u v hur hvr)
  refine ⟨hW_ceil, hW_cop, hW_real, ?_, ?_⟩
  · intro hW_gt
    refine ⟨?_, ?_, ?_⟩
    · rw [div_lt_iff₀ hceil_pos]
      have hq_pos : 0 < quantum3BellVal icosahedral52Mat u vNeg := by
        by_contra hle
        have hle' : quantum3BellVal icosahedral52Mat u vNeg ≤ 0 := le_of_not_gt hle
        have : W ≤ 0 := by rw [hW_eq]; exact mul_nonpos_of_nonneg_of_nonpos hprod_nn hle'
        linarith
      have hprod_pos : 0 < V * ηA * ηB := by
        by_contra hle
        have hle' : V * ηA * ηB ≤ 0 := le_of_not_gt hle
        have hzero : V * ηA * ηB = 0 := le_antisymm hle' hprod_nn
        rw [hW_eq, hzero, zero_mul] at hW_gt
        norm_num at hW_gt
      have hle_mul :
          (V * ηA * ηB) * quantum3BellVal icosahedral52Mat u vNeg ≤
            (V * ηA * ηB) * (30 * Real.sqrt 5 + 12) :=
        mul_le_mul_of_nonneg_left hq3_ceil hprod_nn
      linarith
    · intro hcop
      linarith [hW_cop hcop]
    · intro hreal
      linarith [hW_real hreal]
  · rw [unsharpWernerBellCorr_eq_quantum3]
    have hneg_neg : (fun j k => - -(uWit j k)) = uWit := by ext j k; ring
    rw [hneg_neg, theorem5_uWit_quantum3_exact]
    norm_num

end IcosahedralGrothendieck
