/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-!
# Zero-Mathlib Pure-Kernel Certificate Core for the Rational Planar SOS Bound

Pure Lean 4 (`Init`-only, zero Mathlib, zero `native_decide`, zero `mutual`, zero `Acc.rec`)
evaluators and structural checkers for:
1. Symmetric integer quadratic forms `Q = (Rᵀ R + Δ) / K^2` certified positive semidefinite via
   row-by-row outer-product subtraction (`computeDelta`) and sequential upper-triangular
   Gershgorin diagonal dominance (`checkSymDiagDom`).
2. Canonical sorted sparse polynomials `Poly = List (Monom × Int)` over `(X_0..X_{10}, Y_0..Y_{10})`
   modulo the circle ideal `⟨Y_p^2 - (1 - X_p^2)⟩`, with 8-row slice checkpointing (`quadSlice`,
   `quadTailSlice`, `quadSlicesAux`) so every kernel reduction step runs in `< 1s` and `< 1 GB` RSS.
-/

@[expose] public section

namespace IcosahedralGrothendieck.CertCore

/-- Constructor-direct integer zero test. -/
def isZeroInt : Int → Bool
  | .ofNat 0 => true
  | _ => false

/-- Eagerly force an `Int` to `.ofNat k` / `.negSucc n` WHNF. -/
def strictInt : Int → Int
  | .ofNat k => .ofNat k
  | .negSucc n => .negSucc n

/-- Constructor-direct integer absolute value `|x|`. -/
def absInt : Int → Int
  | .ofNat n => .ofNat n
  | .negSucc n => .ofNat (n + 1)

/-- Constructor-direct nonnegativity check `0 ≤ x` on `Int`. -/
def nonnegInt : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

/-- Constructor-direct equality test on `Int`. -/
def eqInt : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

/-- Structural equality test on `List Int`. -/
def eqListInt : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqInt x y && eqListInt xs ys
  | _, _ => false

/-- Reduced circle-quotient monomial `(xs, ys)` (`xs` sorted `X`-indices, `ys` strictly sorted `Y`-indices). -/
abbrev Monom := List Nat × List Nat

/-- Sparse integer polynomial over `Monom`. -/
abbrev Poly := List (Monom × Int)

/-! ## Canonical Sorted Circle-Quotient Sparse Polynomials (`Poly`) -/

/-- Monomorphic list concatenation on `Poly` (avoiding polymorphic `HAppend` elaboration). -/
def appendPoly : Poly → Poly → Poly
  | [], qs => qs
  | p :: ps, qs => p :: appendPoly ps qs

/-- Lexicographic comparison on `List Nat`. -/
def cmpListNat : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if Nat.blt a b then .lt
    else if Nat.beq a b then cmpListNat as bs
    else .gt

/-- Lexicographic comparison on `Monom = (xs, ys)` (`ys` first, then `xs`). -/
def cmpMonom (m1 m2 : Monom) : Ordering :=
  match cmpListNat m1.2 m2.2 with
  | .lt => .lt
  | .gt => .gt
  | .eq => cmpListNat m1.1 m2.1

/-- Structural `Nat.rec` merge of two sorted `Poly` lists, cancelling zero sums and falling back to
`appendPoly` if `fuel` reaches `0` so evaluation soundness holds unconditionally for all `fuel`. -/
def mergePolyAux : Nat → Poly → Poly → Poly
  | 0, ps, qs => appendPoly ps qs
  | _ + 1, [], qs => qs
  | _ + 1, ps, [] => ps
  | fuel + 1, (m1, c1) :: ps, (m2, c2) :: qs =>
    match cmpMonom m1 m2 with
    | .lt => (m1, c1) :: mergePolyAux fuel ps ((m2, c2) :: qs)
    | .gt => (m2, c2) :: mergePolyAux fuel ((m1, c1) :: ps) qs
    | .eq =>
      let s := strictInt (c1 + c2)
      if isZeroInt s then mergePolyAux fuel ps qs
      else (m1, s) :: mergePolyAux fuel ps qs

/-- Merge two sorted `Poly` lists (`fuel = 16384 > 2 * 5985`). -/
def mergePoly (ps qs : Poly) : Poly :=
  mergePolyAux 16384 ps qs

/-- Sequential sum of a list of `Poly`s. -/
def sumPolyList : List Poly → Poly
  | [] => []
  | p :: ps => mergePoly p (sumPolyList ps)

/-- Pairwise merge step for balanced binary tree summation. -/
def mergePolyPairs : List Poly → List Poly
  | [] => []
  | [p] => [p]
  | p :: q :: rest => mergePoly p q :: mergePolyPairs rest

/-- Balanced binary tree summation of `List Poly` (`Nat.rec` on `fuel`). -/
def sumPolyTree : Nat → List Poly → Poly
  | 0, ps => sumPolyList ps
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | fuel + 1, ps => sumPolyTree fuel (mergePolyPairs ps)

/-- Insert variable index `p` into sorted `xs : List Nat`. -/
def insertX (p : Nat) : List Nat → List Nat
  | [] => [p]
  | q :: qs => if Nat.blt p q then p :: q :: qs else q :: insertX p qs

/-- Insert all `X`-variable indices from `ps` into sorted `acc`. -/
def insertXs : List Nat → List Nat → List Nat
  | [], acc => acc
  | p :: ps, acc => insertX p (insertXs ps acc)

/-- Toggle `Y_p` in strictly sorted `ys`: returns `(true, ys \ {p})` if `p ∈ ys`,
or `(false, ys ∪ {p})` if `p ∉ ys`. -/
def toggleY (p : Nat) : List Nat → Bool × List Nat
  | [] => (false, [p])
  | q :: qs =>
    if Nat.blt p q then (false, p :: q :: qs)
    else if Nat.beq p q then (true, qs)
    else
      let r := toggleY p qs
      (r.1, q :: r.2)

/-- Multiply single term `(m, c)` by `Y_p` modulo `Y_p^2 = 1 - X_p^2`. -/
def mulTermY (p : Nat) (m : Monom) (c : Int) : Poly :=
  let r := toggleY p m.2
  if r.1 then
    let mA : Monom := (m.1, r.2)
    let mB : Monom := (insertX p (insertX p m.1), r.2)
    mergePolyAux 4 [(mA, c)] [(mB, strictInt (-c))]
  else
    [((m.1, r.2), c)]

/-- Map `mulTermY p` over each term of `poly`. -/
def mulPolyYTerms (p : Nat) : Poly → List Poly
  | [] => []
  | (m, c) :: rest => mulTermY p m c :: mulPolyYTerms p rest

/-- Multiply `poly` by `Y_p` modulo `Y_p^2 = 1 - X_p^2`. -/
def mulPolyY (p : Nat) (poly : Poly) : Poly :=
  sumPolyTree 12 (mulPolyYTerms p poly)

/-- Multiply `acc` sequentially by `Y_p` for each `p ∈ ys` modulo `Y_p^2 = 1 - X_p^2`. -/
def applyYsPoly : List Nat → Poly → Poly
  | [], acc => acc
  | p :: ps, acc => mulPolyY p (applyYsPoly ps acc)

/-- Map `insertXs xs` over each term of `poly` as singleton `Poly`s. -/
def applyXsTerms (xs : List Nat) : Poly → List Poly
  | [] => []
  | ((mxs, mys), c) :: rest => [((insertXs xs mxs, mys), c)] :: applyXsTerms xs rest

/-- Multiply `poly` by `∏_{p ∈ xs} X_p` and re-sort canonically. -/
def applyXsPoly (xs : List Nat) (poly : Poly) : Poly :=
  match xs with
  | [] => poly
  | _ :: _ => sumPolyTree 12 (applyXsTerms xs poly)

/-- Normalize an arbitrary input `Poly` into canonical sorted circle-quotient form. -/
def normPoly : Poly → Poly
  | [] => []
  | ((xs, ys), c) :: rest =>
    if isZeroInt c then normPoly rest
    else mergePoly (applyXsPoly xs (applyYsPoly ys [(([], []), strictInt c)])) (normPoly rest)

/-- Multiply a canonical `Poly` by integer scalar `s`, dropping zeros. -/
def scalePoly (s : Int) : Poly → Poly
  | [] => []
  | (m, c) :: rest =>
    let sc := strictInt (s * c)
    if isZeroInt sc then scalePoly s rest
    else (m, sc) :: scalePoly s rest

/-- Multiply canonical `R : Poly` by `c * (∏ X_{xs}) * (∏ Y_{ys})` modulo `Y_p^2 = 1 - X_p^2`. -/
def mulByMonom (xs ys : List Nat) (c : Int) (R : Poly) : Poly :=
  if isZeroInt c then []
  else applyXsPoly xs (applyYsPoly ys (scalePoly c R))

/-- Multiply canonical `R : Poly` by sparse basis polynomial `bi`. -/
def mulByBasisPoly (R : Poly) : Poly → Poly
  | [] => []
  | [((xs, ys), c)] => mulByMonom xs ys c R
  | ((xs, ys), c) :: rest => mergePoly (mulByMonom xs ys c R) (mulByBasisPoly R rest)

/-- Collect nonzero `q_{ij} • nb_j` terms along a matrix row. -/
def rowPolyTerms : List Poly → List Int → List Poly
  | [], _ => []
  | _, [] => []
  | nbj :: nbjs, qij :: qs =>
    if isZeroInt qij then rowPolyTerms nbjs qs
    else scalePoly qij nbj :: rowPolyTerms nbjs qs

/-- Collect `bi * (∑_j Q_{ij} nb_j)` across a slice of rows `(bis, qrows)`. -/
def quadSliceRowTerms (allNBs : List Poly) : List Poly → List (List Int) → List Poly
  | [], _ => []
  | _, [] => []
  | bi :: bis, qrow :: qrows =>
    mulByBasisPoly (sumPolyTree 10 (rowPolyTerms allNBs qrow)) bi ::
      quadSliceRowTerms allNBs bis qrows

/-- Expand a slice `(bis, qrows)` against full basis `allBs` into canonical sorted `Poly`. -/
def expandQuadSlice (allBs : List Poly) (bis : List Poly) (qrows : List (List Int)) : Poly :=
  sumPolyTree 10 (quadSliceRowTerms (allBs.map normPoly) bis qrows)

/-- Split a list at index `n` into `(take n, drop n)`. -/
def splitAtList {α : Type} : Nat → List α → List α × List α
  | 0, xs => ([], xs)
  | _ + 1, [] => ([], [])
  | n + 1, x :: xs =>
    let r := splitAtList n xs
    (x :: r.1, r.2)

/-- Extract the `k`-th slice of size `sz` from `xs`. -/
def nthSlice {α : Type} : Nat → Nat → List α → List α
  | 0, sz, xs => (splitAtList sz xs).1
  | k + 1, sz, xs => nthSlice k sz (splitAtList sz xs).2

/-- Drop `k` slices of size `sz` from `xs`. -/
def afterSlices {α : Type} : Nat → Nat → List α → List α
  | 0, _, xs => xs
  | k + 1, sz, xs => afterSlices k sz (splitAtList sz xs).2

/-- Evaluate the `k`-th `sz`-row slice of `bᵀ Q b`. -/
def quadSlice (sz k : Nat) (bs : List Poly) (Q : List (List Int)) : Poly :=
  expandQuadSlice bs (nthSlice k sz bs) (nthSlice k sz Q)

/-- Evaluate the trailing remainder after `s` slices of size `sz`. -/
def quadTailSlice (sz s : Nat) (bs : List Poly) (Q : List (List Int)) : Poly :=
  expandQuadSlice bs (afterSlices s sz bs) (afterSlices s sz Q)

/-- Expand `(bis, qrows)` into `s` slices of `sz` rows plus trailing slice. -/
def quadSlicesAux (allBs : List Poly) (sz : Nat) :
    Nat → List Poly → List (List Int) → List Poly
  | 0, bis, qrows => [expandQuadSlice allBs bis qrows]
  | s + 1, bis, qrows =>
    let sb := splitAtList sz bis
    let sq := splitAtList sz qrows
    expandQuadSlice allBs sb.1 sq.1 :: quadSlicesAux allBs sz s sb.2 sq.2

/-- Canonical reduced `Poly` of `bᵀ Q b` via 10 slices of `≤ 8` rows (`9 * 8 = 72`, max rows `78`). -/
def expandQuadPoly (bs : List Poly) (Q : List (List Int)) : Poly :=
  sumPolyList (quadSlicesAux bs 8 9 bs Q)

/-! ## Sequential Integer Matrix PSD Checker (`K2 • Q = Rᵀ R + Δ`, `Δ` Symmetric Diag-Dom) -/

/-- Multiply a row of integers by scalar `c`. -/
def scaleRow (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => strictInt (c * x) :: scaleRow c xs

/-- Multiply a matrix of integers by scalar `c`. -/
def scaleMat (c : Int) : List (List Int) → List (List Int)
  | [] => []
  | r :: rs => scaleRow c r :: scaleMat c rs

/-- Compute `mrow - c • r`, padding with zeros if `mrow` is shorter than `r`. -/
def subMulRow (c : Int) : List Int → List Int → List Int
  | [], mrow => mrow
  | b :: bs, [] => strictInt (-c * b) :: subMulRow c bs []
  | b :: bs, x :: xs => (if isZeroInt b then x else strictInt (x - c * b)) :: subMulRow c bs xs

/-- Subtract the rank-1 outer product `cs ⊗ rFull` from `mrows`. -/
def subOuter (rFull : List Int) : List Int → List (List Int) → List (List Int)
  | [], mrows => mrows
  | c :: cs, [] => subMulRow c rFull [] :: subOuter rFull cs []
  | c :: cs, mrow :: mrows =>
    (if isZeroInt c then mrow else subMulRow c rFull mrow) :: subOuter rFull cs mrows

/-- Compute the exact residual matrix `Δ = K2 • Q - ∑_{r ∈ Rrows} r ⊗ r`. -/
def computeDelta (K2 : Int) (Q : List (List Int)) : List (List Int) → List (List Int)
  | [] => scaleMat K2 Q
  | r :: rs => subOuter r r (computeDelta K2 Q rs)

/-- Sum of `|d|` across a list of off-diagonal entries. -/
def sumAbs : List Int → Int
  | [] => 0
  | d :: ds => strictInt (absInt d + sumAbs ds)

/-- Split a list of non-empty rows into `(first_column, remaining_columns)`. -/
def splitFirstCol : List (List Int) → Option (List Int × List (List Int))
  | [] => some ([], [])
  | [] :: _ => none
  | (c :: r) :: rows =>
    match splitFirstCol rows with
    | none => none
    | some (cs, rs) => some (c :: cs, r :: rs)

/-- Accumulate `|off_j|` onto the running diagonal penalty vector `ps`. -/
def addAbsList : List Int → List Int → List Int
  | [], ps => ps
  | d :: ds, [] => absInt d :: addAbsList ds []
  | d :: ds, p :: ps => strictInt (absInt d + p) :: addAbsList ds ps

/-- Recursively verify symmetry and Gershgorin diagonal dominance (`Δ_{ii} ≥ p_i + ∑_{j > i} |Δ_{ij}|`)
by peeling one symmetric border `(d0 :: off, col)` at a time and accumulating `|off|` onto `pen`. -/
def checkSymDiagDomAux : Nat → List Int → List (List Int) → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | _ + 1, _ :: _, [] => false
  | _ + 1, _, [] :: _ => false
  | fuel + 1, pen, (d0 :: off) :: rest =>
    let p0 := match pen with | [] => 0 | p :: _ => p
    let ps := match pen with | [] => [] | _ :: ps => ps
    match splitFirstCol rest with
    | none => false
    | some (col, sub) =>
      eqListInt col off && nonnegInt (d0 - (p0 + sumAbs off)) &&
        checkSymDiagDomAux fuel (addAbsList off ps) sub

/-- Top-level symmetry and Gershgorin diagonal dominance check starting with zero penalty `[]`. -/
def checkSymDiagDom (M : List (List Int)) : Bool :=
  checkSymDiagDomAux 100 [] M

/-- Full pure-`Init` PSD certificate check for `(K2, Q, Rrows)`. -/
def checkBlockPSD (K2 : Int) (Q : List (List Int)) (Rrows : List (List Int)) : Bool :=
  nonnegInt (K2 - 1) && checkSymDiagDom (computeDelta K2 Q Rrows)

end IcosahedralGrothendieck.CertCore
