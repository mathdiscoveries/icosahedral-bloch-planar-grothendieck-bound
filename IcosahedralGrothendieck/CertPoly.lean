/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import IcosahedralGrothendieck.RationalSOSCertCore
public import IcosahedralGrothendieck.CertEP
public import IcosahedralGrothendieck.CertEM
public import IcosahedralGrothendieck.CertOP
public import IcosahedralGrothendieck.CertOM

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

@[expose] public section

namespace IcosahedralGrothendieck.CertCore

/-- Negated scaled target polynomial `-40000000 * (226029 / 3125 - F(X, Y))`. -/
def negTargetPoly : Poly :=
[
  (([], []), .negSucc 2893171199),
  (([0, 5], []), .ofNat 200000000),
  (([0, 6], []), .ofNat 80000000),
  (([0, 7], []), .ofNat 200000000),
  (([0, 8], []), .negSucc 199999999),
  (([0, 9], []), .negSucc 199999999),
  (([0, 10], []), .ofNat 200000000),
  (([1, 5], []), .ofNat 200000000),
  (([1, 6], []), .ofNat 200000000),
  (([1, 7], []), .ofNat 80000000),
  (([1, 8], []), .ofNat 200000000),
  (([1, 9], []), .negSucc 199999999),
  (([1, 10], []), .negSucc 199999999),
  (([2, 5], []), .ofNat 200000000),
  (([2, 6], []), .negSucc 199999999),
  (([2, 7], []), .ofNat 200000000),
  (([2, 8], []), .ofNat 80000000),
  (([2, 9], []), .ofNat 200000000),
  (([2, 10], []), .negSucc 199999999),
  (([3, 5], []), .ofNat 200000000),
  (([3, 6], []), .negSucc 199999999),
  (([3, 7], []), .negSucc 199999999),
  (([3, 8], []), .ofNat 200000000),
  (([3, 9], []), .ofNat 80000000),
  (([3, 10], []), .ofNat 200000000),
  (([4, 5], []), .ofNat 200000000),
  (([4, 6], []), .ofNat 200000000),
  (([4, 7], []), .negSucc 199999999),
  (([4, 8], []), .negSucc 199999999),
  (([4, 9], []), .ofNat 200000000),
  (([4, 10], []), .ofNat 80000000),
  (([5], []), .ofNat 80000000),
  (([6], []), .ofNat 200000000),
  (([7], []), .ofNat 200000000),
  (([8], []), .ofNat 200000000),
  (([9], []), .ofNat 200000000),
  (([10], []), .ofNat 200000000),
  (([], [0, 5]), .ofNat 200000000),
  (([], [0, 6]), .ofNat 80000000),
  (([], [0, 7]), .ofNat 200000000),
  (([], [0, 8]), .negSucc 199999999),
  (([], [0, 9]), .negSucc 199999999),
  (([], [0, 10]), .ofNat 200000000),
  (([], [1, 5]), .ofNat 200000000),
  (([], [1, 6]), .ofNat 200000000),
  (([], [1, 7]), .ofNat 80000000),
  (([], [1, 8]), .ofNat 200000000),
  (([], [1, 9]), .negSucc 199999999),
  (([], [1, 10]), .negSucc 199999999),
  (([], [2, 5]), .ofNat 200000000),
  (([], [2, 6]), .negSucc 199999999),
  (([], [2, 7]), .ofNat 200000000),
  (([], [2, 8]), .ofNat 80000000),
  (([], [2, 9]), .ofNat 200000000),
  (([], [2, 10]), .negSucc 199999999),
  (([], [3, 5]), .ofNat 200000000),
  (([], [3, 6]), .negSucc 199999999),
  (([], [3, 7]), .negSucc 199999999),
  (([], [3, 8]), .ofNat 200000000),
  (([], [3, 9]), .ofNat 80000000),
  (([], [3, 10]), .ofNat 200000000),
  (([], [4, 5]), .ofNat 200000000),
  (([], [4, 6]), .ofNat 200000000),
  (([], [4, 7]), .negSucc 199999999),
  (([], [4, 8]), .negSucc 199999999),
  (([], [4, 9]), .ofNat 200000000),
  (([], [4, 10]), .ofNat 80000000)
]

/-- Pure-kernel polynomial identity across all reduced circle-quotient monomials:
`valEP + valEM + valOP + valOM + normPoly negTargetPoly = []`. -/
theorem sos_poly_identity :
    sumPolyList [valEP, valEM, valOP, valOM, normPoly negTargetPoly] = [] := rfl

end IcosahedralGrothendieck.CertCore
