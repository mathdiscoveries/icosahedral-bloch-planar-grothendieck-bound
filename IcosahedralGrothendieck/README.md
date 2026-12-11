# `IcosahedralGrothendieck` Library Modules

Pure-kernel Lean 4 + Mathlib `v4.35.0` library (`0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only).

## Module Map

- `Defs.lean`: All 36 public specification definitions (`unitVecD`, `dotD`, `unitVec3`, `dot3`, `unitVec2`, `dot2`, `signVal`, `classicalBellVal`, `quantum2BellVal`, `quantum3BellVal`, `quantumDBellVal`, `HasClassicalBound`, `HasPlanarBound`, `AreCoplanarInR3`, `rotBy`, `seidelS`, `icosahedralBellMat`, `icosahedral52Mat`, `chshMat`, `uWit`, `pauliObs`, `unsharpPauliObs`, `kron2`, `singletProj`, `wernerState`, `wernerBellCorr`, `unsharpWernerBellCorr`, `planarWitnessCurve`, `icoDegree6Poly`, `sdp1`, `sdp2`, `sdp3`, `kgFixed3to2`, `kg3to2`, `kg2`, plus the auxiliary cubic definition `icoCubicT` used internally in the degree-6 ceiling proof).
- `WernerBridge.lean`: Group 1 (`C01`–`C14`: Pauli and Werner state characterizations, Born-rule trace correlation, real-Pauli equatorial equivalence, and shared-plane coplanar reduction).
- `IcosahedralSpectral.lean`: Groups 2 and 3 (`C15`–`C23`: universal `d`-dimensional Tsirelson upper bound `6(√5 + μ)` for `μ ≥ 0` via the matrix-square identity, algebraic attainment for `d ≥ 3`, and classical LHV upper bound and attainment `max(12, 10 + 6 μ)` for `μ ≥ 0` with crossover at `μ = 1/3`).
- `PlanarBifurcation.lean`: Group 4 (`C24`–`C26`: existential unit-circle attainment of `planarWitnessCurve μ` for `μ ≥ 0`, agreement of the two branch values and sign change of `2 - 2 √2 + 2 μ` at `μ_* = √2 - 1`, and the degree-6 uniform family upper bound `r_ico^6 - 52 r_ico^4 + 48 r_ico^2 + 16 = 0` for `μ ≥ 0`).
- `PlanarSuboptimality.lean`: Group 4 (`C27`: strict suboptimality of `planarWitnessCurve (3 / 10)` via an explicit exact rational witness pair on `S¹`).
- `RationalSOSCertCore.lean`: Zero-Mathlib (`Init`-only) integer quadratic-form residual + Gershgorin diagonal-dominance verifier and modulo-circle canonical sorted sparse polynomial evaluator.
- `CertEP.lean`, `CertEM.lean`, `CertOP.lean`, `CertOM.lean`, `CertPoly.lean`: Four `ℤ_2`-reflection block PSD certificates (`K = 200`, `decide +kernel`) and slice-checkpointed 5,985-monomial polynomial cancellation identity (`rfl`).
- `RationalSOSCertificate.lean`: Structural bridge from `CertCore` to `ℝ`, Group 5 matrix-level bounds (`C28`–`C34`: `Q_{3,ℚ} / (226029 / 3125) > 109336 / 100000 > 32 / (3 π^2)`), Group 6 CHSH witness (`C36` plus internal product helper `> 154624 / 100000`), and Group 7 (`C38`: unbiased unsharp Pauli witness thresholds).
- `GrothendieckBridge.lean`: Canonical matrix-to-supremum bridge (`C35`: `109336 / 100000 < kgFixed3to2 6 6 ≤ kg3to2` exceeding `32 / (3 π^2)` and `√3(√5 - 1)/2`; `C37`: `K3 < 154624 / 100000 < kg2 * kgFixed3to2 6 6 ≤ kg2 * kg3to2` for every real `K3 ≤ 1455 / 1000`).
- `Sanity.lean`: 101 Sanity theorems (72 affirmative/negative definition tests covering all 36 public definitions [35 affirmative + 35 negative kernel-credited surface tests + 2 auxiliary tests for `icoCubicT`] and 29 non-vacuity witnesses matching all 29 binder-bearing compared theorems).
- `Verify.lean`: records `#print axioms` checks for 151 public library declarations (excluding the separate `Sanity.lean` test target).

Generated and checked by AI systems, under author problem framing, verification standards, and audit review. No human mathematician has yet refereed the proof.
