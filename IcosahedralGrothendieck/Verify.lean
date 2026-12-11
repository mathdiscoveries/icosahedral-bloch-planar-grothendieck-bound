/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import IcosahedralGrothendieck

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Pure-Kernel Axiom Verification Audit for `IcosahedralGrothendieck`

Audits every public declaration across all modules of `IcosahedralGrothendieck`.
Zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only.
Generated and checked by AI systems.
-/

#print axioms IcosahedralGrothendieck.CertCore.basisEM
#print axioms IcosahedralGrothendieck.CertCore.qEM
#print axioms IcosahedralGrothendieck.CertCore.rEM
#print axioms IcosahedralGrothendieck.CertCore.psd_EM
#print axioms IcosahedralGrothendieck.CertCore.valEM
#print axioms IcosahedralGrothendieck.CertCore.polyEM_eq
#print axioms IcosahedralGrothendieck.CertCore.basisEP
#print axioms IcosahedralGrothendieck.CertCore.qEP
#print axioms IcosahedralGrothendieck.CertCore.rEP
#print axioms IcosahedralGrothendieck.CertCore.psd_EP
#print axioms IcosahedralGrothendieck.CertCore.valEP
#print axioms IcosahedralGrothendieck.CertCore.polyEP_eq
#print axioms IcosahedralGrothendieck.CertCore.basisOM
#print axioms IcosahedralGrothendieck.CertCore.qOM
#print axioms IcosahedralGrothendieck.CertCore.rOM
#print axioms IcosahedralGrothendieck.CertCore.psd_OM
#print axioms IcosahedralGrothendieck.CertCore.valOM
#print axioms IcosahedralGrothendieck.CertCore.polyOM_eq
#print axioms IcosahedralGrothendieck.CertCore.basisOP
#print axioms IcosahedralGrothendieck.CertCore.qOP
#print axioms IcosahedralGrothendieck.CertCore.rOP
#print axioms IcosahedralGrothendieck.CertCore.psd_OP
#print axioms IcosahedralGrothendieck.CertCore.valOP
#print axioms IcosahedralGrothendieck.CertCore.polyOP_eq
#print axioms IcosahedralGrothendieck.CertCore.negTargetPoly
#print axioms IcosahedralGrothendieck.CertCore.sos_poly_identity
#print axioms IcosahedralGrothendieck.unitVecD
#print axioms IcosahedralGrothendieck.dotD
#print axioms IcosahedralGrothendieck.unitVec3
#print axioms IcosahedralGrothendieck.dot3
#print axioms IcosahedralGrothendieck.unitVec2
#print axioms IcosahedralGrothendieck.dot2
#print axioms IcosahedralGrothendieck.signVal
#print axioms IcosahedralGrothendieck.classicalBellVal
#print axioms IcosahedralGrothendieck.quantum2BellVal
#print axioms IcosahedralGrothendieck.quantum3BellVal
#print axioms IcosahedralGrothendieck.quantumDBellVal
#print axioms IcosahedralGrothendieck.HasClassicalBound
#print axioms IcosahedralGrothendieck.HasPlanarBound
#print axioms IcosahedralGrothendieck.AreCoplanarInR3
#print axioms IcosahedralGrothendieck.rotBy
#print axioms IcosahedralGrothendieck.seidelS
#print axioms IcosahedralGrothendieck.icosahedralBellMat
#print axioms IcosahedralGrothendieck.icosahedral52Mat
#print axioms IcosahedralGrothendieck.chshMat
#print axioms IcosahedralGrothendieck.uWit
#print axioms IcosahedralGrothendieck.pauliObs
#print axioms IcosahedralGrothendieck.unsharpPauliObs
#print axioms IcosahedralGrothendieck.kron2
#print axioms IcosahedralGrothendieck.singletProj
#print axioms IcosahedralGrothendieck.wernerState
#print axioms IcosahedralGrothendieck.wernerBellCorr
#print axioms IcosahedralGrothendieck.unsharpWernerBellCorr
#print axioms IcosahedralGrothendieck.planarWitnessCurve
#print axioms IcosahedralGrothendieck.icoCubicT
#print axioms IcosahedralGrothendieck.icoDegree6Poly
#print axioms IcosahedralGrothendieck.sdp1
#print axioms IcosahedralGrothendieck.sdp2
#print axioms IcosahedralGrothendieck.sdp3
#print axioms IcosahedralGrothendieck.kgFixed3to2
#print axioms IcosahedralGrothendieck.kg3to2
#print axioms IcosahedralGrothendieck.kg2
#print axioms IcosahedralGrothendieck.seidelS_transpose
#print axioms IcosahedralGrothendieck.seidelS_sq
#print axioms IcosahedralGrothendieck.theorem2_matrix_square_identity
#print axioms IcosahedralGrothendieck.theorem2_universal_tsirelson_upper
#print axioms IcosahedralGrothendieck.theorem2_universal_tsirelson_attained
#print axioms IcosahedralGrothendieck.theorem2_spatial_tsirelson_bound
#print axioms IcosahedralGrothendieck.theorem3_classical_lhv_bound
#print axioms IcosahedralGrothendieck.theorem3_classical_lhv_attained_and_crossover
#print axioms IcosahedralGrothendieck.theorem3_icosahedral52_classical_exact
#print axioms IcosahedralGrothendieck.theorem4_planar_witness_attained
#print axioms IcosahedralGrothendieck.theorem4_bifurcation_at_sqrt2_sub_one
#print axioms IcosahedralGrothendieck.theorem4_degree6_ceiling
#print axioms IcosahedralGrothendieck.theorem4_planar_witness_suboptimal_at_3_10
#print axioms IcosahedralGrothendieck.CertCore.isZeroInt
#print axioms IcosahedralGrothendieck.CertCore.strictInt
#print axioms IcosahedralGrothendieck.CertCore.absInt
#print axioms IcosahedralGrothendieck.CertCore.nonnegInt
#print axioms IcosahedralGrothendieck.CertCore.eqInt
#print axioms IcosahedralGrothendieck.CertCore.eqListInt
#print axioms IcosahedralGrothendieck.CertCore.Monom
#print axioms IcosahedralGrothendieck.CertCore.Poly
#print axioms IcosahedralGrothendieck.CertCore.appendPoly
#print axioms IcosahedralGrothendieck.CertCore.cmpListNat
#print axioms IcosahedralGrothendieck.CertCore.cmpMonom
#print axioms IcosahedralGrothendieck.CertCore.mergePolyAux
#print axioms IcosahedralGrothendieck.CertCore.mergePoly
#print axioms IcosahedralGrothendieck.CertCore.sumPolyList
#print axioms IcosahedralGrothendieck.CertCore.mergePolyPairs
#print axioms IcosahedralGrothendieck.CertCore.sumPolyTree
#print axioms IcosahedralGrothendieck.CertCore.insertX
#print axioms IcosahedralGrothendieck.CertCore.insertXs
#print axioms IcosahedralGrothendieck.CertCore.toggleY
#print axioms IcosahedralGrothendieck.CertCore.mulTermY
#print axioms IcosahedralGrothendieck.CertCore.mulPolyYTerms
#print axioms IcosahedralGrothendieck.CertCore.mulPolyY
#print axioms IcosahedralGrothendieck.CertCore.applyYsPoly
#print axioms IcosahedralGrothendieck.CertCore.applyXsTerms
#print axioms IcosahedralGrothendieck.CertCore.applyXsPoly
#print axioms IcosahedralGrothendieck.CertCore.normPoly
#print axioms IcosahedralGrothendieck.CertCore.scalePoly
#print axioms IcosahedralGrothendieck.CertCore.mulByMonom
#print axioms IcosahedralGrothendieck.CertCore.mulByBasisPoly
#print axioms IcosahedralGrothendieck.CertCore.rowPolyTerms
#print axioms IcosahedralGrothendieck.CertCore.quadSliceRowTerms
#print axioms IcosahedralGrothendieck.CertCore.expandQuadSlice
#print axioms IcosahedralGrothendieck.CertCore.splitAtList
#print axioms IcosahedralGrothendieck.CertCore.nthSlice
#print axioms IcosahedralGrothendieck.CertCore.afterSlices
#print axioms IcosahedralGrothendieck.CertCore.quadSlice
#print axioms IcosahedralGrothendieck.CertCore.quadTailSlice
#print axioms IcosahedralGrothendieck.CertCore.quadSlicesAux
#print axioms IcosahedralGrothendieck.CertCore.expandQuadPoly
#print axioms IcosahedralGrothendieck.CertCore.scaleRow
#print axioms IcosahedralGrothendieck.CertCore.scaleMat
#print axioms IcosahedralGrothendieck.CertCore.subMulRow
#print axioms IcosahedralGrothendieck.CertCore.subOuter
#print axioms IcosahedralGrothendieck.CertCore.computeDelta
#print axioms IcosahedralGrothendieck.CertCore.sumAbs
#print axioms IcosahedralGrothendieck.CertCore.splitFirstCol
#print axioms IcosahedralGrothendieck.CertCore.addAbsList
#print axioms IcosahedralGrothendieck.CertCore.checkSymDiagDomAux
#print axioms IcosahedralGrothendieck.CertCore.checkSymDiagDom
#print axioms IcosahedralGrothendieck.CertCore.checkBlockPSD
#print axioms IcosahedralGrothendieck.rotBy_self
#print axioms IcosahedralGrothendieck.rotBy_unitVec2
#print axioms IcosahedralGrothendieck.rotBy_dot2
#print axioms IcosahedralGrothendieck.uWit_unitVec3
#print axioms IcosahedralGrothendieck.theorem5_uWit_quantum3_exact
#print axioms IcosahedralGrothendieck.theorem5_icosahedral52_planar_bound
#print axioms IcosahedralGrothendieck.theorem5_icosahedral52_witness_ratio_exceeds_32_div_3pi_sq
#print axioms IcosahedralGrothendieck.theorem5_kg3to2_supremum_lower
#print axioms IcosahedralGrothendieck.theorem6_chsh_planar_ratio_sqrt2
#print axioms IcosahedralGrothendieck.theorem6_chsh_times_witness_product
#print axioms IcosahedralGrothendieck.theorem6_strict_submultiplicativity_gap
#print axioms IcosahedralGrothendieck.theorem7_unsharp_three_tier_hierarchy
#print axioms IcosahedralGrothendieck.pauliObs_conjTranspose
#print axioms IcosahedralGrothendieck.pauliObs_trace
#print axioms IcosahedralGrothendieck.pauliObs_sq
#print axioms IcosahedralGrothendieck.theorem1_pauliObs_real_iff
#print axioms IcosahedralGrothendieck.wernerState_trace
#print axioms IcosahedralGrothendieck.wernerState_conjTranspose
#print axioms IcosahedralGrothendieck.theorem1_wernerState_posSemidef_iff
#print axioms IcosahedralGrothendieck.theorem1_werner_pauli_born_trace
#print axioms IcosahedralGrothendieck.unsharp_werner_pauli_born_trace
#print axioms IcosahedralGrothendieck.wernerBellCorr_eq_quantum3
#print axioms IcosahedralGrothendieck.unsharpWernerBellCorr_eq_quantum3
#print axioms IcosahedralGrothendieck.coplanar_quantum3_le_planarBound
#print axioms IcosahedralGrothendieck.real_pauli_areCoplanar
#print axioms IcosahedralGrothendieck.theorem1_complex_over_real_witness
