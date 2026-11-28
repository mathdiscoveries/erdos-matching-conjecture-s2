/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosMatching5.UnconditionalR5

/-!
# Max-Lean Axiom Verification Audit (`VerifyMaxLean.lean`, 97 new public theorems)

Prints the Lean 4 kernel axioms used by EVERY new public theorem across the Max-Lean
hardening modules (`DualCertFast`, `Diag4Cert`, `StrictCoverThree`, `Diag5CertJ1B`,
`Diag5CertJ2P1`–`Diag5CertJ2P6`, `UnconditionalR5`), closing `erdos-matching-conjecture-s2`
from `12/14` to `14/14` (100%) unconditionally in the pure Lean 4 kernel.

A clean audit must show ONLY Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) — NEVER `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any
custom axiom.
-/

-- DualCertFast.lean (65 public theorems)
#print axioms ErdosMatching5.DualCertFast.T1.get_set_eq
#print axioms ErdosMatching5.DualCertFast.T1.get_set_ne
#print axioms ErdosMatching5.DualCertFast.T1.sumW_eq_sumFn
#print axioms ErdosMatching5.DualCertFast.T1.sumW_const_zero
#print axioms ErdosMatching5.DualCertFast.T1.sumW_addAt
#print axioms ErdosMatching5.DualCertFast.T1.sumFn_le
#print axioms ErdosMatching5.DualCertFast.T1.sumFn_add
#print axioms ErdosMatching5.DualCertFast.T1.sumFn_mul_left
#print axioms ErdosMatching5.DualCertFast.T1.sumFn_eq_range
#print axioms ErdosMatching5.DualCertFast.T2.get_set_eq
#print axioms ErdosMatching5.DualCertFast.T2.get_set_ne
#print axioms ErdosMatching5.DualCertFast.T2.sumW_const_zero
#print axioms ErdosMatching5.DualCertFast.T2.sumW_addAt
#print axioms ErdosMatching5.DualCertFast.T2.sumW_eq_sumFn
#print axioms ErdosMatching5.DualCertFast.T2.sumFn_le
#print axioms ErdosMatching5.DualCertFast.T2.sumFn_add
#print axioms ErdosMatching5.DualCertFast.T2.sumFn_mul_left
#print axioms ErdosMatching5.DualCertFast.T2.sumFn_eq_range
#print axioms ErdosMatching5.DualCertFast.T3.get_set_eq
#print axioms ErdosMatching5.DualCertFast.T3.get_set_ne
#print axioms ErdosMatching5.DualCertFast.T3.sumW_const_zero
#print axioms ErdosMatching5.DualCertFast.T3.sumW_addAt
#print axioms ErdosMatching5.DualCertFast.T3.sumW_eq_sumFn
#print axioms ErdosMatching5.DualCertFast.T3.sumFn_le
#print axioms ErdosMatching5.DualCertFast.T3.sumFn_add
#print axioms ErdosMatching5.DualCertFast.T3.sumFn_mul_left
#print axioms ErdosMatching5.DualCertFast.T3.sumFn_eq_range
#print axioms ErdosMatching5.DualCertFast.T4.get_set_eq
#print axioms ErdosMatching5.DualCertFast.T4.get_set_ne
#print axioms ErdosMatching5.DualCertFast.T4.sumW_const_zero
#print axioms ErdosMatching5.DualCertFast.T4.sumW_addAt
#print axioms ErdosMatching5.DualCertFast.T4.sumW_eq_sumFn
#print axioms ErdosMatching5.DualCertFast.T4.sumFn_le
#print axioms ErdosMatching5.DualCertFast.T4.sumFn_add
#print axioms ErdosMatching5.DualCertFast.T4.sumFn_mul_left
#print axioms ErdosMatching5.DualCertFast.T4.sumFn_eq_range
#print axioms ErdosMatching5.DualCertFast.T5.get_set_eq
#print axioms ErdosMatching5.DualCertFast.T5.get_set_ne
#print axioms ErdosMatching5.DualCertFast.T5.sumW_const_zero
#print axioms ErdosMatching5.DualCertFast.T5.sumW_addAt
#print axioms ErdosMatching5.DualCertFast.T5.sumW_eq_sumFn
#print axioms ErdosMatching5.DualCertFast.T5.sumFn_le
#print axioms ErdosMatching5.DualCertFast.T5.sumFn_add
#print axioms ErdosMatching5.DualCertFast.T5.sumFn_mul_left
#print axioms ErdosMatching5.DualCertFast.T5.sumFn_eq_range
#print axioms ErdosMatching5.DualCertFast.T5.sumFn_eq_range_of_zero
#print axioms ErdosMatching5.DualCertFast.T5.get_ofListGo
#print axioms ErdosMatching5.DualCertFast.T5.get_ofList
#print axioms ErdosMatching5.DualCertFast.testBit_foldl_lor_shift
#print axioms ErdosMatching5.DualCertFast.testBit_natListBitmask
#print axioms ErdosMatching5.DualCertFast.disjoint_toFinset_of_bitmask_and_eq_zero
#print axioms ErdosMatching5.DualCertFast.fastTopSuffixGo_spec
#print axioms ErdosMatching5.DualCertFast.fastTopSuffixLen_eq_card_topSuffix
#print axioms ErdosMatching5.DualCertFast.listCoordLe_iff
#print axioms ErdosMatching5.DualCertFast.isRaneyCoords_iff
#print axioms ErdosMatching5.DualCertFast.isSelfDisjCoords_iff
#print axioms ErdosMatching5.DualCertFast.foldl_addAt_sumW
#print axioms ErdosMatching5.DualCertFast.foldl_addAt2_sumW
#print axioms ErdosMatching5.DualCertFast.foldl_addAt3_sumW
#print axioms ErdosMatching5.DualCertFast.not_mem_of_selfDisj_avoider
#print axioms ErdosMatching5.DualCertFast.checkColsGo_sound
#print axioms ErdosMatching5.DualCertFast.card_le_of_scaledBoardCert
#print axioms ErdosMatching5.DualCertFast.exists_compressed_avoiders_2
#print axioms ErdosMatching5.DualCertFast.not_mem_of_j2_top_tail
#print axioms ErdosMatching5.DualCertFast.mem_of_forcedOne_gale

-- Diag4Cert.lean (4 public theorems)
#print axioms ErdosMatching5.Diag4Cert.checkDualCertR4J2
#print axioms ErdosMatching5.Diag4Cert.card_le_384_of_j2_r4
#print axioms ErdosMatching5.Diag4Cert.diagHolds_4_unconditional
#print axioms ErdosMatching5.Diag4Cert.erdos_1020_s2_r_le_4_unconditional

-- StrictCoverThree.lean (1 public theorems)
#print axioms ErdosMatching5.StrictCoverThree.card_lt_starTwo_of_cover_three

-- Diag5CertJ1B.lean (1 public theorems)
#print axioms ErdosMatching5.Diag5CertJ1B.checkDualCertR5J1B

-- Diag5CertJ2P1.lean (2 public theorems)
#print axioms ErdosMatching5.Diag5CertJ2P1.checkDualCertR5J2_1
#print axioms ErdosMatching5.Diag5CertJ2P1.checkDualCertR5J2_2

-- Diag5CertJ2P2.lean (2 public theorems)
#print axioms ErdosMatching5.Diag5CertJ2P2.checkDualCertR5J2_3
#print axioms ErdosMatching5.Diag5CertJ2P2.checkDualCertR5J2_4a

-- Diag5CertJ2P3.lean (2 public theorems)
#print axioms ErdosMatching5.Diag5CertJ2P3.checkDualCertR5J2_4b
#print axioms ErdosMatching5.Diag5CertJ2P3.checkDualCertR5J2_5

-- Diag5CertJ2P4.lean (2 public theorems)
#print axioms ErdosMatching5.Diag5CertJ2P4.checkDualCertR5J2_6a
#print axioms ErdosMatching5.Diag5CertJ2P4.checkDualCertR5J2_6b

-- Diag5CertJ2P5.lean (2 public theorems)
#print axioms ErdosMatching5.Diag5CertJ2P5.checkDualCertR5J2_7a
#print axioms ErdosMatching5.Diag5CertJ2P5.checkDualCertR5J2_7b

-- Diag5CertJ2P6.lean (1 public theorems)
#print axioms ErdosMatching5.Diag5CertJ2P6.checkDualCertR5J2_8

-- UnconditionalR5.lean (15 public theorems)
#print axioms ErdosMatching5.UnconditionalR5.prefixCount_le_of_smallest
#print axioms ErdosMatching5.UnconditionalR5.card_le_2365_of_j2_r5
#print axioms ErdosMatching5.UnconditionalR5.diagHolds_5_unconditional
#print axioms ErdosMatching5.UnconditionalR5.erdos_1020_r5_s2_n16_unconditional
#print axioms ErdosMatching5.UnconditionalR5.erdos_1020_r5_s2_all_n_unconditional
#print axioms ErdosMatching5.UnconditionalR5.erdos_1020_r5_s2_ge_16_unconditional
#print axioms ErdosMatching5.UnconditionalR5.erdos_1020_s2_r_le_5_all_n_unconditional
#print axioms ErdosMatching5.UnconditionalR5.card_lt_2366_of_j_le_1_avoider_r5
#print axioms ErdosMatching5.UnconditionalR5.uniqueness_shifted_starTwo_16_5_unconditional
#print axioms ErdosMatching5.UnconditionalR5.uniqueness_unshifted_starTwo_16_5_unconditional
#print axioms ErdosMatching5.UnconditionalR5.uniqueness_unshifted_starTwo_ge_16_5_unconditional
#print axioms ErdosMatching5.UnconditionalR5.unsat_shiftedEMC4_CNF_unconditional
#print axioms ErdosMatching5.UnconditionalR5.unsat_shiftedEMC5_CNF_unconditional
#print axioms ErdosMatching5.UnconditionalR5.unsat_shiftedEMC5_unique_CNF_unconditional
#print axioms ErdosMatching5.UnconditionalR5.unsat_shiftedEMC5_forceAvoider_CNF_unconditional
