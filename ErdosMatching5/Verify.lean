/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosMatching5

/-!
# Axiom Verification Audit for `ErdosMatching5`

Prints the Lean 4 kernel axioms used by the `334` explicitly listed public
theorems and lemmas in `ErdosMatching5` (distinct from public
definitions/structures and the `62` separately checked tests in
`ErdosMatching5/Sanity.lean`), covering the Erdős #1020 `s = 2` Matching Conjecture,
Frankl shifting, Kleitman `n = 3r`, pivotal diagonal reduction, unconditional `D(1..3)`,
Interval Gale–Hall packing, `hybridH r j` refutation of `Conjecture H` for `r ≥ 8`,
unshifted `Theorem K`, `J ≥ r - 2` & Hilton–Milner gap, equisatisfiable
shifted-family CNF + verified RUP bridge for `D(5) = 2,366` and all `n ≥ 14`,
full **unshifted** extremal uniqueness via Kneser-graph shift lifting & link propagation
(`r = 2, n ≥ 7`; `r = 3, n ≥ 10`; `r = 5, n = 16` & all `n ≥ 16`), exact Raney Cycle Lemma
& all-`r` fractional LP barriers (`LP_KR` for `r ≥ 4` and universal `J ≥ 2` linear-ramp
cone-LP for `r ≥ 7`), and exact Bollobás–Daykin–Erdős / Frankl–Kupavskii Hilton–Milner
family `H^(r)(n, 2)` with exact Catalan separation over `hybridH r 1` for all `r ≥ 4`).

A clean audit must show ONLY Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) — NEVER `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any
custom axiom.
-/

-- Extremal constructions, Frankl shifting, Kleitman n=3r, pivotal diagonal reduction & unconditional D(1..3) (ShiftingAndReduction.lean: 78 decls)
#print axioms ErdosMatching5.noThreeMatching_mono
#print axioms ErdosMatching5.subset_powersetCard_of_isUniform
#print axioms ErdosMatching5.card_le_choose_of_isUniform
#print axioms ErdosMatching5.card_union_three_disjoint
#print axioms ErdosMatching5.noThreeMatching_of_lt_three_mul
#print axioms ErdosMatching5.powersetCard_noThreeMatching_of_lt_three_mul
#print axioms ErdosMatching5.card_filter_val_lt
#print axioms ErdosMatching5.card_filter_val_ge
#print axioms ErdosMatching5.cliqueFamily_eq_powersetCard_filter
#print axioms ErdosMatching5.cliqueFamily_isUniform
#print axioms ErdosMatching5.cliqueFamily_card
#print axioms ErdosMatching5.cliqueFamily_noThreeMatching
#print axioms ErdosMatching5.mem_starTwoFamily_iff
#print axioms ErdosMatching5.starTwoFamily_isUniform
#print axioms ErdosMatching5.starTwoFamily_card
#print axioms ErdosMatching5.starTwoFamily_noThreeMatching
#print axioms ErdosMatching5.franklA_one_eq_starTwo
#print axioms ErdosMatching5.franklA_self_eq_clique
#print axioms ErdosMatching5.franklA_isUniform
#print axioms ErdosMatching5.franklA_noThreeMatching
#print axioms ErdosMatching5.choose_add_two_sub_choose
#print axioms ErdosMatching5.choose_three_mul_sub_one
#print axioms ErdosMatching5.choose_clique_le_starTwo
#print axioms ErdosMatching5.exists_extremal_lower_bound
#print axioms ErdosMatching5.exists_lower_bound_15_5
#print axioms ErdosMatching5.exists_lower_bound_16_5
#print axioms ErdosMatching5.exists_lower_bound_ge_16_5
#print axioms ErdosMatching5.swapSet_involutive
#print axioms ErdosMatching5.swapSet_card
#print axioms ErdosMatching5.swapSet_disjoint_iff
#print axioms ErdosMatching5.swapSet_eq_insert_erase
#print axioms ErdosMatching5.swapSet_eq_self_of_iff
#print axioms ErdosMatching5.shiftSet_eq_swapSet
#print axioms ErdosMatching5.shiftSet_card
#print axioms ErdosMatching5.shiftMember_card
#print axioms ErdosMatching5.shiftMember_injOn
#print axioms ErdosMatching5.shift_isUniform
#print axioms ErdosMatching5.shift_card
#print axioms ErdosMatching5.setWeight_shiftSet_lt
#print axioms ErdosMatching5.familyWeight_shift_lt
#print axioms ErdosMatching5.mem_shift_not_mem
#print axioms ErdosMatching5.mem_shift_of_j_not_i
#print axioms ErdosMatching5.shift_noThreeMatching
#print axioms ErdosMatching5.isShifted_iff_mem_shiftSet
#print axioms ErdosMatching5.filter_lt_card_le_insert_erase
#print axioms ErdosMatching5.franklA_isShifted
#print axioms ErdosMatching5.starTwoFamily_isShifted
#print axioms ErdosMatching5.cliqueFamily_isShifted
#print axioms ErdosMatching5.exists_shifted_same_card
#print axioms ErdosMatching5.two_mul_choose_three_mul
#print axioms ErdosMatching5.kleitman_3r
#print axioms ErdosMatching5.kleitman_3r_exact
#print axioms ErdosMatching5.emc_r1_all_n
#print axioms ErdosMatching5.diagHolds_1
#print axioms ErdosMatching5.shifted_link_decomposition
#print axioms ErdosMatching5.diagonal_implies_all_n
#print axioms ErdosMatching5.shifted_card_le_board_weight
#print axioms ErdosMatching5.mem_chooseLists_length
#print axioms ErdosMatching5.mem_chooseLists_sublist
#print axioms ErdosMatching5.sublist_mem_chooseLists
#print axioms ErdosMatching5.mem_allRSetsList_iff
#print axioms ErdosMatching5.mem_of_sorted_coord_le
#print axioms ErdosMatching5.not_mem_of_raney_forced_zero
#print axioms ErdosMatching5.topSuffix_card_eq_topSuffixListLen
#print axioms ErdosMatching5.pairwise_of_sublist
#print axioms ErdosMatching5.pairwise_lt_of_mem_chooseLists_finRange
#print axioms ErdosMatching5.eq_of_pairwise_lt_toFinset_eq
#print axioms ErdosMatching5.chooseLists_toFinset_inj
#print axioms ErdosMatching5.chooseLists_nodup
#print axioms ErdosMatching5.sum_list_swap_range
#print axioms ErdosMatching5.sum_range_ite_eq
#print axioms ErdosMatching5.disjoint_toFinset_of_all_not_contains
#print axioms ErdosMatching5.card_le_of_boardDualCert
#print axioms ErdosMatching5.checkBoardDualCert_r2
#print axioms ErdosMatching5.diagHolds_2
#print axioms ErdosMatching5.checkBoardDualCert_r3
#print axioms ErdosMatching5.diagHolds_3
#print axioms ErdosMatching5.erdos_1020_s2_r_le_3

-- Gale-Hall packing, Frankl A_l monotonicity, hybridH refutation of Conjecture H, Theorem K & AS6 J>=r-2 (AllRAndRefutation.lean: 53 decls)
#print axioms ErdosMatching5.prefixCount_le_card
#print axioms ErdosMatching5.prefixCount_mono
#print axioms ErdosMatching5.prefixCount_eq_card_filter_orderEmb
#print axioms ErdosMatching5.orderEmbOfFin_eq_of_val_eq
#print axioms ErdosMatching5.orderEmbOfFin_lt_iff_prefixCount
#print axioms ErdosMatching5.galeLe_iff_prefixCount
#print axioms ErdosMatching5.galeLe_refl
#print axioms ErdosMatching5.galeLe_trans
#print axioms ErdosMatching5.galeLe_antisymm
#print axioms ErdosMatching5.sortedList_getElem_eq_orderEmbOfFin
#print axioms ErdosMatching5.isShifted_iff_gale_downward
#print axioms ErdosMatching5.gale_hall_packing_iff
#print axioms ErdosMatching5.gale_hall_packing_on_board_iff
#print axioms ErdosMatching5.two_mul_add_one_mul_franklSub2
#print axioms ErdosMatching5.card_three_way_slice
#print axioms ErdosMatching5.card_filter_val_Ico
#print axioms ErdosMatching5.franklA_card_diff_identity
#print axioms ErdosMatching5.franklA_card_lt_succ
#print axioms ErdosMatching5.franklA_strict_anti
#print axioms ErdosMatching5.franklA_card_le_starTwo
#print axioms ErdosMatching5.hasDisjointAvoiders_anti
#print axioms ErdosMatching5.jInvariant_eq_of_avoiders
#print axioms ErdosMatching5.prefixCount_step_bound
#print axioms ErdosMatching5.mem_hybridM2Down_iff_galeLe
#print axioms ErdosMatching5.mem_hybridM1Down_iff_galeLe
#print axioms ErdosMatching5.mem_hybridH_iff_galeLe
#print axioms ErdosMatching5.hybridH_isUniform
#print axioms ErdosMatching5.hybridH_isShifted
#print axioms ErdosMatching5.hybridH_noThreeMatching
#print axioms ErdosMatching5.hybridH_jInvariant
#print axioms ErdosMatching5.hybridH_card
#print axioms ErdosMatching5.hybridH_card_lt_franklA
#print axioms ErdosMatching5.hybridH_card_lt_starTwo
#print axioms ErdosMatching5.hybridH_beats_next_franklA_step
#print axioms ErdosMatching5.hybridH_gt_next_franklA_of_base
#print axioms ErdosMatching5.refutation_conjecture_H_ge_8
#print axioms ErdosMatching5.refutation_conjecture_H_j1_ge_6
#print axioms ErdosMatching5.starTwo_card_eq_two_vertex_decomp
#print axioms ErdosMatching5.two_vertex_link_decomp
#print axioms ErdosMatching5.as6_hilton_milner_gap
#print axioms ErdosMatching5.as6_single_avoider_hilton_milner
#print axioms ErdosMatching5.cycAdd_lt
#print axioms ErdosMatching5.cycAdd_right_cancel
#print axioms ErdosMatching5.cycAdd_assoc
#print axioms ErdosMatching5.cycArc_card
#print axioms ErdosMatching5.mem_cycArc_iff
#print axioms ErdosMatching5.cycArc_rot
#print axioms ErdosMatching5.card_perm_cycArc_mem
#print axioms ErdosMatching5.katona_circle_weight_le
#print axioms ErdosMatching5.theorem_K_unshifted
#print axioms ErdosMatching5.theorem_K_j_le_1
#print axioms ErdosMatching5.as6_j_ge_r_sub_2
#print axioms ErdosMatching5.as6_j_ge_r_sub_2_lt_starTwo

-- CNF semantics, verified RUP checker, shiftedEMCCNF equisatisfiability, uniqueness & r=5 headline theorems (SATCert5.lean: 43 decls)
#print axioms ErdosMatching5.Lit.negate_negate
#print axioms ErdosMatching5.evalLit_negate
#print axioms ErdosMatching5.evalLit_mapVar
#print axioms ErdosMatching5.satisfies_append_iff
#print axioms ErdosMatching5.satisfies_mapCNF_of_comp
#print axioms ErdosMatching5.unsat_mapCNF_iff
#print axioms ErdosMatching5.classifyClause_ne_conflict
#print axioms ErdosMatching5.classifyClause_unit_sound
#print axioms ErdosMatching5.rupPassGo_sound
#print axioms ErdosMatching5.rupLoop_sound
#print axioms ErdosMatching5.isRUP_sound
#print axioms ErdosMatching5.checkRUPProof_sound
#print axioms ErdosMatching5.sortedListOf_toFinset
#print axioms ErdosMatching5.sortedListOf_mem_chooseLists
#print axioms ErdosMatching5.sortedListOf_of_mem_chooseLists
#print axioms ErdosMatching5.shiftSortedList_eq_sortedListOf
#print axioms ErdosMatching5.decodedFamily_isUniform
#print axioms ErdosMatching5.mem_decodedFamily_of_mem_chooseLists
#print axioms ErdosMatching5.isShifted_decodedFamily_of_satisfies
#print axioms ErdosMatching5.satisfies_shiftClauses_of_isShifted
#print axioms ErdosMatching5.noThreeMatching_decodedFamily_of_satisfies
#print axioms ErdosMatching5.satisfies_noThreeDisjointClauses_of_noThreeMatching
#print axioms ErdosMatching5.list_take_succ_eq
#print axioms ErdosMatching5.count_true_ge_of_satisfies_atLeastCardClauses
#print axioms ErdosMatching5.satisfies_atLeastCardClauses_of_count_ge
#print axioms ErdosMatching5.exists_shifted_family_of_satisfies_cnf
#print axioms ErdosMatching5.satisfies_cnf_of_shifted_family
#print axioms ErdosMatching5.diag_iff_unsat_shiftedEMCCNF
#print axioms ErdosMatching5.diag4_iff_unsat_shiftedEMC4_CNF
#print axioms ErdosMatching5.diag5_iff_unsat_shiftedEMC5_CNF
#print axioms ErdosMatching5.rup_check_emc1
#print axioms ErdosMatching5.diagHolds_1_via_rup
#print axioms ErdosMatching5.firstAvoider_mem_of_shifted_avoider
#print axioms ErdosMatching5.unsat_shiftedEMC5_unique_iff_forceAvoider
#print axioms ErdosMatching5.uniqueness_shifted_starTwo_16_5
#print axioms ErdosMatching5.uniqueness_shifted_starTwo_16_5_of_rup
#print axioms ErdosMatching5.erdos_1020_r5_s2_n14
#print axioms ErdosMatching5.erdos_1020_r5_s2_n15
#print axioms ErdosMatching5.erdos_1020_r5_s2_n16
#print axioms ErdosMatching5.erdos_1020_r5_s2_all_n_of_diag4
#print axioms ErdosMatching5.erdos_1020_r5_s2_all_n
#print axioms ErdosMatching5.erdos_1020_r5_s2_ge_16
#print axioms ErdosMatching5.erdos_1020_s2_r_le_5_all_n

-- Kneser-graph shift lifting, link propagation, dual complementary slackness & full unshifted uniqueness (UnshiftedUniqueness.lean: 25 decls)
#print axioms ErdosMatching5.kneser_eq_of_card_sdiff_eq_one
#print axioms ErdosMatching5.kneser_two_color_const
#print axioms ErdosMatching5.starTwoOn_comm
#print axioms ErdosMatching5.starTwoOn_zero_one_eq_starTwoFamily
#print axioms ErdosMatching5.starTwoOn_isUniform
#print axioms ErdosMatching5.starTwoOn_noThreeMatching
#print axioms ErdosMatching5.starTwoOn_card
#print axioms ErdosMatching5.starTwoOn_eq_iff
#print axioms ErdosMatching5.card_starTwo_families
#print axioms ErdosMatching5.isStarTwo_of_shift_eq_starTwoOn
#print axioms ErdosMatching5.isStarTwo_of_shifted_unique
#print axioms ErdosMatching5.shifted_link_decomposition_exact
#print axioms ErdosMatching5.shifted_unique_ge_diag_of_base
#print axioms ErdosMatching5.unshifted_unique_ge_diag_of_base
#print axioms ErdosMatching5.list_eq_of_sum_eq_of_le
#print axioms ErdosMatching5.boardDualCert_tight_of_eq
#print axioms ErdosMatching5.firstAvoider_mem_board_trace
#print axioms ErdosMatching5.board_xAt_mono_of_coord_le
#print axioms ErdosMatching5.uniqueness_shifted_starTwo_7_2
#print axioms ErdosMatching5.uniqueness_unshifted_starTwo_ge_7_2
#print axioms ErdosMatching5.uniqueness_shifted_starTwo_10_3
#print axioms ErdosMatching5.uniqueness_unshifted_starTwo_ge_10_3
#print axioms ErdosMatching5.uniqueness_unshifted_starTwo_16_5
#print axioms ErdosMatching5.uniqueness_unshifted_starTwo_16_5_of_rup
#print axioms ErdosMatching5.uniqueness_unshifted_starTwo_ge_16_5_of_rup

-- Exact Raney Cycle Lemma, half-integral Raney-Star LP_KR barrier (r >= 4) & universal linear-ramp cone-LP barrier (r >= 7) (LPBarriers.lean: 29 decls)
#print axioms ErdosMatching5.mem_raneyZeroFamily_iff
#print axioms ErdosMatching5.mem_raneyZeroFamily_iff_orderEmb
#print axioms ErdosMatching5.raneyZeroFamily_gale_upward
#print axioms ErdosMatching5.raneyZeroFamily_not_mem_zero
#print axioms ErdosMatching5.raneyZeroFamily_not_mem_of_shifted
#print axioms ErdosMatching5.raneyWalk_add_period
#print axioms ErdosMatching5.card_goodStarts_eq_two
#print axioms ErdosMatching5.raneyZeroFamily_card
#print axioms ErdosMatching5.starTwoFamily_card_diag_rat
#print axioms ErdosMatching5.raneyStarWeight_bounds
#print axioms ErdosMatching5.raneyStarWeight_raney_zero
#print axioms ErdosMatching5.raneyStarWeight_gale_antitone
#print axioms ErdosMatching5.raneyStarWeight_three_matching
#print axioms ErdosMatching5.raneyStarWeight_kleitman_cut
#print axioms ErdosMatching5.raneyStarWeight_total
#print axioms ErdosMatching5.raneyStarWeight_sub_starTwo
#print axioms ErdosMatching5.raneyStarWeight_gt_starTwo
#print axioms ErdosMatching5.linearRampWeight_bounds
#print axioms ErdosMatching5.linearRampWeight_cone_one
#print axioms ErdosMatching5.linearRampWeight_raney_zero
#print axioms ErdosMatching5.linearRampWeight_gale_antitone
#print axioms ErdosMatching5.linearRampWeight_three_matching
#print axioms ErdosMatching5.sum_inter_card_powersetCard
#print axioms ErdosMatching5.linearRampWeight_kleitman_cut
#print axioms ErdosMatching5.rawLinearRamp_total
#print axioms ErdosMatching5.linearRampWeight_sub_starTwo_ge
#print axioms ErdosMatching5.linearRampWeight_gt_starTwo_ge_8
#print axioms ErdosMatching5.linearRampWeight_gt_starTwo_7
#print axioms ErdosMatching5.linearRampWeight_gt_starTwo

-- Exact BDE/FK Hilton-Milner family H^(r)(n, 2), n-r-2 cardinality & Catalan separation over hybridH r 1 (HiltonMilnerExact.lean: 9 decls)
#print axioms ErdosMatching5.mem_hiltonMilnerTwo_iff
#print axioms ErdosMatching5.hiltonMilnerTwo_isUniform
#print axioms ErdosMatching5.hiltonMilnerTwo_noThreeMatching
#print axioms ErdosMatching5.hiltonMilnerTwo_avoiders_eq_singleton
#print axioms ErdosMatching5.hiltonMilnerTwo_card
#print axioms ErdosMatching5.hiltonMilnerTwo_diag_card
#print axioms ErdosMatching5.hiltonMilnerTwo_not_covered_by_two
#print axioms ErdosMatching5.hiltonMilnerTwo_diag_sub_hybridH1
#print axioms ErdosMatching5.hiltonMilnerTwo_diag_gt_hybridH1

-- UnconditionalR5 and Diag4/Diag5 certificate theorems
#print axioms ErdosMatching5.Diag4Cert.card_le_384_of_j2_r4
#print axioms ErdosMatching5.Diag4Cert.checkDualCertR4J2
#print axioms ErdosMatching5.Diag4Cert.diagHolds_4_unconditional
#print axioms ErdosMatching5.Diag4Cert.erdos_1020_s2_r_le_4_unconditional
#print axioms ErdosMatching5.Diag5CertJ1B.checkDualCertR5J1B
#print axioms ErdosMatching5.Diag5CertJ2P1.checkDualCertR5J2_1
#print axioms ErdosMatching5.Diag5CertJ2P1.checkDualCertR5J2_2
#print axioms ErdosMatching5.Diag5CertJ2P2.checkDualCertR5J2_3
#print axioms ErdosMatching5.Diag5CertJ2P2.checkDualCertR5J2_4a
#print axioms ErdosMatching5.Diag5CertJ2P3.checkDualCertR5J2_4b
#print axioms ErdosMatching5.Diag5CertJ2P3.checkDualCertR5J2_5
#print axioms ErdosMatching5.Diag5CertJ2P4.checkDualCertR5J2_6a
#print axioms ErdosMatching5.Diag5CertJ2P4.checkDualCertR5J2_6b
#print axioms ErdosMatching5.Diag5CertJ2P5.checkDualCertR5J2_7a
#print axioms ErdosMatching5.Diag5CertJ2P5.checkDualCertR5J2_7b
#print axioms ErdosMatching5.Diag5CertJ2P6.checkDualCertR5J2_8
#print axioms ErdosMatching5.DualCertFast.T1.get_set_eq
#print axioms ErdosMatching5.DualCertFast.T1.get_set_ne
#print axioms ErdosMatching5.DualCertFast.T1.sumFn_add
#print axioms ErdosMatching5.DualCertFast.T1.sumFn_eq_range
#print axioms ErdosMatching5.DualCertFast.T1.sumFn_le
#print axioms ErdosMatching5.DualCertFast.T1.sumFn_mul_left
#print axioms ErdosMatching5.DualCertFast.T1.sumW_addAt
#print axioms ErdosMatching5.DualCertFast.T1.sumW_const_zero
#print axioms ErdosMatching5.DualCertFast.T1.sumW_eq_sumFn
#print axioms ErdosMatching5.DualCertFast.T2.get_set_eq
#print axioms ErdosMatching5.DualCertFast.T2.get_set_ne
#print axioms ErdosMatching5.DualCertFast.T2.sumFn_add
#print axioms ErdosMatching5.DualCertFast.T2.sumFn_eq_range
#print axioms ErdosMatching5.DualCertFast.T2.sumFn_le
#print axioms ErdosMatching5.DualCertFast.T2.sumFn_mul_left
#print axioms ErdosMatching5.DualCertFast.T2.sumW_addAt
#print axioms ErdosMatching5.DualCertFast.T2.sumW_const_zero
#print axioms ErdosMatching5.DualCertFast.T2.sumW_eq_sumFn
#print axioms ErdosMatching5.DualCertFast.T3.get_set_eq
#print axioms ErdosMatching5.DualCertFast.T3.get_set_ne
#print axioms ErdosMatching5.DualCertFast.T3.sumFn_add
#print axioms ErdosMatching5.DualCertFast.T3.sumFn_eq_range
#print axioms ErdosMatching5.DualCertFast.T3.sumFn_le
#print axioms ErdosMatching5.DualCertFast.T3.sumFn_mul_left
#print axioms ErdosMatching5.DualCertFast.T3.sumW_addAt
#print axioms ErdosMatching5.DualCertFast.T3.sumW_const_zero
#print axioms ErdosMatching5.DualCertFast.T3.sumW_eq_sumFn
#print axioms ErdosMatching5.DualCertFast.T4.get_set_eq
#print axioms ErdosMatching5.DualCertFast.T4.get_set_ne
#print axioms ErdosMatching5.DualCertFast.T4.sumFn_add
#print axioms ErdosMatching5.DualCertFast.T4.sumFn_eq_range
#print axioms ErdosMatching5.DualCertFast.T4.sumFn_le
#print axioms ErdosMatching5.DualCertFast.T4.sumFn_mul_left
#print axioms ErdosMatching5.DualCertFast.T4.sumW_addAt
#print axioms ErdosMatching5.DualCertFast.T4.sumW_const_zero
#print axioms ErdosMatching5.DualCertFast.T4.sumW_eq_sumFn
#print axioms ErdosMatching5.DualCertFast.T5.get_ofList
#print axioms ErdosMatching5.DualCertFast.T5.get_ofListGo
#print axioms ErdosMatching5.DualCertFast.T5.get_set_eq
#print axioms ErdosMatching5.DualCertFast.T5.get_set_ne
#print axioms ErdosMatching5.DualCertFast.T5.sumFn_add
#print axioms ErdosMatching5.DualCertFast.T5.sumFn_eq_range
#print axioms ErdosMatching5.DualCertFast.T5.sumFn_eq_range_of_zero
#print axioms ErdosMatching5.DualCertFast.T5.sumFn_le
#print axioms ErdosMatching5.DualCertFast.T5.sumFn_mul_left
#print axioms ErdosMatching5.DualCertFast.T5.sumW_addAt
#print axioms ErdosMatching5.DualCertFast.T5.sumW_const_zero
#print axioms ErdosMatching5.DualCertFast.T5.sumW_eq_sumFn
#print axioms ErdosMatching5.DualCertFast.card_le_of_scaledBoardCert
#print axioms ErdosMatching5.DualCertFast.checkColsGo_sound
#print axioms ErdosMatching5.DualCertFast.disjoint_toFinset_of_bitmask_and_eq_zero
#print axioms ErdosMatching5.DualCertFast.exists_compressed_avoiders_2
#print axioms ErdosMatching5.DualCertFast.fastTopSuffixGo_spec
#print axioms ErdosMatching5.DualCertFast.fastTopSuffixLen_eq_card_topSuffix
#print axioms ErdosMatching5.DualCertFast.foldl_addAt2_sumW
#print axioms ErdosMatching5.DualCertFast.foldl_addAt3_sumW
#print axioms ErdosMatching5.DualCertFast.foldl_addAt_sumW
#print axioms ErdosMatching5.DualCertFast.isRaneyCoords_iff
#print axioms ErdosMatching5.DualCertFast.isSelfDisjCoords_iff
#print axioms ErdosMatching5.DualCertFast.listCoordLe_iff
#print axioms ErdosMatching5.DualCertFast.mem_of_forcedOne_gale
#print axioms ErdosMatching5.DualCertFast.not_mem_of_j2_top_tail
#print axioms ErdosMatching5.DualCertFast.not_mem_of_selfDisj_avoider
#print axioms ErdosMatching5.DualCertFast.testBit_foldl_lor_shift
#print axioms ErdosMatching5.DualCertFast.testBit_natListBitmask
#print axioms ErdosMatching5.StrictCoverThree.card_lt_starTwo_of_cover_three
#print axioms ErdosMatching5.UnconditionalR5.card_le_2365_of_j2_r5
#print axioms ErdosMatching5.UnconditionalR5.card_lt_2366_of_j_le_1_avoider_r5
#print axioms ErdosMatching5.UnconditionalR5.diagHolds_5_unconditional
#print axioms ErdosMatching5.UnconditionalR5.erdos_1020_r5_s2_all_n_unconditional
#print axioms ErdosMatching5.UnconditionalR5.erdos_1020_r5_s2_ge_16_unconditional
#print axioms ErdosMatching5.UnconditionalR5.erdos_1020_r5_s2_n16_unconditional
#print axioms ErdosMatching5.UnconditionalR5.erdos_1020_s2_r_le_5_all_n_unconditional
#print axioms ErdosMatching5.UnconditionalR5.prefixCount_le_of_smallest
#print axioms ErdosMatching5.UnconditionalR5.uniqueness_shifted_starTwo_16_5_unconditional
#print axioms ErdosMatching5.UnconditionalR5.uniqueness_unshifted_starTwo_16_5_unconditional
#print axioms ErdosMatching5.UnconditionalR5.uniqueness_unshifted_starTwo_ge_16_5_unconditional
#print axioms ErdosMatching5.UnconditionalR5.unsat_shiftedEMC4_CNF_unconditional
#print axioms ErdosMatching5.UnconditionalR5.unsat_shiftedEMC5_CNF_unconditional
#print axioms ErdosMatching5.UnconditionalR5.unsat_shiftedEMC5_forceAvoider_CNF_unconditional
#print axioms ErdosMatching5.UnconditionalR5.unsat_shiftedEMC5_unique_CNF_unconditional
