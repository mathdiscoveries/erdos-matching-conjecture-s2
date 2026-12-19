/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import Challenge

import Mathlib.Tactic

/-!
# Specification Sanity Tests and Non-Vacuity Witnesses for `ErdosMatching5`

Literal-mode tests against `Challenge.lean` (`namespace ErdosMatching5`):
- kernel-matched `*_nonvacuous` witnesses for all 15 binder-bearing compared
  theorems (`erdos_1020_r5_s2_n15` is a zero-binder ground theorem);
- substantive affirmative and top-level negative unit tests for all 23 surface
  definitions of `Challenge.lean`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section

namespace ErdosMatching5Sanity

open ErdosMatching5 Finset
open scoped BigOperators

/-! ## Helper Lemmas (Spec-Referencing) -/

private theorem singleton_isUniform {r n : ℕ} (E : Finset (Fin n)) (hE : E.card = r) :
    IsUniform r ({E} : Finset (Finset (Fin n))) := by
  intro A hA
  rw [mem_singleton.1 hA]
  exact hE

private theorem singleton_noThreeMatching {n : ℕ} (E : Finset (Fin n)) (hE : E.Nonempty) :
    NoThreeMatching ({E} : Finset (Finset (Fin n))) := by
  rintro ⟨A, hA, B, hB, _, _, hAB, -⟩
  rw [mem_singleton.1 hA, mem_singleton.1 hB] at hAB
  obtain ⟨x, hx⟩ := hE
  exact Finset.disjoint_left.1 hAB hx hx

/-! ## 1. Surface Definition Tests (Affirmative and Negative, All 23 Definitions) -/

theorem sanity_IsUniform_pos :
    IsUniform 2 ({({(0 : Fin 4), 1} : Finset (Fin 4))} : Finset (Finset (Fin 4))) :=
  singleton_isUniform {0, 1} (by decide)

theorem sanity_IsUniform_neg :
    ¬ IsUniform 2 ({({(0 : Fin 4)} : Finset (Fin 4))} : Finset (Finset (Fin 4))) := by
  intro h
  have hcard := h {(0 : Fin 4)} (mem_singleton_self _)
  norm_num at hcard

theorem sanity_HasThreeMatching_pos :
    HasThreeMatching ({({(0 : Fin 3)}), ({1}), ({2})} : Finset (Finset (Fin 3))) := by
  refine ⟨{(0 : Fin 3)}, by simp, {(1 : Fin 3)}, by simp, {(2 : Fin 3)}, by simp,
    by decide, by decide, by decide⟩

theorem sanity_HasThreeMatching_neg :
    ¬ HasThreeMatching ({({(0 : Fin 3)}), ({1})} : Finset (Finset (Fin 3))) := by
  rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩
  simp only [mem_insert, mem_singleton] at hA hB hC
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;>
    first
    | exact absurd hAB (by decide)
    | exact absurd hAC (by decide)
    | exact absurd hBC (by decide)

theorem sanity_NoThreeMatching_pos :
    NoThreeMatching ({({(0 : Fin 3)}), ({1})} : Finset (Finset (Fin 3))) :=
  sanity_HasThreeMatching_neg

theorem sanity_NoThreeMatching_neg :
    ¬ NoThreeMatching ({({(0 : Fin 3)}), ({1}), ({2})} : Finset (Finset (Fin 3))) :=
  fun h => h sanity_HasThreeMatching_pos

theorem sanity_starTwoFamily_pos :
    ({(0 : Fin 4), 2} : Finset (Fin 4)) ∈ starTwoFamily 4 2 := by
  simp only [starTwoFamily, mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨by decide, ⟨0, by simp, by decide⟩⟩

theorem sanity_starTwoFamily_neg :
    ({(2 : Fin 4), 3} : Finset (Fin 4)) ∉ starTwoFamily 4 2 := by
  simp only [starTwoFamily, mem_filter, mem_powersetCard, subset_univ, true_and]
  rintro ⟨-, x, hx, hlt⟩
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl <;> omega

theorem sanity_franklA_pos :
    ({(0 : Fin 7), 1} : Finset (Fin 7)) ∈ franklA 7 2 2 := by
  simp only [franklA, mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨by decide, by decide⟩

theorem sanity_franklA_neg :
    ({(0 : Fin 7), 5} : Finset (Fin 7)) ∉ franklA 7 2 2 := by
  simp only [franklA, mem_filter, mem_powersetCard, subset_univ, true_and]
  rintro ⟨-, h⟩
  revert h
  decide

theorem sanity_shiftSet_pos :
    shiftSet (0 : Fin 4) 2 ({1, 2} : Finset (Fin 4)) = {0, 1} := by
  unfold shiftSet
  decide

theorem sanity_shiftSet_neg :
    shiftSet (0 : Fin 4) 2 ({1, 2} : Finset (Fin 4)) ≠ {1, 2} := by
  rw [sanity_shiftSet_pos]
  decide

theorem sanity_shiftMember_pos :
    shiftMember (0 : Fin 4) 2 ({({1, 2})} : Finset (Finset (Fin 4))) {1, 2} = {0, 1} := by
  unfold shiftMember shiftSet
  decide

theorem sanity_shiftMember_neg :
    shiftMember (0 : Fin 4) 2 ({({0, 1}), ({1, 2})} : Finset (Finset (Fin 4))) {1, 2} ≠ {0, 1} := by
  unfold shiftMember shiftSet
  decide

theorem sanity_shift_pos :
    ({(0 : Fin 4), 1} : Finset (Fin 4)) ∈
      shift (0 : Fin 4) 2 ({({1, 2})} : Finset (Finset (Fin 4))) := by
  unfold shift shiftMember shiftSet
  decide

theorem sanity_shift_neg :
    ({(1 : Fin 4), 2} : Finset (Fin 4)) ∉
      shift (0 : Fin 4) 2 ({({1, 2})} : Finset (Finset (Fin 4))) := by
  unfold shift shiftMember shiftSet
  decide

theorem sanity_IsShifted_pos :
    IsShifted ({({(0 : Fin 3)} : Finset (Fin 3))} : Finset (Finset (Fin 3))) := by
  intro i j hij
  have hj0 : (j : Fin 3) ≠ 0 := by
    intro h
    rw [h] at hij
    omega
  ext A
  simp only [shift, mem_image, mem_singleton]
  constructor
  · rintro ⟨B, rfl, rfl⟩
    simp [shiftMember, shiftSet, hj0]
  · rintro rfl
    refine ⟨{0}, rfl, ?_⟩
    simp [shiftMember, shiftSet, hj0]

theorem sanity_IsShifted_neg :
    ¬ IsShifted ({({(1 : Fin 3)} : Finset (Fin 3))} : Finset (Finset (Fin 3))) := by
  intro h
  have h01 := h (0 : Fin 3) 1 (by decide)
  have hmem : ({(0 : Fin 3)} : Finset (Fin 3)) ∈
      shift (0 : Fin 3) 1 ({({(1 : Fin 3)} : Finset (Fin 3))} : Finset (Finset (Fin 3))) := by
    unfold shift shiftMember shiftSet
    decide
  rw [h01] at hmem
  revert hmem
  decide

theorem sanity_DiagHolds_pos : DiagHolds 1 := by
  intro F hU hN
  change F.card ≤ 2
  by_contra hgt
  have h3 : 3 ≤ F.card := by omega
  obtain ⟨S, hSF, hScard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := Finset.card_eq_three.1 hScard
  have hAF : A ∈ F := hSF (by simp)
  have hBF : B ∈ F := hSF (by simp)
  have hCF : C ∈ F := hSF (by simp)
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (hU A hAF)
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 (hU B hBF)
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 (hU C hCF)
  have hab : a ≠ b := fun h => hAB (by subst h; rfl)
  have hac : a ≠ c := fun h => hAC (by subst h; rfl)
  have hbc : b ≠ c := fun h => hBC (by subst h; rfl)
  exact hN ⟨{a}, hAF, {b}, hBF, {c}, hCF,
    Finset.disjoint_singleton.2 hab,
    Finset.disjoint_singleton.2 hac,
    Finset.disjoint_singleton.2 hbc⟩

theorem sanity_DiagHolds_neg :
    ¬ (DiagHolds 1 →
      ∀ F : Finset (Finset (Fin 4)), IsUniform 1 F → NoThreeMatching F → F.card ≤ 1) := by
  intro h
  have h1 := h sanity_DiagHolds_pos ({({(0 : Fin 4)}), ({1})} : Finset (Finset (Fin 4)))
    (by
      intro A hA
      simp only [mem_insert, mem_singleton] at hA
      rcases hA with rfl | rfl <;> decide)
    (by
      rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩
      simp only [mem_insert, mem_singleton] at hA hB hC
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;>
        first
        | exact absurd hAB (by decide)
        | exact absurd hAC (by decide)
        | exact absurd hBC (by decide))
  have hcard : ({({(0 : Fin 4)}), ({1})} : Finset (Finset (Fin 4))).card = 2 := by decide
  omega

theorem sanity_prefixCount_pos :
    prefixCount ({(0 : Fin 5), 2, 4} : Finset (Fin 5)) 3 = 2 := by
  unfold prefixCount
  decide

theorem sanity_prefixCount_neg :
    prefixCount ({(0 : Fin 5), 2, 4} : Finset (Fin 5)) 3 ≠ 3 := by
  rw [sanity_prefixCount_pos]
  decide

theorem sanity_HasDisjointAvoiders_pos :
    HasDisjointAvoiders 1 ({({(1 : Fin 5), 2}), ({3, 4})} : Finset (Finset (Fin 5))) := by
  refine ⟨{1, 2}, by simp, {3, 4}, by simp, by decide, ?_, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide

theorem sanity_HasDisjointAvoiders_neg :
    ¬ HasDisjointAvoiders 2 ({({(1 : Fin 5), 2}), ({3, 4})} : Finset (Finset (Fin 5))) := by
  rintro ⟨B, hB, C, hC, hBC, hBj, hCj⟩
  simp only [mem_insert, mem_singleton] at hB hC
  rcases hB with rfl | rfl <;> rcases hC with rfl | rfl
  · exact absurd hBC (by decide)
  · have h1 := hBj 1 (by simp)
    revert h1
    decide
  · have h1 := hCj 1 (by simp)
    revert h1
    decide
  · exact absurd hBC (by decide)

theorem sanity_jInvariant_pos :
    jInvariant 3 ({({(1 : Fin 5), 2}), ({3, 4})} : Finset (Finset (Fin 5))) = 1 := by
  unfold jInvariant
  have hS : (Finset.range 3).filter
      (fun j => HasDisjointAvoiders j ({({(1 : Fin 5), 2}), ({3, 4})} : Finset (Finset (Fin 5)))) =
      {0, 1} := by
    ext j
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hj, hda⟩
      interval_cases j
      · left; rfl
      · right; rfl
      · exact absurd hda sanity_HasDisjointAvoiders_neg
    · rintro (rfl | rfl)
      · refine ⟨by decide, ⟨{1, 2}, by simp, {3, 4}, by simp, by decide, ?_, ?_⟩⟩ <;>
          intro x _ <;> exact Nat.zero_le _
      · exact ⟨by decide, sanity_HasDisjointAvoiders_pos⟩
  simp only [hS]
  have hne : ({0, 1} : Finset ℕ).Nonempty := ⟨0, by simp⟩
  simp only [hne, ↓reduceDIte]
  have hmax : ({0, 1} : Finset ℕ).max' hne = 1 := by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ (by intro y hy; simp at hy; rcases hy with rfl | rfl <;> omega)
    · exact Finset.le_max' _ 1 (by simp)
  rw [hmax]
  rfl

theorem sanity_jInvariant_neg :
    jInvariant 3 ({({(1 : Fin 5), 2}), ({3, 4})} : Finset (Finset (Fin 5))) ≠ 2 := by
  rw [sanity_jInvariant_pos]
  decide

theorem sanity_jInvariant_empty :
    jInvariant 2 (∅ : Finset (Finset (Fin 4))) = -1 := by
  unfold jInvariant
  have hS : (Finset.range 2).filter
      (fun j => HasDisjointAvoiders j (∅ : Finset (Finset (Fin 4)))) = ∅ := by
    ext j
    simp only [mem_filter, mem_range, notMem_empty, iff_false]
    rintro ⟨-, B, hB, -⟩
    exact notMem_empty B hB
  simp [hS]

private theorem mem_hybridM1Down_iff_sanity {r j : ℕ} (E : Finset (Fin (3 * r + 1))) :
    E ∈ hybridM1Down r j ↔
      E.card = r ∧ j ≤ prefixCount E (3 * j - 1) ∧ j + 1 ≤ prefixCount E (r + 2 * j + 1) := by
  simp only [hybridM1Down, Finset.mem_filter, Finset.mem_powersetCard_univ]

private theorem mem_hybridM2Down_iff_sanity {r j : ℕ} (E : Finset (Fin (3 * r + 1))) :
    E ∈ hybridM2Down r j ↔ E.card = r ∧ r ≤ prefixCount E (r + 2 * j + 1) := by
  simp only [hybridM2Down, Finset.mem_filter, Finset.mem_powersetCard_univ]

private theorem mem_raneyZeroFamily_iff_sanity {r : ℕ} (E : Finset (Fin (3 * r + 1))) :
    E ∈ raneyZeroFamily r ↔
      E.card = r ∧ ∀ m : Fin (3 * r + 2), 3 * prefixCount E m.val ≤ m.val := by
  simp only [raneyZeroFamily, Finset.mem_filter, Finset.mem_powersetCard_univ]

theorem sanity_hybridM1Down_pos :
    ({(0 : Fin (3 * 2 + 1)), 4} : Finset (Fin (3 * 2 + 1))) ∈ hybridM1Down 2 1 := by
  rw [mem_hybridM1Down_iff_sanity]
  unfold prefixCount
  exact ⟨by decide, by decide, by decide⟩

theorem sanity_hybridM1Down_neg :
    ({(0 : Fin (3 * 2 + 1)), 5} : Finset (Fin (3 * 2 + 1))) ∉ hybridM1Down 2 1 := by
  rw [mem_hybridM1Down_iff_sanity]
  unfold prefixCount
  rintro ⟨-, -, h⟩
  revert h
  decide

theorem sanity_hybridM2Down_pos :
    ({(3 : Fin (3 * 2 + 1)), 4} : Finset (Fin (3 * 2 + 1))) ∈ hybridM2Down 2 1 := by
  rw [mem_hybridM2Down_iff_sanity]
  unfold prefixCount
  exact ⟨by decide, by decide⟩

theorem sanity_hybridM2Down_neg :
    ({(3 : Fin (3 * 2 + 1)), 5} : Finset (Fin (3 * 2 + 1))) ∉ hybridM2Down 2 1 := by
  rw [mem_hybridM2Down_iff_sanity]
  unfold prefixCount
  rintro ⟨-, h⟩
  revert h
  decide

theorem sanity_hybridH_pos :
    ({(3 : Fin (3 * 2 + 1)), 4} : Finset (Fin (3 * 2 + 1))) ∈ hybridH 2 1 :=
  Finset.mem_union_right _ sanity_hybridM2Down_pos

theorem sanity_hybridH_neg :
    ({(0 : Fin (3 * 2 + 1)), 5} : Finset (Fin (3 * 2 + 1))) ∉ hybridH 2 1 := by
  intro h
  rcases Finset.mem_union.1 h with h1 | h2
  · exact sanity_hybridM1Down_neg h1
  · rw [mem_hybridM2Down_iff_sanity] at h2
    have hlt := h2.2
    unfold prefixCount at hlt
    revert hlt
    decide

theorem sanity_starTwoOn_pos :
    ({(2 : Fin 5), 4} : Finset (Fin 5)) ∈ starTwoOn 5 2 2 3 := by
  simp only [starTwoOn, mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨by decide, Or.inl (by simp)⟩

theorem sanity_starTwoOn_neg :
    ({(0 : Fin 5), 4} : Finset (Fin 5)) ∉ starTwoOn 5 2 2 3 := by
  simp only [starTwoOn, mem_filter, mem_powersetCard, subset_univ, true_and]
  rintro ⟨-, h⟩
  revert h
  decide

theorem sanity_IsStarTwo_pos :
    IsStarTwo 4 2 (starTwoOn 4 2 0 1) :=
  ⟨0, 1, by decide, rfl⟩

theorem sanity_IsStarTwo_neg :
    ¬ IsStarTwo 4 2 (∅ : Finset (Finset (Fin 4))) := by
  rintro ⟨p, q, hpq, hEq⟩
  have hmem : ({p, q} : Finset (Fin 4)) ∈ starTwoOn 4 2 p q := by
    simp only [starTwoOn, mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨Finset.card_pair hpq, Or.inl (by simp)⟩
  rw [← hEq] at hmem
  exact notMem_empty _ hmem

theorem sanity_hiltonMilnerTwo_pos :
    ({(1 : Fin 5), 2} : Finset (Fin 5)) ∈ hiltonMilnerTwo 5 2 0 1 {2, 3} := by
  simp only [hiltonMilnerTwo, mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨by decide, Or.inr (Or.inl ⟨by simp, by decide⟩)⟩

theorem sanity_hiltonMilnerTwo_neg :
    ({(1 : Fin 5), 4} : Finset (Fin 5)) ∉ hiltonMilnerTwo 5 2 0 1 {2, 3} := by
  simp only [hiltonMilnerTwo, mem_filter, mem_powersetCard, subset_univ, true_and]
  rintro ⟨-, h⟩
  revert h
  decide

theorem sanity_raneyZeroFamily_pos :
    ({(2 : Fin (3 * 1 + 1))} : Finset (Fin (3 * 1 + 1))) ∈ raneyZeroFamily 1 := by
  rw [mem_raneyZeroFamily_iff_sanity]
  refine ⟨by decide, ?_⟩
  intro m
  unfold prefixCount
  fin_cases m <;> decide

theorem sanity_raneyZeroFamily_neg :
    ({(0 : Fin (3 * 1 + 1))} : Finset (Fin (3 * 1 + 1))) ∉ raneyZeroFamily 1 := by
  rw [mem_raneyZeroFamily_iff_sanity]
  rintro ⟨-, h⟩
  have h1 := h ⟨1, by decide⟩
  unfold prefixCount at h1
  revert h1
  decide

theorem sanity_raneyStarWeight_pos :
    raneyStarWeight 1 ({(1 : Fin (3 * 1 + 1))} : Finset (Fin (3 * 1 + 1))) = (1 : ℚ) / 2 := by
  unfold raneyStarWeight
  have h0 : (⟨0, Nat.zero_lt_succ (3 * 1)⟩ : Fin (3 * 1 + 1)) ∉
      ({(1 : Fin (3 * 1 + 1))} : Finset (Fin (3 * 1 + 1))) := by
    decide
  have hZ : ({(1 : Fin (3 * 1 + 1))} : Finset (Fin (3 * 1 + 1))) ∉ raneyZeroFamily 1 := by
    rw [mem_raneyZeroFamily_iff_sanity]
    rintro ⟨-, h⟩
    have h2 := h ⟨2, by decide⟩
    unfold prefixCount at h2
    revert h2
    decide
  simp only [h0, hZ, ↓reduceIte]

theorem sanity_raneyStarWeight_neg :
    raneyStarWeight 1 ({(2 : Fin (3 * 1 + 1))} : Finset (Fin (3 * 1 + 1))) ≠ (1 : ℚ) / 2 := by
  unfold raneyStarWeight
  have h0 : (⟨0, Nat.zero_lt_succ (3 * 1)⟩ : Fin (3 * 1 + 1)) ∉
      ({(2 : Fin (3 * 1 + 1))} : Finset (Fin (3 * 1 + 1))) := by
    decide
  simp only [h0, sanity_raneyZeroFamily_pos, ↓reduceIte]
  norm_num

theorem sanity_rawLinearRamp_pos :
    rawLinearRamp 3 ({(0 : Fin (3 * 3 + 1)), 1, 2} : Finset (Fin (3 * 3 + 1))) = 1 := by
  unfold rawLinearRamp prefixCount
  have hpc : (({(0 : Fin (3 * 3 + 1)), 1, 2} : Finset (Fin (3 * 3 + 1))).filter
      (fun x => x.val < 2 * 3 + 2)).card = 3 := by
    decide
  rw [hpc]
  norm_num

theorem sanity_rawLinearRamp_neg :
    rawLinearRamp 3 ({(0 : Fin (3 * 3 + 1)), 1, 8} : Finset (Fin (3 * 3 + 1))) ≠ 1 := by
  unfold rawLinearRamp prefixCount
  have hpc : (({(0 : Fin (3 * 3 + 1)), 1, 8} : Finset (Fin (3 * 3 + 1))).filter
      (fun x => x.val < 2 * 3 + 2)).card = 2 := by
    decide
  rw [hpc]
  norm_num

theorem sanity_linearRampWeight_pos :
    linearRampWeight 3 ({(0 : Fin (3 * 3 + 1)), 1, 2} : Finset (Fin (3 * 3 + 1))) = 1 := by
  unfold linearRampWeight
  have hnotZ : ({(0 : Fin (3 * 3 + 1)), 1, 2} : Finset (Fin (3 * 3 + 1))) ∉ raneyZeroFamily 3 := by
    rw [mem_raneyZeroFamily_iff_sanity]
    rintro ⟨-, h⟩
    have h1 := h ⟨1, by decide⟩
    unfold prefixCount at h1
    revert h1
    decide
  simp only [hnotZ, ↓reduceIte]
  exact sanity_rawLinearRamp_pos

theorem sanity_linearRampWeight_neg :
    linearRampWeight 4 ({(2 : Fin (3 * 4 + 1)), 5, 8, 12} : Finset (Fin (3 * 4 + 1))) ≠
      (1 : ℚ) / 2 := by
  unfold linearRampWeight
  have hZ : ({(2 : Fin (3 * 4 + 1)), 5, 8, 12} : Finset (Fin (3 * 4 + 1))) ∈ raneyZeroFamily 4 := by
    rw [mem_raneyZeroFamily_iff_sanity]
    refine ⟨by decide, ?_⟩
    intro m
    unfold prefixCount
    fin_cases m <;> decide
  simp only [hZ, ↓reduceIte]
  norm_num

/-! ## 2. Non-Vacuity Witnesses (All 15 Binder-Bearing Theorems in `Challenge.lean`) -/

theorem diagHolds_4_unconditional_nonvacuous :
    ∃ (F : Finset (Finset (Fin (3 * 4 + 1)))) (_ : IsUniform 4 F) (_ : NoThreeMatching F), True :=
  ⟨{{0, 1, 2, 3}},
    singleton_isUniform {0, 1, 2, 3} (by decide),
    singleton_noThreeMatching {0, 1, 2, 3} ⟨0, by simp⟩,
    trivial⟩

theorem diagHolds_5_unconditional_nonvacuous :
    ∃ (F : Finset (Finset (Fin (3 * 5 + 1)))) (_ : IsUniform 5 F) (_ : NoThreeMatching F), True :=
  ⟨{{0, 1, 2, 3, 4}},
    singleton_isUniform {0, 1, 2, 3, 4} (by decide),
    singleton_noThreeMatching {0, 1, 2, 3, 4} ⟨0, by simp⟩,
    trivial⟩

theorem erdos_1020_r5_s2_all_n_unconditional_nonvacuous :
    ∃ (n : ℕ) (_ : 14 ≤ n), True :=
  ⟨14, le_rfl, trivial⟩

theorem uniqueness_unshifted_starTwo_ge_16_5_unconditional_nonvacuous :
    ∃ (n : ℕ) (_ : 16 ≤ n) (F : Finset (Finset (Fin n)))
      (_ : IsUniform 5 F) (_ : NoThreeMatching F), True :=
  ⟨16, le_rfl, {{0, 1, 2, 3, 4}},
    singleton_isUniform {0, 1, 2, 3, 4} (by decide),
    singleton_noThreeMatching {0, 1, 2, 3, 4} ⟨0, by simp⟩,
    trivial⟩

theorem erdos_1020_s2_r_le_5_all_n_unconditional_nonvacuous :
    ∃ (r n : ℕ) (_ : 1 ≤ r) (_ : r ≤ 5) (_ : 3 * r - 1 ≤ n)
      (F : Finset (Finset (Fin n))) (_ : IsUniform r F) (_ : NoThreeMatching F), True :=
  ⟨2, 5, by decide, by decide, by decide, {{0, 1}},
    singleton_isUniform {0, 1} (by decide),
    singleton_noThreeMatching {0, 1} ⟨0, by simp⟩,
    trivial⟩

theorem uniqueness_unshifted_starTwo_ge_7_2_nonvacuous :
    ∃ (n : ℕ) (_ : 7 ≤ n) (F : Finset (Finset (Fin n)))
      (_ : IsUniform 2 F) (_ : NoThreeMatching F), True :=
  ⟨7, le_rfl, {{0, 1}},
    singleton_isUniform {0, 1} (by decide),
    singleton_noThreeMatching {0, 1} ⟨0, by simp⟩,
    trivial⟩

theorem uniqueness_unshifted_starTwo_ge_10_3_nonvacuous :
    ∃ (n : ℕ) (_ : 10 ≤ n) (F : Finset (Finset (Fin n)))
      (_ : IsUniform 3 F) (_ : NoThreeMatching F), True :=
  ⟨10, le_rfl, {{0, 1, 2}},
    singleton_isUniform {0, 1, 2} (by decide),
    singleton_noThreeMatching {0, 1, 2} ⟨0, by simp⟩,
    trivial⟩

theorem theorem_K_unshifted_nonvacuous :
    ∃ (r : ℕ) (_ : 2 ≤ r) (F : Finset (Finset (Fin (3 * r + 1))))
      (_ : IsUniform r F) (_ : NoThreeMatching F) (p q : Fin (3 * r + 1)) (_ : p ≠ q)
      (_ : ∀ E₁ ∈ F, ∀ E₂ ∈ F, p ∉ E₁ → q ∉ E₁ → p ∉ E₂ → q ∉ E₂ → ¬ Disjoint E₁ E₂), True := by
  refine ⟨2, le_rfl, {{2, 3}},
    singleton_isUniform {2, 3} (by decide),
    singleton_noThreeMatching {2, 3} ⟨2, by simp⟩,
    0, 1, by decide, ?_, trivial⟩
  intro E₁ hE₁ E₂ hE₂ _ _ _ _ hdisj
  rw [mem_singleton.1 hE₁, mem_singleton.1 hE₂] at hdisj
  exact Finset.disjoint_left.1 hdisj (by simp : (2 : Fin 7) ∈ ({2, 3} : Finset (Fin 7))) (by simp)

theorem as6_hilton_milner_gap_nonvacuous :
    ∃ (r : ℕ) (_ : 2 ≤ r) (F : Finset (Finset (Fin (3 * r + 1))))
      (_ : IsUniform r F) (_ : NoThreeMatching F) (p q : Fin (3 * r + 1)) (_ : p ≠ q)
      (_ : (F.filter (fun E => p ∉ E ∧ q ∉ E)).Nonempty), True := by
  refine ⟨2, le_rfl, {{2, 3}},
    singleton_isUniform {2, 3} (by decide),
    singleton_noThreeMatching {2, 3} ⟨2, by simp⟩,
    0, 1, by decide, ?_, trivial⟩
  refine ⟨{2, 3}, mem_filter.2 ⟨mem_singleton_self _, by decide, by decide⟩⟩

theorem hiltonMilnerTwo_diag_gt_hybridH1_nonvacuous :
    ∃ (r : ℕ) (_ : 4 ≤ r) (p q : Fin (3 * r + 1)) (_ : p ≠ q)
      (E₀ : Finset (Fin (3 * r + 1))) (_ : E₀.card = r) (_ : p ∉ E₀) (_ : q ∉ E₀), True :=
  ⟨4, le_rfl, 0, 1, by decide, {2, 3, 4, 5}, by decide, by decide, by decide, trivial⟩

theorem refutation_conjecture_H_ge_8_nonvacuous :
    ∃ (r : ℕ) (_ : 8 ≤ r), True :=
  ⟨8, le_rfl, trivial⟩

theorem refutation_conjecture_H_j1_ge_6_nonvacuous :
    ∃ (r : ℕ) (_ : 6 ≤ r), True :=
  ⟨6, le_rfl, trivial⟩

theorem as6_j_ge_r_sub_2_lt_starTwo_nonvacuous :
    ∃ (r : ℕ) (_ : 5 ≤ r) (F : Finset (Finset (Fin (3 * r + 1))))
      (_ : IsShifted F) (_ : IsUniform r F) (_ : NoThreeMatching F)
      (_ : HasDisjointAvoiders (r - 2) F), True := by
  let U : Finset (Fin 16) := Finset.univ.filter (fun x : Fin 16 => x.val < 13)
  let F : Finset (Finset (Fin 16)) := U.powersetCard 5
  have hUcard : U.card = 13 := by decide
  have hSh : IsShifted F := by
    intro i j hij
    have hsm : ∀ A ∈ F, shiftMember i j F A = A := by
      intro A hA
      have hsub : A ⊆ U := (mem_powersetCard.1 hA).1
      have hcard : A.card = 5 := (mem_powersetCard.1 hA).2
      unfold shiftMember
      by_cases hmem : shiftSet i j A ∈ F
      · simp only [hmem, ↓reduceIte]
      · exfalso
        apply hmem
        unfold shiftSet
        split_ifs with hcond
        · refine mem_powersetCard.2 ⟨?_, ?_⟩
          · intro x hx
            rcases mem_insert.1 hx with hxi | hx'
            · have hjU : j ∈ U := hsub hcond.1
              have hjlt : j.val < 13 := (mem_filter.1 hjU).2
              exact mem_filter.2 ⟨mem_univ x, hxi ▸ lt_trans hij hjlt⟩
            · exact hsub (mem_of_mem_erase hx')
          · rw [card_insert_of_notMem (fun h => hcond.2 (mem_of_mem_erase h)),
              card_erase_of_mem hcond.1, hcard]
        · exact hA
    ext A
    simp only [shift, mem_image]
    constructor
    · rintro ⟨B, hB, rfl⟩
      rw [hsm B hB]
      exact hB
    · intro hA
      exact ⟨A, hA, hsm A hA⟩
  have hUnif : IsUniform 5 F := fun A hA => (mem_powersetCard.1 hA).2
  have hNo3 : NoThreeMatching F := by
    rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩
    have hAsub : A ⊆ U := (mem_powersetCard.1 hA).1
    have hBsub : B ⊆ U := (mem_powersetCard.1 hB).1
    have hCsub : C ⊆ U := (mem_powersetCard.1 hC).1
    have hsub : A ∪ B ∪ C ⊆ U :=
      union_subset (union_subset hAsub hBsub) hCsub
    have hdisjAB_C : Disjoint (A ∪ B) C := disjoint_union_left.2 ⟨hAC, hBC⟩
    have hcard : (A ∪ B ∪ C).card = 15 := by
      rw [card_union_of_disjoint hdisjAB_C, card_union_of_disjoint hAB,
        (mem_powersetCard.1 hA).2, (mem_powersetCard.1 hB).2, (mem_powersetCard.1 hC).2]
    have hle := card_le_card hsub
    omega
  have hJ : HasDisjointAvoiders (5 - 2) F := by
    refine ⟨{3, 4, 5, 6, 7}, ?_, {8, 9, 10, 11, 12}, ?_, by decide, ?_, ?_⟩
    · refine mem_powersetCard.2 ⟨?_, by decide⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, by decide⟩
    · refine mem_powersetCard.2 ⟨?_, by decide⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, by decide⟩
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨5, le_rfl, F, hSh, hUnif, hNo3, hJ, trivial⟩

theorem raneyStarWeight_gt_starTwo_nonvacuous :
    ∃ (r : ℕ) (_ : 4 ≤ r), True :=
  ⟨4, le_rfl, trivial⟩

theorem linearRampWeight_gt_starTwo_nonvacuous :
    ∃ (r : ℕ) (_ : 7 ≤ r), True :=
  ⟨7, le_rfl, trivial⟩

end ErdosMatching5Sanity
