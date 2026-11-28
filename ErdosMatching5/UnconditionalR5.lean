/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosMatching5.ShiftingAndReduction
public import ErdosMatching5.AllRAndRefutation
public import ErdosMatching5.SATCert5
public import ErdosMatching5.UnshiftedUniqueness
public import ErdosMatching5.DualCertFast
public import ErdosMatching5.Diag4Cert
public import ErdosMatching5.StrictCoverThree
public import ErdosMatching5.Diag5CertJ1B
public import ErdosMatching5.Diag5CertJ2P1
public import ErdosMatching5.Diag5CertJ2P2
public import ErdosMatching5.Diag5CertJ2P3
public import ErdosMatching5.Diag5CertJ2P4
public import ErdosMatching5.Diag5CertJ2P5
public import ErdosMatching5.Diag5CertJ2P6

import Mathlib.Tactic

/-!
# Unconditional Pure-Kernel Proofs of `D(5) = 2,366`, Erdős #1020 (`1 ≤ r ≤ 5, s = 2`), and Full Unshifted Extremal Uniqueness (`∀ n ≥ 16`)

Discharges the final two previously RUP-conditional claims of `erdos-matching-conjecture-s2`
**100% unconditionally** inside the pure Lean 4 kernel (`0 sorry`, `0 native_decide`,
standard 3 axioms `propext`, `Classical.choice`, `Quot.sound` only):

1. **Unconditional `D(5) = 2,366` (`diagHolds_5_unconditional : DiagHolds 5`):**
   - `¬ HasDisjointAvoiders 2 F` (`J(F) ≤ 1`): `theorem_K_unshifted` gives `F.card ≤ 2366`.
   - `HasDisjointAvoiders 3 F` (`J(F) ≥ 3`): `as6_j_ge_r_sub_2_lt_starTwo` gives `F.card < 2366`.
   - `HasDisjointAvoiders 2 F ∧ ¬ HasDisjointAvoiders 3 F` (`J(F) = 2`): compressing disjoint
     `{0, 1}`-avoiders yields `B' ⊔ C' = {2, …, 11}` with `2 ∈ B'`. Splitting on membership of
     `{3, 4, 5}` (plus `6` on the 3 balanced branches) yields 11 exhaustive branches, each
     discharged to `F.card ≤ 2365 < 2366` by pure-kernel `rfl`-verified LP dual certificates in
     `Diag5CertJ2A`, `Diag5CertJ2B`, `Diag5CertJ2C`.
   - Together with `Diag4Cert.diagHolds_4_unconditional` and `diagHolds_1`–`diagHolds_3`, this
     settles Erdős #1020 (`s = 2`) for ALL `1 ≤ r ≤ 5` and ALL `n ≥ 3r - 1` unconditionally.

2. **Unconditional Full Unshifted Extremal Uniqueness for `r = 5` across ALL `n ≥ 16`
   (`uniqueness_unshifted_starTwo_ge_16_5_unconditional`):**
   - For shifted `(16, 5)` families of size `2,366` avoiding containment in `starTwoFamily 16 5`,
     `J ≥ 3` and `J = 2` give `F.card < 2366`.
   - For `J ≤ 1`, splitting on `{3, 4, 5, 6, 7} ∈ F`:
     - Branch A (`{3, 4, 5, 6, 7} ∉ F`, so `τ(F) ≤ 3`): `StrictCoverThree.card_lt_starTwo_of_cover_three`
       gives `F.card < 2366` analytically.
     - Branch B (`{3, 4, 5, 6, 7} ∈ F`): `Diag5CertJ1B.checkDualCertR5J1B` gives `F.card ≤ 2365 < 2366`.
   - Lifting via `unshifted_unique_ge_diag_of_base` proves `F.card = C(n, 5) - C(n - 2, 5) ↔ IsStarTwo n 5 F`
     for every arbitrary (unshifted) `5`-uniform `NoThreeMatching` family on `Fin n` (`∀ n ≥ 16`).

3. **Unconditional `SATCert5` Unsatisfiability Corollaries:**
   Derives `Unsat shiftedEMC4_CNF`, `Unsat shiftedEMC5_CNF`, `Unsat shiftedEMC5_unique_CNF`,
   and `Unsat shiftedEMC5_forceAvoider_CNF` unconditionally.
-/

@[expose] public section

namespace ErdosMatching5.UnconditionalR5

open ErdosMatching5
open ErdosMatching5.DualCertFast
open ErdosMatching5.Diag4Cert
open ErdosMatching5.StrictCoverThree
open ErdosMatching5.Diag5CertJ1B
open ErdosMatching5.Diag5CertJ2P1
open ErdosMatching5.Diag5CertJ2P2
open ErdosMatching5.Diag5CertJ2P3
open ErdosMatching5.Diag5CertJ2P4
open ErdosMatching5.Diag5CertJ2P5
open ErdosMatching5.Diag5CertJ2P6

/-! ## 1. General Forced-One Prefix-Count Helper & 11-Branch `J = 2` Bound for `r = 5` -/

/-- If `S : Finset (Fin 16)` has `S.card = 5`, lies inside `{2, …, 11}`, avoids every index in
`excl`, and `fo : List ℕ` consists of the 5 smallest elements of `{2, …, 11} \ excl`, then
`prefixCount S m ≤ (fo.filter (< m)).length` for all `m : ℕ` (so `fo ≤_Gale S`). -/
theorem prefixCount_le_of_smallest {S : Finset (Fin 16)} (hSc : S.card = 5)
    (hSrange : ∀ x ∈ S, 2 ≤ x.val ∧ x.val < 12)
    {excl fo : List ℕ} (hSexcl : ∀ x ∈ S, x.val ∉ excl)
    (hfo_len : fo.length = 5) (hfo_nd : fo.Nodup)
    (hfo_top : ∀ x : Fin 12, 2 ≤ x.val → x.val ∉ excl → x.val ∉ fo → ∀ y ∈ fo, y < x.val) :
    ∀ m : ℕ, prefixCount S m ≤ (fo.filter (fun x => decide (x < m))).length := by
  intro m
  by_cases hall : ∀ y ∈ fo, y < m
  · have hfilt : fo.filter (fun x => decide (x < m)) = fo :=
      List.filter_eq_self.2 (fun y hy => decide_eq_true (hall y hy))
    rw [hfilt, hfo_len, ← hSc]
    exact Finset.card_filter_le _ _
  · push Not at hall
    rcases hall with ⟨y, hy_fo, hmy⟩
    have hsub : (S.filter (fun x => x.val < m)).image Fin.val ⊆
        (fo.filter (fun x => decide (x < m))).toFinset := by
      intro v hv
      rcases Finset.mem_image.1 hv with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.1 hx with ⟨hxS, hxm⟩
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      refine ⟨?_, hxm⟩
      by_contra hnot
      have hlt := hfo_top ⟨x.val, (hSrange x hxS).2⟩ (hSrange x hxS).1 (hSexcl x hxS) hnot y hy_fo
      dsimp only at hlt
      omega
    have hcard_img : ((S.filter (fun x => x.val < m)).image Fin.val).card = prefixCount S m := by
      rw [Finset.card_image_of_injective _ Fin.val_injective]; rfl
    calc prefixCount S m = ((S.filter (fun x => x.val < m)).image Fin.val).card := hcard_img.symm
      _ ≤ ((fo.filter (fun x => decide (x < m))).toFinset).card := Finset.card_le_card hsub
      _ = (fo.filter (fun x => decide (x < m))).length :=
        List.toFinset_card_of_nodup (hfo_nd.filter _)

private theorem j2_fz_r5 {F : Finset (Finset (Fin 16))}
    (hSh : IsShifted F) (hU : IsUniform 5 F) (hN : NoThreeMatching F)
    (hJ2 : HasDisjointAvoiders 2 F)
    (fz : List ℕ) (hfz : fz ∈ [[0, 1, 12, 13, 14]])
    (s : List (Fin 15)) (hs : s ∈ chooseLists (List.finRange 15) 5)
    (hle : listCoordLe fz (s.map Fin.val) = true) :
    s.toFinset.map Fin.castSuccEmb ∉ F := by
  simp only [List.mem_singleton] at hfz
  subst hfz
  have htail : [0, 1] ++ (List.range (5 - 2)).map (fun k => 2 * 5 + 2 + k) = [0, 1, 12, 13, 14] := by
    decide
  exact not_mem_of_j2_top_tail (r := 5) (by decide) hSh hU hN hJ2 hs (htail.symm ▸ hle)

/-- **Unconditional `J = 2` Bound for `r = 5` (`card_le_2365_of_j2_r5`):**
Every left-shifted `5`-uniform `NoThreeMatching` family `F` on `Fin 16` with
`HasDisjointAvoiders 2 F` and `¬ HasDisjointAvoiders 3 F` satisfies `F.card ≤ 2365 < 2366`. -/
theorem card_le_2365_of_j2_r5 (F : Finset (Finset (Fin 16)))
    (hSh : IsShifted F) (hU : IsUniform 5 F) (hN : NoThreeMatching F)
    (hJ2 : HasDisjointAvoiders 2 F) (hNotJ3 : ¬ HasDisjointAvoiders 3 F) :
    F.card ≤ 2365 := by
  rcases exists_compressed_avoiders_2 (r := 5) (by decide) hSh hU hJ2 with
    ⟨B', C', hBF, hCF, hBc, hCc, hdBC, hunion, h2B⟩
  have hBrange : ∀ x ∈ B', 2 ≤ x.val ∧ x.val < 12 := fun x hx =>
    (hunion x).1 (Finset.mem_union_left C' hx)
  have hCrange : ∀ x ∈ C', 2 ≤ x.val ∧ x.val < 12 := fun x hx =>
    (hunion x).1 (Finset.mem_union_right B' hx)
  have hBnotC : ∀ x ∈ B', x ∉ C' := fun x hx hC => Finset.disjoint_left.1 hdBC hx hC
  have hCnotB : ∀ x ∈ C', x ∉ B' := fun x hx hB => Finset.disjoint_left.1 hdBC hB hx
  have hmemC : ∀ x : Fin 16, 2 ≤ x.val → x.val < 12 → x ∉ B' → x ∈ C' := by
    intro x h1 h2 hnotB
    rcases Finset.mem_union.1 ((hunion x).2 ⟨h1, h2⟩) with h | h
    · exact absurd h hnotB
    · exact h
  have hval_not_mem : ∀ {S : Finset (Fin 16)} {v : Fin 16}, v ∉ S → ∀ x ∈ S, x.val ≠ v.val :=
    fun hv x hx hval => hv (Fin.ext hval ▸ hx)
  let v2 : Fin 16 := ⟨2, by decide⟩
  let v3 : Fin 16 := ⟨3, by decide⟩
  let v4 : Fin 16 := ⟨4, by decide⟩
  let v5 : Fin 16 := ⟨5, by decide⟩
  let v6 : Fin 16 := ⟨6, by decide⟩
  have h2notC : v2 ∉ C' := hBnotC v2 h2B
  -- Dispatch helper for any 2-generator branch certificate!
  have run2 : ∀ (cert : ScaledBoardCert 5),
      checkScaledBoardCert 5 2365 cert = true →
      cert.avoidJ = 3 →
      cert.forcedZeros = [[0, 1, 12, 13, 14]] →
      ∀ (foB foC exclB exclC : List ℕ),
      cert.forcedOnes = [foB, foC] →
      (∀ x ∈ B', x.val ∉ exclB) →
      (∀ x ∈ C', x.val ∉ exclC) →
      foB.length = 5 → foB.Nodup →
      (∀ x : Fin 12, 2 ≤ x.val → x.val ∉ exclB → x.val ∉ foB → ∀ y ∈ foB, y < x.val) →
      foC.length = 5 → foC.Nodup →
      (∀ x : Fin 12, 2 ≤ x.val → x.val ∉ exclC → x.val ∉ foC → ∀ y ∈ foC, y < x.val) →
      F.card ≤ 2365 := by
    intro cert hck hav hfz foB foC exclB exclC hfo hBex hCex hBl hBnd hBtop hCl hCnd hCtop
    refine card_le_of_scaledBoardCert (r := 5) (T := 2365) cert hck F hSh hU hN
      (fun _ => hav.symm ▸ hNotJ3) ?_ ?_
    · intro fo hfo_mem s hs hle
      rw [hfo] at hfo_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfo_mem
      rcases hfo_mem with rfl | rfl
      · exact mem_of_forcedOne_gale hSh hU hBF hBl
          (prefixCount_le_of_smallest hBc hBrange hBex hBl hBnd hBtop) hs hle
      · exact mem_of_forcedOne_gale hSh hU hCF hCl
          (prefixCount_le_of_smallest hCc hCrange hCex hCl hCnd hCtop) hs hle
    · intro fz hfz_mem s hs hle
      exact j2_fz_r5 hSh hU hN hJ2 fz (hfz ▸ hfz_mem) s hs hle
  -- Exhaustive 11-way case split on `v3, v4, v5 ∈ B'` (and `v6 ∈ B'` on the 3 balanced cases)!
  by_cases h3 : v3 ∈ B'
  · by_cases h4 : v4 ∈ B'
    · by_cases h5 : v5 ∈ B'
      · -- Branch `J2_1`: `B' ⊇ {2, 3, 4, 5}`, so `C'` avoids `{2, 3, 4, 5}` ⇒ `[6, 7, 8, 9, 10] ≤_Gale C'`!
        refine card_le_of_scaledBoardCert (r := 5) (T := 2365) dualCertR5J2_1 checkDualCertR5J2_1
          F hSh hU hN (fun _ => hNotJ3) ?_ ?_
        · intro fo hfo s hs hle
          have hfo_eq : dualCertR5J2_1.forcedOnes = [[6, 7, 8, 9, 10]] := rfl
          rw [hfo_eq, List.mem_singleton] at hfo; subst hfo
          refine mem_of_forcedOne_gale hSh hU hCF (by decide)
            (prefixCount_le_of_smallest hCc hCrange (excl := [2, 3, 4, 5]) ?_
              (by decide) (by decide) (by decide)) hs hle
          intro x hx hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h
          · exact hval_not_mem h2notC x hx h
          · exact hval_not_mem (hBnotC v3 h3) x hx h
          · exact hval_not_mem (hBnotC v4 h4) x hx h
          · exact hval_not_mem (hBnotC v5 h5) x hx h
        · intro fz hfz s hs hle
          exact j2_fz_r5 hSh hU hN hJ2 fz hfz s hs hle
      · -- Branch `J2_2`: `B' ⊇ {2, 3, 4}`, `5 ∈ C'`
        have h5C : v5 ∈ C' := hmemC v5 (by decide) (by decide) h5
        refine run2 dualCertR5J2_2 checkDualCertR5J2_2 rfl rfl
          [2, 3, 4, 6, 7] [5, 6, 7, 8, 9] [5] [2, 3, 4] rfl ?_ ?_
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · intro x hx hmem; simp only [List.mem_singleton] at hmem
          exact hval_not_mem (hCnotB v5 h5C) x hx hmem
        · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h
          · exact hval_not_mem h2notC x hx h
          · exact hval_not_mem (hBnotC v3 h3) x hx h
          · exact hval_not_mem (hBnotC v4 h4) x hx h
    · have h4C : v4 ∈ C' := hmemC v4 (by decide) (by decide) h4
      by_cases h5 : v5 ∈ B'
      · -- Branch `J2_3`: `B' ⊇ {2, 3, 5}`, `4 ∈ C'`
        refine run2 dualCertR5J2_3 checkDualCertR5J2_3 rfl rfl
          [2, 3, 5, 6, 7] [4, 6, 7, 8, 9] [4] [2, 3, 5] rfl ?_ ?_
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · intro x hx hmem; simp only [List.mem_singleton] at hmem
          exact hval_not_mem (hCnotB v4 h4C) x hx hmem
        · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h
          · exact hval_not_mem h2notC x hx h
          · exact hval_not_mem (hBnotC v3 h3) x hx h
          · exact hval_not_mem (hBnotC v5 h5) x hx h
      · have h5C : v5 ∈ C' := hmemC v5 (by decide) (by decide) h5
        by_cases h6 : v6 ∈ B'
        · -- Branch `J2_4a`: `B' ⊇ {2, 3, 6}`, `C' ⊇ {4, 5}`
          refine run2 dualCertR5J2_4a checkDualCertR5J2_4a rfl rfl
            [2, 3, 6, 7, 8] [4, 5, 7, 8, 9] [4, 5] [2, 3, 6] rfl ?_ ?_
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h
            · exact hval_not_mem (hCnotB v4 h4C) x hx h
            · exact hval_not_mem (hCnotB v5 h5C) x hx h
          · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h
            · exact hval_not_mem h2notC x hx h
            · exact hval_not_mem (hBnotC v3 h3) x hx h
            · exact hval_not_mem (hBnotC v6 h6) x hx h
        · -- Branch `J2_4b`: `B' ⊇ {2, 3}`, `C' ⊇ {4, 5, 6}`
          have h6C : v6 ∈ C' := hmemC v6 (by decide) (by decide) h6
          refine run2 dualCertR5J2_4b checkDualCertR5J2_4b rfl rfl
            [2, 3, 7, 8, 9] [4, 5, 6, 7, 8] [4, 5, 6] [2, 3] rfl ?_ ?_
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h
            · exact hval_not_mem (hCnotB v4 h4C) x hx h
            · exact hval_not_mem (hCnotB v5 h5C) x hx h
            · exact hval_not_mem (hCnotB v6 h6C) x hx h
          · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h
            · exact hval_not_mem h2notC x hx h
            · exact hval_not_mem (hBnotC v3 h3) x hx h
  · have h3C : v3 ∈ C' := hmemC v3 (by decide) (by decide) h3
    by_cases h4 : v4 ∈ B'
    · by_cases h5 : v5 ∈ B'
      · -- Branch `J2_5`: `B' ⊇ {2, 4, 5}`, `3 ∈ C'`
        refine run2 dualCertR5J2_5 checkDualCertR5J2_5 rfl rfl
          [2, 4, 5, 6, 7] [3, 6, 7, 8, 9] [3] [2, 4, 5] rfl ?_ ?_
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · intro x hx hmem; simp only [List.mem_singleton] at hmem
          exact hval_not_mem (hCnotB v3 h3C) x hx hmem
        · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h
          · exact hval_not_mem h2notC x hx h
          · exact hval_not_mem (hBnotC v4 h4) x hx h
          · exact hval_not_mem (hBnotC v5 h5) x hx h
      · have h5C : v5 ∈ C' := hmemC v5 (by decide) (by decide) h5
        by_cases h6 : v6 ∈ B'
        · -- Branch `J2_6a`: `B' ⊇ {2, 4, 6}`, `C' ⊇ {3, 5}`
          refine run2 dualCertR5J2_6a checkDualCertR5J2_6a rfl rfl
            [2, 4, 6, 7, 8] [3, 5, 7, 8, 9] [3, 5] [2, 4, 6] rfl ?_ ?_
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h
            · exact hval_not_mem (hCnotB v3 h3C) x hx h
            · exact hval_not_mem (hCnotB v5 h5C) x hx h
          · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h
            · exact hval_not_mem h2notC x hx h
            · exact hval_not_mem (hBnotC v4 h4) x hx h
            · exact hval_not_mem (hBnotC v6 h6) x hx h
        · -- Branch `J2_6b`: `B' ⊇ {2, 4}`, `C' ⊇ {3, 5, 6}`
          have h6C : v6 ∈ C' := hmemC v6 (by decide) (by decide) h6
          refine run2 dualCertR5J2_6b checkDualCertR5J2_6b rfl rfl
            [2, 4, 7, 8, 9] [3, 5, 6, 7, 8] [3, 5, 6] [2, 4] rfl ?_ ?_
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h
            · exact hval_not_mem (hCnotB v3 h3C) x hx h
            · exact hval_not_mem (hCnotB v5 h5C) x hx h
            · exact hval_not_mem (hCnotB v6 h6C) x hx h
          · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h
            · exact hval_not_mem h2notC x hx h
            · exact hval_not_mem (hBnotC v4 h4) x hx h
    · have h4C : v4 ∈ C' := hmemC v4 (by decide) (by decide) h4
      by_cases h5 : v5 ∈ B'
      · by_cases h6 : v6 ∈ B'
        · -- Branch `J2_7a`: `B' ⊇ {2, 5, 6}`, `C' ⊇ {3, 4}`
          refine run2 dualCertR5J2_7a checkDualCertR5J2_7a rfl rfl
            [2, 5, 6, 7, 8] [3, 4, 7, 8, 9] [3, 4] [2, 5, 6] rfl ?_ ?_
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h
            · exact hval_not_mem (hCnotB v3 h3C) x hx h
            · exact hval_not_mem (hCnotB v4 h4C) x hx h
          · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h
            · exact hval_not_mem h2notC x hx h
            · exact hval_not_mem (hBnotC v5 h5) x hx h
            · exact hval_not_mem (hBnotC v6 h6) x hx h
        · -- Branch `J2_7b`: `B' ⊇ {2, 5}`, `C' ⊇ {3, 4, 6}`
          have h6C : v6 ∈ C' := hmemC v6 (by decide) (by decide) h6
          refine run2 dualCertR5J2_7b checkDualCertR5J2_7b rfl rfl
            [2, 5, 7, 8, 9] [3, 4, 6, 7, 8] [3, 4, 6] [2, 5] rfl ?_ ?_
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h
            · exact hval_not_mem (hCnotB v3 h3C) x hx h
            · exact hval_not_mem (hCnotB v4 h4C) x hx h
            · exact hval_not_mem (hCnotB v6 h6C) x hx h
          · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h
            · exact hval_not_mem h2notC x hx h
            · exact hval_not_mem (hBnotC v5 h5) x hx h
      · -- Branch `J2_8`: `2 ∈ B'`, `C' ⊇ {3, 4, 5}`
        have h5C : v5 ∈ C' := hmemC v5 (by decide) (by decide) h5
        refine run2 dualCertR5J2_8 checkDualCertR5J2_8 rfl rfl
          [2, 6, 7, 8, 9] [3, 4, 5, 6, 7] [3, 4, 5] [2] rfl ?_ ?_
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h
          · exact hval_not_mem (hCnotB v3 h3C) x hx h
          · exact hval_not_mem (hCnotB v4 h4C) x hx h
          · exact hval_not_mem (hCnotB v5 h5C) x hx h
        · intro x hx hmem; simp only [List.mem_singleton] at hmem
          exact hval_not_mem h2notC x hx hmem

/-! ## 2. Unconditional `D(5) = 2,366` and Erdős #1020 (`1 ≤ r ≤ 5, s = 2`) for ALL `n` -/

/-- **Unconditional `D(5) = 2,366` (`DiagHolds 5`):**
Every `5`-uniform `NoThreeMatching` family on `Fin 16` (shifted or unshifted) has at most
`2,366 = C(16, 5) - C(14, 5)` edges — proved with ZERO RUP/SAT hypotheses. -/
theorem diagHolds_5_unconditional : DiagHolds 5 := by
  intro G hU hN
  have h2366 : Nat.choose (3 * 5 + 1) 5 - Nat.choose (3 * 5 - 1) 5 = 2366 := by decide
  rw [h2366]
  rcases exists_shifted_same_card G hU hN with ⟨F, hSh, hUF, hNF, hcard⟩
  rw [← hcard]
  by_cases hJ2 : HasDisjointAvoiders 2 F
  · by_cases hJ3 : HasDisjointAvoiders 3 F
    · have hlt := as6_j_ge_r_sub_2_lt_starTwo (r := 5) (by decide) F hSh hUF hNF hJ3
      rw [starTwoFamily_card (by decide)] at hlt
      have hstar : Nat.choose (3 * 5 + 1) 5 - Nat.choose (3 * 5 + 1 - 2) 5 = 2366 := by decide
      rw [hstar] at hlt
      omega
    · have hle := card_le_2365_of_j2_r5 F hSh hUF hNF hJ2 hJ3
      omega
  · let p : Fin 16 := ⟨0, by decide⟩
    let q : Fin 16 := ⟨1, by decide⟩
    have hpq : p ≠ q := by decide
    have hK := theorem_K_unshifted (r := 5) (by decide) F hUF hNF p q hpq (by
      intro E₁ hE₁ E₂ hE₂ hp1 hq1 hp2 hq2 hd
      apply hJ2
      refine ⟨E₁, hE₁, E₂, hE₂, hd, ?_, ?_⟩
      · intro x hx
        have h0 : x.val ≠ 0 := fun h => hp1 ((Fin.ext (show x.val = p.val from h)) ▸ hx)
        have h1 : x.val ≠ 1 := fun h => hq1 ((Fin.ext (show x.val = q.val from h)) ▸ hx)
        omega
      · intro x hx
        have h0 : x.val ≠ 0 := fun h => hp2 ((Fin.ext (show x.val = p.val from h)) ▸ hx)
        have h1 : x.val ≠ 1 := fun h => hq2 ((Fin.ext (show x.val = q.val from h)) ▸ hx)
        omega)
    rw [starTwoFamily_card (by decide)] at hK
    have hstar : Nat.choose (3 * 5 + 1) 5 - Nat.choose (3 * 5 + 1 - 2) 5 = 2366 := by decide
    rw [hstar] at hK
    exact hK

/-- **Unconditional `(16, 5)` Exact Bound:** on `Fin 16`, the maximum `5`-uniform
`NoThreeMatching` family has exact size `2,366 = C(16, 5) - C(14, 5)`. -/
theorem erdos_1020_r5_s2_n16_unconditional :
    (∀ F : Finset (Finset (Fin 16)), IsUniform 5 F → NoThreeMatching F → F.card ≤ 2366) ∧
    (∃ F : Finset (Finset (Fin 16)), IsUniform 5 F ∧ NoThreeMatching F ∧ F.card = 2366) := by
  refine ⟨fun F hU hN => ?_, exists_lower_bound_16_5⟩
  have h := diagHolds_5_unconditional F hU hN
  have hc : Nat.choose (3 * 5 + 1) 5 - Nat.choose (3 * 5 - 1) 5 = 2366 := by decide
  omega

/-- **Unconditional Headline Erdős #1020 `(r = 5, s = 2)` Theorem for ALL `n ≥ 14`:**
the exact maximum of `|F|` over all `5`-uniform `NoThreeMatching` families on `Fin n` (`n ≥ 14`)
is `max 2002 (C(n, 5) - C(n - 2, 5))` (attained by `K_{14}^{(5)}` at `n = 14, 15` and by
`starTwoFamily n 5` for every `n ≥ 16`). -/
theorem erdos_1020_r5_s2_all_n_unconditional {n : ℕ} (hn : 14 ≤ n) :
    (∀ F : Finset (Finset (Fin n)), IsUniform 5 F → NoThreeMatching F →
      F.card ≤ max 2002 (Nat.choose n 5 - Nat.choose (n - 2) 5)) ∧
    (∃ F : Finset (Finset (Fin n)), IsUniform 5 F ∧ NoThreeMatching F ∧
      F.card = max 2002 (Nat.choose n 5 - Nat.choose (n - 2) 5)) := by
  have hc2002 : Nat.choose (3 * 5 - 1) 5 = 2002 := by decide
  refine ⟨fun F hU hN => ?_, ?_⟩
  · have hbound := diagonal_implies_all_n (K := 5) ?_ 5 (by omega) (by omega) n (by omega) F hU hN
    · rwa [hc2002] at hbound
    · intro j hj1 hj5
      interval_cases j
      · exact diagHolds_1
      · exact diagHolds_2
      · exact diagHolds_3
      · exact diagHolds_4_unconditional
      · exact diagHolds_5_unconditional
  · rcases exists_extremal_lower_bound (r := 5) (n := n) (by omega) (by omega) with ⟨F, h1, h2, h3⟩
    exact ⟨F, h1, h2, hc2002 ▸ h3⟩

/-- **Unconditional `n ≥ 16` Exact Theorem (`r = 5, s = 2`):**
for every `n ≥ 16`, `max |F| = C(n, 5) - C(n - 2, 5)`. -/
theorem erdos_1020_r5_s2_ge_16_unconditional {n : ℕ} (hn : 16 ≤ n) :
    (∀ F : Finset (Finset (Fin n)), IsUniform 5 F → NoThreeMatching F →
      F.card ≤ Nat.choose n 5 - Nat.choose (n - 2) 5) ∧
    (∃ F : Finset (Finset (Fin n)), IsUniform 5 F ∧ NoThreeMatching F ∧
      F.card = Nat.choose n 5 - Nat.choose (n - 2) 5) := by
  have hmain := erdos_1020_r5_s2_all_n_unconditional (n := n) (by omega)
  have hmax : max 2002 (Nat.choose n 5 - Nat.choose (n - 2) 5) =
      Nat.choose n 5 - Nat.choose (n - 2) 5 := by
    have hle := choose_clique_le_starTwo (r := 5) (n := n) (by omega) (by omega)
    have hc : Nat.choose (3 * 5 - 1) 5 = 2002 := by decide
    rw [hc] at hle
    exact max_eq_right hle
  rwa [hmax] at hmain

/-- **Unconditional Erdős Matching Conjecture (`s = 2`) for ALL `1 ≤ r ≤ 5` and ALL `n ≥ 3r - 1`:** -/
theorem erdos_1020_s2_r_le_5_all_n_unconditional {r n : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (hn : 3 * r - 1 ≤ n)
    (F : Finset (Finset (Fin n))) (hU : IsUniform r F) (hN : NoThreeMatching F) :
    F.card ≤ max (Nat.choose (3 * r - 1) r) (Nat.choose n r - Nat.choose (n - 2) r) := by
  refine diagonal_implies_all_n (K := 5) ?_ r hr1 hr5 n hn F hU hN
  intro j hj1 hj5
  interval_cases j
  · exact diagHolds_1
  · exact diagHolds_2
  · exact diagHolds_3
  · exact diagHolds_4_unconditional
  · exact diagHolds_5_unconditional

/-! ## 3. Unconditional Shifted & Full Unshifted Extremal Uniqueness (`r = 5`, ALL `n ≥ 16`) -/

/-- Branch A (`τ(F) ≤ 3`, analytical `StrictCoverThree`) + Branch B (`{3,4,5,6,7} ∈ F`,
`dualCertR5J1B`): any left-shifted `5`-uniform `NoThreeMatching` family on `Fin 16` with
`¬ HasDisjointAvoiders 2 F` and at least one `{0, 1}`-avoider satisfies `F.card < 2366`. -/
theorem card_lt_2366_of_j_le_1_avoider_r5 (F : Finset (Finset (Fin 16)))
    (hSh : IsShifted F) (hU : IsUniform 5 F) (hN : NoThreeMatching F)
    (hNotJ2 : ¬ HasDisjointAvoiders 2 F)
    (hnonstar : ∃ E ∈ F, ∀ x ∈ E, 2 ≤ x.val) :
    F.card < 2366 := by
  let S37 : Finset (Fin 16) :=
    {⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
  by_cases h37 : S37 ∈ F
  · -- Branch B (`{3, 4, 5, 6, 7} ∈ F`): discharged by `dualCertR5J1B` (`F.card ≤ 2365 < 2366`)!
    have hle : F.card ≤ 2365 := by
      refine card_le_of_scaledBoardCert (r := 5) (T := 2365) dualCertR5J1B checkDualCertR5J1B
        F hSh hU hN (fun _ => hNotJ2) ?_ ?_
      · intro fo hfo s hs hle_c
        have hfo_eq : dualCertR5J1B.forcedOnes = [[3, 4, 5, 6, 7]] := rfl
        rw [hfo_eq, List.mem_singleton] at hfo; subst hfo
        refine mem_of_forcedOne_gale hSh hU h37 (by decide) ?_ hs hle_c
        intro m
        by_cases hm : m < 16
        · have hfin : ∀ k : Fin 16,
              prefixCount S37 k.val ≤ ([3, 4, 5, 6, 7].filter (fun x => decide (x < k.val))).length := by
            decide
          exact hfin ⟨m, hm⟩
        · have hfilt : [3, 4, 5, 6, 7].filter (fun x => decide (x < m)) = [3, 4, 5, 6, 7] :=
            List.filter_eq_self.2 (fun y hy => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rw [decide_eq_true_eq]; rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega)
          rw [hfilt]
          have hS37c : S37.card = 5 := by decide
          calc prefixCount S37 m ≤ S37.card := Finset.card_filter_le _ _
            _ = 5 := hS37c
            _ = ([3, 4, 5, 6, 7] : List ℕ).length := rfl
      · intro fz hfz
        have hfz_eq : dualCertR5J1B.forcedZeros = [] := rfl
        rw [hfz_eq] at hfz; cases hfz
    omega
  · -- Branch A (`{3, 4, 5, 6, 7} ∉ F` ⇒ every edge meets `{0, 1, 2}`): `StrictCoverThree`!
    have hcover : ∀ E ∈ F, ∃ x ∈ E, x.val < 3 := by
      intro E hEF
      by_contra hno
      push Not at hno
      apply h37
      have hdown := (isShifted_iff_gale_downward F).1 hSh
      apply hdown S37 E hEF
      rw [galeLe_iff_prefixCount]
      refine ⟨by rw [show S37.card = 5 by decide, hU E hEF], fun m => ?_⟩
      have hS37_eq : S37 = (Finset.univ : Finset (Fin 16)).filter (fun y => 3 ≤ y.val ∧ y.val < 8) := by
        decide
      rw [hS37_eq]
      unfold prefixCount
      by_cases hm3 : m ≤ 3
      · have hempty : E.filter (fun x => x.val < m) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx; have := hno x hx; omega
        rw [hempty, Finset.card_empty]; exact Nat.zero_le _
      · by_cases hm8 : m ≤ 8
        · have hsubE : E.filter (fun x => x.val < m) ⊆
              (Finset.univ : Finset (Fin 16)).filter (fun y => 3 ≤ y.val ∧ y.val < m) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact ⟨hno x hx.1, hx.2⟩
          have heq_f : ((Finset.univ : Finset (Fin 16)).filter (fun y => 3 ≤ y.val ∧ y.val < 8)).filter
              (fun y => y.val < m) =
              (Finset.univ : Finset (Fin 16)).filter (fun y => 3 ≤ y.val ∧ y.val < m) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [heq_f]; exact Finset.card_le_card hsubE
        · have heq_f : ((Finset.univ : Finset (Fin 16)).filter (fun y => 3 ≤ y.val ∧ y.val < 8)).filter
              (fun y => y.val < m) =
              (Finset.univ : Finset (Fin 16)).filter (fun y => 3 ≤ y.val ∧ y.val < 8) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [heq_f, ← hS37_eq, show S37.card = 5 by decide]
          calc (E.filter (fun x => x.val < m)).card ≤ E.card := Finset.card_filter_le _ _
            _ = 5 := hU E hEF
    have hlt := card_lt_starTwo_of_cover_three (r := 5) (by decide) F hSh hU hN hcover hnonstar
    rw [starTwoFamily_card (by decide)] at hlt
    have hstar : Nat.choose (3 * 5 + 1) 5 - Nat.choose (3 * 5 + 1 - 2) 5 = 2366 := by decide
    rwa [hstar] at hlt

/-- **Unconditional Shifted Extremal Uniqueness on `(16, 5)`:**
`starTwoFamily 16 5` is the unique left-shifted `5`-uniform `NoThreeMatching` family on `Fin 16`
of size `2,366`. -/
theorem uniqueness_shifted_starTwo_16_5_unconditional (F : Finset (Finset (Fin 16)))
    (hSh : IsShifted F) (hU : IsUniform 5 F) (hN : NoThreeMatching F) :
    F.card = 2366 ↔ F = starTwoFamily 16 5 := by
  have hstar_card : (starTwoFamily 16 5).card = 2366 := by
    rw [starTwoFamily_card (by decide)]
    decide
  constructor
  · intro hcard
    by_cases hsub : F ⊆ starTwoFamily 16 5
    · exact Finset.eq_of_subset_of_card_le hsub (by omega)
    · exfalso
      rw [Finset.subset_iff] at hsub
      push Not at hsub
      rcases hsub with ⟨A, hAF, hAnot⟩
      have havoid : ∀ x ∈ A, 2 ≤ x.val := by
        intro x hx
        by_contra hlt
        apply hAnot
        simp only [starTwoFamily, Finset.mem_filter, Finset.mem_powersetCard_univ]
        exact ⟨hU A hAF, x, hx, by omega⟩
      by_cases hJ2 : HasDisjointAvoiders 2 F
      · by_cases hJ3 : HasDisjointAvoiders 3 F
        · have hlt := as6_j_ge_r_sub_2_lt_starTwo (r := 5) (by decide) F hSh hU hN hJ3
          rw [starTwoFamily_card (by decide)] at hlt
          have hstar : Nat.choose (3 * 5 + 1) 5 - Nat.choose (3 * 5 + 1 - 2) 5 = 2366 := by decide
          omega
        · have hle := card_le_2365_of_j2_r5 F hSh hU hN hJ2 hJ3
          omega
      · have hlt := card_lt_2366_of_j_le_1_avoider_r5 F hSh hU hN hJ2 ⟨A, hAF, havoid⟩
        omega
  · rintro rfl
    exact hstar_card

/-- **Unconditional Full Unshifted Extremal Uniqueness on `(16, 5)`:**
among ALL arbitrary (unshifted) `5`-uniform `NoThreeMatching` families on `Fin 16`,
`F.card = 2366 ↔ IsStarTwo 16 5 F`. -/
theorem uniqueness_unshifted_starTwo_16_5_unconditional (F : Finset (Finset (Fin 16)))
    (hU : IsUniform 5 F) (hN : NoThreeMatching F) :
    F.card = 2366 ↔ IsStarTwo 16 5 F := by
  have hc : Nat.choose 16 5 - Nat.choose (16 - 2) 5 = 2366 := by decide
  rw [← hc]
  refine isStarTwo_of_shifted_unique (n := 16) (r := 5) (by decide) (by decide) ?_ F hU hN
  intro G hSh hUG hNG hGc
  exact (uniqueness_shifted_starTwo_16_5_unconditional G hSh hUG hNG).1 (hc ▸ hGc)

/-- **Unconditional Full Unshifted Extremal Uniqueness for `r = 5` Across ALL `n ≥ 16`:**
for every ground set `n ≥ 16` and every arbitrary (unshifted) `5`-uniform `NoThreeMatching`
family `F` on `Fin n`, `F.card = C(n, 5) - C(n - 2, 5) ↔ IsStarTwo n 5 F` — with ZERO
RUP/SAT hypotheses. -/
theorem uniqueness_unshifted_starTwo_ge_16_5_unconditional {n : ℕ} (hn : 16 ≤ n)
    (F : Finset (Finset (Fin n))) (hU : IsUniform 5 F) (hN : NoThreeMatching F) :
    F.card = Nat.choose n 5 - Nat.choose (n - 2) 5 ↔ IsStarTwo n 5 F := by
  refine unshifted_unique_ge_diag_of_base (r := 5) (by decide) ?_ ?_ hn F hU hN
  · intro j hj1 hj5
    interval_cases j
    · exact diagHolds_1
    · exact diagHolds_2
    · exact diagHolds_3
    · exact diagHolds_4_unconditional
    · exact diagHolds_5_unconditional
  · intro G hSh hUG hNG hGc
    have hc : Nat.choose (3 * 5 + 1) 5 - Nat.choose (3 * 5 - 1) 5 = 2366 := by decide
    exact (uniqueness_shifted_starTwo_16_5_unconditional G hSh hUG hNG).1 (hc ▸ hGc)

/-! ## 4. Unconditional `SATCert5` Unsatisfiability Bridges -/

/-- Unconditional pure-kernel unsatisfiability of `shiftedEMC4_CNF`. -/
theorem unsat_shiftedEMC4_CNF_unconditional : Unsat shiftedEMC4_CNF :=
  diag4_iff_unsat_shiftedEMC4_CNF.2 diagHolds_4_unconditional

/-- Unconditional pure-kernel unsatisfiability of `shiftedEMC5_CNF`. -/
theorem unsat_shiftedEMC5_CNF_unconditional : Unsat shiftedEMC5_CNF :=
  diag5_iff_unsat_shiftedEMC5_CNF.2 diagHolds_5_unconditional

/-- Unconditional pure-kernel unsatisfiability of `shiftedEMC5_unique_CNF`. -/
theorem unsat_shiftedEMC5_unique_CNF_unconditional : Unsat shiftedEMC5_unique_CNF := by
  intro σ hsat
  unfold shiftedEMC5_unique_CNF at hsat
  rw [satisfies_append_iff] at hsat
  rcases hsat with ⟨hbase, hnonstar⟩
  rcases exists_shifted_family_of_satisfies_cnf hbase with ⟨hSh, hU, hN, hcard⟩
  have hle : (decodedFamily 16 5 σ).card ≤ 2366 :=
    erdos_1020_r5_s2_n16_unconditional.1 _ hU hN
  have heq_star : decodedFamily 16 5 σ = starTwoFamily 16 5 :=
    (uniqueness_shifted_starTwo_16_5_unconditional _ hSh hU hN).1 (by omega)
  rcases hnonstar (nonStarClause 16 5) (List.mem_singleton.2 rfl) with ⟨l, hl, hev⟩
  unfold nonStarClause at hl
  rw [List.mem_map] at hl
  rcases hl with ⟨s, hs_flt, rfl⟩
  rw [List.mem_filter] at hs_flt
  have hs_in : s.toFinset ∈ decodedFamily 16 5 σ :=
    (mem_decodedFamily_of_mem_chooseLists hs_flt.1).2 (by simpa [evalLit] using hev)
  rw [heq_star] at hs_in
  simp only [starTwoFamily, Finset.mem_filter, Finset.mem_powersetCard_univ] at hs_in
  rcases hs_in.2 with ⟨x, hx, hxlt⟩
  have hxge : 2 ≤ x.val :=
    of_decide_eq_true (List.all_eq_true.1 hs_flt.2 x (List.mem_toFinset.1 hx))
  omega

/-- Unconditional pure-kernel unsatisfiability of `shiftedEMC5_forceAvoider_CNF`. -/
theorem unsat_shiftedEMC5_forceAvoider_CNF_unconditional : Unsat shiftedEMC5_forceAvoider_CNF :=
  unsat_shiftedEMC5_unique_iff_forceAvoider.1 unsat_shiftedEMC5_unique_CNF_unconditional

end ErdosMatching5.UnconditionalR5
