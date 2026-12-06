/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosMatching5.SATCert5

import Mathlib.Tactic

/-!
# Full Unshifted Extremal Uniqueness via Kneser-Graph Shift Lifting & Link Propagation

Closes Open Question 3 of Draft 1 by lifting left-shifted uniqueness of `starTwoFamily` to
**full unshifted extremal uniqueness** across all arbitrary `r`-uniform `NoThreeMatching`
hypergraphs (up to vertex permutation, i.e. the `C(n, 2)` isomorphic `2`-stars `starTwoOn n r p q`):

1. **Kneser Graph `KG(m, k)` 2-Coloring Connectivity (`kneser_two_color_const`):**
   Elementary proof of Łuczak–Mieczkowska (2014, Fact 4): for any `U` with `2 * k + 1 ≤ U.card`,
   any predicate on `U.powersetCard k` constant across disjoint pairs is globally constant.
2. **Single-Shift Cover Uniqueness Lifting (`isStarTwo_of_shift_eq_starTwoOn`):**
   Corrected `s = 2` proof of Łuczak–Mieczkowska (2014, Lemma 5(i)) restricting the 2-coloring
   to `U = univ \ {i, j, q}` (size `n - 3 ≥ 2(r - 1) + 1`, valid for all `r ≥ 2, n ≥ 3r`):
   if `shift i j F` is a `2`-star, then `F` itself is a `2`-star.
3. **All-Shifts Lifting & Inductive Propagation (`isStarTwo_of_shifted_unique`,
   `unshifted_unique_ge_diag_of_base`):**
   Strong induction on `familyWeight` lifts shifted uniqueness on `(n, r)` (`n ≥ 3r`) to full
   unshifted uniqueness; Frankl link decomposition propagates shifted (and hence unshifted)
   uniqueness from the single pivotal diagonal `(3r + 1, r)` to EVERY `n ≥ 3r + 1` without
   requiring uniqueness at `r - 1`.
4. **Unconditional Unshifted Uniqueness for `r = 2` (`n ≥ 7`) and `r = 3` (`n ≥ 10`):**
   Derived via general `BoardDualCert` complementary slackness (`boardDualCert_tight_of_eq`)
   from `dualCertR2` and `dualCertR3`.
5. **Headline Unshifted Uniqueness for `r = 5` on `Fin 16` (`120` extremal `2`-stars) and ALL
   `n ≥ 16` (`uniqueness_unshifted_starTwo_16_5_of_rup`,
   `uniqueness_unshifted_starTwo_ge_16_5_of_rup`).**
-/

@[expose] public section

namespace ErdosMatching5

/-! ## 1. Kneser Graph `KG(m, k)` Connectivity (Łuczak–Mieczkowska 2014, Fact 4) -/

/-- One-swap invariance in `KG(m, k)`: if `A, B ∈ U.powersetCard k` differ in one element
(`(A \ B).card = 1`) and `2 * k + 1 ≤ U.card`, they share a common disjoint `k`-subset in `U`,
so any disjoint-pair-invariant predicate `P` agrees on `A` and `B`. -/
theorem kneser_eq_of_card_sdiff_eq_one {α : Type*} [DecidableEq α]
    {U : Finset α} {k : ℕ} (hU : 2 * k + 1 ≤ U.card)
    {P : Finset α → Prop}
    (hP : ∀ X ∈ U.powersetCard k, ∀ Y ∈ U.powersetCard k, Disjoint X Y → (P X ↔ P Y))
    {A B : Finset α} (hA : A ∈ U.powersetCard k) (hB : B ∈ U.powersetCard k)
    (hsdiff : (A \ B).card = 1) :
    P A ↔ P B := by
  rcases Finset.mem_powersetCard.1 hA with ⟨hAU, hAc⟩
  rcases Finset.mem_powersetCard.1 hB with ⟨hBU, hBc⟩
  have hAB_sub : A ∪ B ⊆ U := Finset.union_subset hAU hBU
  have hAB_card : (A ∪ B).card = k + 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_right (s₁ := A) (s₂ := B))
    have h2 : (A ∪ B) \ B = A \ B := by ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [h2, hsdiff, hBc] at h1
    omega
  have hrem_card : k ≤ (U \ (A ∪ B)).card := by
    rw [Finset.card_sdiff_of_subset hAB_sub, hAB_card]
    omega
  rcases Finset.exists_subset_card_eq hrem_card with ⟨C, hCU, hCc⟩
  have hC_mem : C ∈ U.powersetCard k :=
    Finset.mem_powersetCard.2 ⟨hCU.trans Finset.sdiff_subset, hCc⟩
  have hdAC : Disjoint A C := Finset.disjoint_left.2 fun x hxA hxC =>
    (Finset.mem_sdiff.1 (hCU hxC)).2 (Finset.mem_union_left B hxA)
  have hdBC : Disjoint B C := Finset.disjoint_left.2 fun x hxB hxC =>
    (Finset.mem_sdiff.1 (hCU hxC)).2 (Finset.mem_union_right A hxB)
  exact (hP A hA C hC_mem hdAC).trans (hP B hB C hC_mem hdBC).symm

/-- **Kneser Graph 2-Coloring Lemma (Łuczak–Mieczkowska 2014, Fact 4):**
Whenever `2 * k + 1 ≤ U.card`, any predicate `P` on `U.powersetCard k` that agrees on every
pair of disjoint `k`-subsets is constant across all of `U.powersetCard k`. -/
theorem kneser_two_color_const {α : Type*} [DecidableEq α]
    {U : Finset α} {k : ℕ} (hU : 2 * k + 1 ≤ U.card)
    {P : Finset α → Prop}
    (hP : ∀ X ∈ U.powersetCard k, ∀ Y ∈ U.powersetCard k, Disjoint X Y → (P X ↔ P Y))
    {A B : Finset α} (hA : A ∈ U.powersetCard k) (hB : B ∈ U.powersetCard k) :
    P A ↔ P B := by
  suffices h : ∀ d : ℕ, ∀ X ∈ U.powersetCard k, ∀ Y ∈ U.powersetCard k,
      (X \ Y).card = d → (P X ↔ P Y) by
    exact h (A \ B).card A hA B hB rfl
  intro d
  induction d with
  | zero =>
    intro X hX Y hY h0
    have hsub : X ⊆ Y := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h0)
    have hXc := (Finset.mem_powersetCard.1 hX).2
    have hYc := (Finset.mem_powersetCard.1 hY).2
    have heq : X = Y := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq]
  | succ d ih =>
    intro X hX Y hY hd
    rcases Finset.mem_powersetCard.1 hX with ⟨hXU, hXc⟩
    rcases Finset.mem_powersetCard.1 hY with ⟨hYU, hYc⟩
    have hXY_ne : (X \ Y).Nonempty := Finset.card_pos.1 (by omega)
    have hYX_card : (Y \ X).card = d + 1 := by
      have h1 := Finset.card_sdiff_add_card_inter X Y
      have h2 := Finset.card_sdiff_add_card_inter Y X
      rw [Finset.inter_comm] at h2
      omega
    have hYX_ne : (Y \ X).Nonempty := Finset.card_pos.1 (by omega)
    rcases hXY_ne with ⟨a, ha⟩
    rcases hYX_ne with ⟨b, hb⟩
    rcases Finset.mem_sdiff.1 ha with ⟨haX, haY⟩
    rcases Finset.mem_sdiff.1 hb with ⟨hbY, hbX⟩
    let X' : Finset α := insert b (X.erase a)
    have hb_not_er : b ∉ X.erase a := fun h => hbX (Finset.mem_of_mem_erase h)
    have hX'_sub : X' ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact hYU hbY
      · exact hXU (Finset.mem_of_mem_erase hx')
    have hX'_card : X'.card = k := by
      rw [Finset.card_insert_of_notMem hb_not_er, Finset.card_erase_of_mem haX, hXc]
      have hkpos : 1 ≤ k := by
        have := Finset.card_pos.2 ⟨a, haX⟩
        omega
      omega
    have hX'_mem : X' ∈ U.powersetCard k := Finset.mem_powersetCard.2 ⟨hX'_sub, hX'_card⟩
    have hsdiff1 : X \ X' = {a} := by
      ext x
      simp only [X', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨hxX, hnot⟩
        by_contra hxa
        exact hnot (Or.inr ⟨hxa, hxX⟩)
      · rintro rfl
        refine ⟨haX, ?_⟩
        rintro (hab | ⟨hne, _⟩)
        · exact hbX (hab ▸ haX)
        · exact hne rfl
    have hstep1 : P X ↔ P X' :=
      kneser_eq_of_card_sdiff_eq_one hU hP hX hX'_mem (by rw [hsdiff1, Finset.card_singleton])
    have hsdiff2 : X' \ Y = (X \ Y).erase a := by
      ext x
      simp only [X', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨(rfl | ⟨hxa, hxX⟩), hxY⟩
        · exact absurd hbY hxY
        · exact ⟨hxa, hxX, hxY⟩
      · rintro ⟨hxa, hxX, hxY⟩
        exact ⟨Or.inr ⟨hxa, hxX⟩, hxY⟩
    have hcard2 : (X' \ Y).card = d := by
      rw [hsdiff2, Finset.card_erase_of_mem ha, hd]
      omega
    exact hstep1.trans (ih X' hX'_mem Y hY hcard2)

/-! ## 2. Arbitrary `2`-Stars `starTwoOn` & `IsStarTwo` -/

/-- Complete `2`-star centered at `{p, q}`: all `r`-subsets of `Fin n` intersecting `{p, q}`. -/
def starTwoOn (n r : ℕ) (p q : Fin n) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun E => p ∈ E ∨ q ∈ E)

/-- Predicate stating that `F` is one of the complete `2`-stars on `Fin n`. -/
def IsStarTwo (n r : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∃ p q : Fin n, p ≠ q ∧ F = starTwoOn n r p q

theorem starTwoOn_comm (n r : ℕ) (p q : Fin n) :
    starTwoOn n r p q = starTwoOn n r q p := by
  ext E
  simp [starTwoOn, or_comm]

theorem starTwoOn_zero_one_eq_starTwoFamily {n r : ℕ} (hn : 2 ≤ n) :
    starTwoOn n r ⟨0, by omega⟩ ⟨1, by omega⟩ = starTwoFamily n r := by
  ext E
  rw [mem_starTwoFamily_iff hn]
  simp [starTwoOn]

theorem starTwoOn_isUniform (n r : ℕ) (p q : Fin n) : IsUniform r (starTwoOn n r p q) := by
  intro E hE
  simp only [starTwoOn, Finset.mem_filter, Finset.mem_powersetCard_univ] at hE
  exact hE.1

theorem starTwoOn_noThreeMatching (n r : ℕ) (p q : Fin n) :
    NoThreeMatching (starTwoOn n r p q) := by
  rintro ⟨A, hA, B, hB, C, hC, hdAB, hdAC, hdBC⟩
  simp only [starTwoOn, Finset.mem_filter] at hA hB hC
  rcases hA.2 with hpA | hqA <;> rcases hB.2 with hpB | hqB <;> rcases hC.2 with hpC | hqC
  · exact Finset.disjoint_left.1 hdAB hpA hpB
  · exact Finset.disjoint_left.1 hdAB hpA hpB
  · exact Finset.disjoint_left.1 hdAC hpA hpC
  · exact Finset.disjoint_left.1 hdBC hqB hqC
  · exact Finset.disjoint_left.1 hdBC hpB hpC
  · exact Finset.disjoint_left.1 hdAC hqA hqC
  · exact Finset.disjoint_left.1 hdAB hqA hqB
  · exact Finset.disjoint_left.1 hdAB hqA hqB

theorem starTwoOn_card {n r : ℕ} {p q : Fin n} (hpq : p ≠ q) :
    (starTwoOn n r p q).card = Nat.choose n r - Nat.choose (n - 2) r := by
  let S := (Finset.univ : Finset (Fin n)).powersetCard r
  have hpart := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun E : Finset (Fin n) => p ∈ E ∨ q ∈ E)
  have hneg : S.filter (fun E => ¬ (p ∈ E ∨ q ∈ E)) =
      ((Finset.univ : Finset (Fin n)) \ {p, q}).powersetCard r := by
    ext E
    simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff, not_or]
    constructor
    · rintro ⟨⟨_, hc⟩, hpE, hqE⟩
      refine ⟨⟨Finset.subset_univ E, Finset.disjoint_right.2 ?_⟩, hc⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rintro ⟨⟨_, hd⟩, hc⟩
      exact ⟨⟨Finset.subset_univ E, hc⟩,
        Finset.disjoint_right.1 hd (Finset.mem_insert_self p {q}),
        Finset.disjoint_right.1 hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))⟩
  have hS : S.card = Nat.choose n r := by simp [S, Finset.card_powersetCard]
  have hpq_card : ({p, q} : Finset (Fin n)).card = 2 := Finset.card_pair hpq
  have hrem : (((Finset.univ : Finset (Fin n)) \ {p, q}).powersetCard r).card =
      Nat.choose (n - 2) r := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hpq_card]
  rw [hneg, hrem, hS] at hpart
  change (S.filter (fun E => p ∈ E ∨ q ∈ E)).card = _
  omega

/-- Distinct unordered center pairs `{p, q}` define distinct `2`-stars whenever `1 ≤ r` and
`r + 2 ≤ n` (in particular yielding `C(n, 2)` distinct extremal `2`-stars, `120` at `n = 16`). -/
theorem starTwoOn_eq_iff {n r : ℕ} (hr : 1 ≤ r) (hn : r + 2 ≤ n)
    {p q p' q' : Fin n} (hpq : p ≠ q) (hpq' : p' ≠ q') :
    starTwoOn n r p q = starTwoOn n r p' q' ↔ ({p, q} : Finset (Fin n)) = {p', q'} := by
  constructor
  · intro heq
    suffices hsub : ∀ u v a b : Fin n, u ≠ v → a ≠ b →
        starTwoOn n r u v = starTwoOn n r a b → ({u, v} : Finset (Fin n)) ⊆ {a, b} by
      exact Finset.Subset.antisymm (hsub p q p' q' hpq hpq' heq)
        (hsub p' q' p q hpq' hpq heq.symm)
    intro u v a b huv hab hUV x hx
    by_contra hxab
    have hrem_card : r - 1 ≤ ((Finset.univ : Finset (Fin n)) \ {x, a, b}).card := by
      have hcard3 : ({x, a, b} : Finset (Fin n)).card ≤ 3 := by
        calc ({x, a, b} : Finset (Fin n)).card
            ≤ ({a, b} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
          _ = 3 := by rw [Finset.card_pair hab]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.exists_subset_card_eq hrem_card with ⟨A, hAsub, hAc⟩
    have hxA : x ∉ A := fun h => (Finset.mem_sdiff.1 (hAsub h)).2 (by simp)
    have haA : a ∉ A := fun h => (Finset.mem_sdiff.1 (hAsub h)).2 (by simp)
    have hbA : b ∉ A := fun h => (Finset.mem_sdiff.1 (hAsub h)).2 (by simp)
    have hxne_a : x ≠ a := fun h => hxab (by simp [h])
    have hxne_b : x ≠ b := fun h => hxab (by simp [h])
    let E := insert x A
    have hEc : E.card = r := by rw [Finset.card_insert_of_notMem hxA, hAc]; omega
    have hEin : E ∈ starTwoOn n r u v := by
      simp only [starTwoOn, Finset.mem_filter, Finset.mem_powersetCard_univ]
      refine ⟨hEc, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inr (Finset.mem_insert_self _ _)
    rw [hUV] at hEin
    simp only [starTwoOn, Finset.mem_filter, Finset.mem_insert, E] at hEin
    rcases hEin.2 with (h1 | h1) | (h2 | h2)
    · exact hxne_a h1.symm
    · exact haA h1
    · exact hxne_b h2.symm
    · exact hbA h2
  · intro hpair
    ext E
    simp only [starTwoOn, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    have hmem : ∀ z : Fin n, (z = p ∨ z = q) ↔ (z = p' ∨ z = q') := by
      intro z
      have := Finset.ext_iff.1 hpair z
      simpa using this
    constructor
    · rintro (hpE | hqE)
      · rcases (hmem p).1 (Or.inl rfl) with rfl | rfl
        · exact Or.inl hpE
        · exact Or.inr hpE
      · rcases (hmem q).1 (Or.inr rfl) with rfl | rfl
        · exact Or.inl hqE
        · exact Or.inr hqE
    · rintro (hpE | hqE)
      · rcases (hmem p').2 (Or.inl rfl) with rfl | rfl
        · exact Or.inl hpE
        · exact Or.inr hpE
      · rcases (hmem q').2 (Or.inr rfl) with rfl | rfl
        · exact Or.inl hqE
        · exact Or.inr hqE

/-- The exact number of complete `2`-star families on `Fin n` (`r ≥ 1`, `n ≥ r + 2`) is
`Nat.choose n 2` (`120` at `n = 16`). -/
theorem card_starTwo_families {n r : ℕ} (hr : 1 ≤ r) (hn : r + 2 ≤ n) :
    (((Finset.univ : Finset (Fin n)).powersetCard 2).image
      (fun S => ((Finset.univ : Finset (Fin n)).powersetCard r).filter
        (fun E => (E ∩ S).Nonempty))).card = Nat.choose n 2 := by
  have hcard2 : ((Finset.univ : Finset (Fin n)).powersetCard 2).card = Nat.choose n 2 := by
    simp [Finset.card_powersetCard]
  rw [← hcard2]
  apply Finset.card_image_of_injOn
  intro S₁ hS₁ S₂ hS₂ heq
  rcases Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hS₁).2 with ⟨p, q, hpq, rfl⟩
  rcases Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hS₂).2 with ⟨p', q', hpq', rfl⟩
  have hconv : ∀ a b : Fin n,
      ((Finset.univ : Finset (Fin n)).powersetCard r).filter
        (fun E => (E ∩ {a, b}).Nonempty) = starTwoOn n r a b := by
    intro a b
    ext E
    simp only [starTwoOn, Finset.mem_filter, Finset.Nonempty, Finset.mem_inter,
      Finset.mem_insert, Finset.mem_singleton]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨x, hxE, rfl | rfl⟩
      · exact Or.inl hxE
      · exact Or.inr hxE
    · rintro (ha | hb)
      · exact ⟨a, ha, Or.inl rfl⟩
      · exact ⟨b, hb, Or.inr rfl⟩
  dsimp only at heq
  rw [hconv p q, hconv p' q'] at heq
  exact (starTwoOn_eq_iff hr hn hpq hpq').1 heq

/-! ## 3. Single-Shift Cover Uniqueness Lifting (Łuczak–Mieczkowska 2014, Lemma 5(i), `s = 2`) -/

/-- **Single-Shift Cover Uniqueness Lifting (Corrected Łuczak–Mieczkowska 2014, Lemma 5(i)):**
For any `r ≥ 2`, `n ≥ 3r`, `i ≠ j`, and `r`-uniform `NoThreeMatching` family `F` on `Fin n`,
if `shift i j F = starTwoOn n r p q` (`p ≠ q`), then `F` itself is a complete `2`-star
(centered at `{p, q}` or `({p, q} \ {i}) ∪ {j}`). -/
theorem isStarTwo_of_shift_eq_starTwoOn {n r : ℕ} (hr : 2 ≤ r) (hn : 3 * r ≤ n)
    {i j p q : Fin n} (hij : i ≠ j) (hpq : p ≠ q)
    {F : Finset (Finset (Fin n))} (hU : IsUniform r F) (hN : NoThreeMatching F)
    (hsh : shift i j F = starTwoOn n r p q) :
    IsStarTwo n r F := by
  have hFcard : F.card = (starTwoOn n r p q).card := by
    rw [← hsh, shift_card]
  -- Helper: if `E ∈ F` avoids `{i, j}`, then `shiftMember i j F E = E`, so `E ∈ starTwoOn n r p q`.
  have hmem_of_not_ij : ∀ E ∈ F, i ∉ E → j ∉ E → E ∈ starTwoOn n r p q := by
    intro E hEF hiE hjE
    have hsm : shiftMember i j F E = E := by
      unfold shiftMember shiftSet
      simp [hjE, hEF]
    have hmem : shiftMember i j F E ∈ shift i j F := Finset.mem_image_of_mem _ hEF
    rwa [hsm, hsh] at hmem
  -- Case split on how `{p, q}` intersects `{i, j}`
  by_cases hi_pq : i = p ∨ i = q
  · by_cases hj_pq : j = p ∨ j = q
    · -- Case 3: `{p, q} = {i, j}`
      have hsub : F ⊆ starTwoOn n r p q := by
        intro E hEF
        by_cases hijE : i ∈ E ∨ j ∈ E
        · simp only [starTwoOn, Finset.mem_filter, Finset.mem_powersetCard_univ]
          refine ⟨hU E hEF, ?_⟩
          rcases hijE with hiE | hjE
          · rcases hi_pq with rfl | rfl
            · exact Or.inl hiE
            · exact Or.inr hiE
          · rcases hj_pq with rfl | rfl
            · exact Or.inl hjE
            · exact Or.inr hjE
        · push Not at hijE
          exact hmem_of_not_ij E hEF hijE.1 hijE.2
      exact ⟨p, q, hpq, Finset.eq_of_subset_of_card_le hsub (by omega)⟩
    · -- Case 4 (Main Kneser-graph case): `i ∈ {p, q}` and `j ∉ {p, q}`
      -- WLOG reduce to `p = i` and `q ∉ {i, j}`
      suffices hmain : ∀ c : Fin n, i ≠ c → j ≠ c →
          shift i j F = starTwoOn n r i c → IsStarTwo n r F by
        rcases hi_pq with rfl | rfl
        · exact hmain q hpq (fun h => hj_pq (Or.inr h)) hsh
        · exact hmain p hpq.symm (fun h => hj_pq (Or.inl h)) (hsh.trans (starTwoOn_comm n r p i))
      intro c hic hjc hsh_ic
      have hFcard_ic : F.card = (starTwoOn n r i c).card := by
        rw [← hsh_ic, shift_card]
      have hmem_of_not_ij_ic : ∀ E ∈ F, i ∉ E → j ∉ E → E ∈ starTwoOn n r i c := by
        intro E hEF hiE hjE
        have hsm : shiftMember i j F E = E := by
          unfold shiftMember shiftSet
          simp [hjE, hEF]
        have hmem : shiftMember i j F E ∈ shift i j F := Finset.mem_image_of_mem _ hEF
        rwa [hsm, hsh_ic] at hmem
      let U : Finset (Fin n) := Finset.univ \ {i, j, c}
      have htri_card : ({i, j, c} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, hic]), Finset.card_pair hjc]
      have hU_card : U.card = n - 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          htri_card]
      have hU_ge : 2 * (r - 1) + 1 ≤ U.card := by omega
      -- For every `A ∈ U.powersetCard (r - 1)`, exactly one of `insert i A`, `insert j A` is in `F`.
      have hnot_in_U : ∀ A ∈ U.powersetCard (r - 1), i ∉ A ∧ j ∉ A ∧ c ∉ A := by
        intro A hA
        have hAU := (Finset.mem_powersetCard.1 hA).1
        refine ⟨fun h => (Finset.mem_sdiff.1 (hAU h)).2 (by simp),
                fun h => (Finset.mem_sdiff.1 (hAU h)).2 (by simp),
                fun h => (Finset.mem_sdiff.1 (hAU h)).2 (by simp)⟩
      have hexact_one : ∀ A ∈ U.powersetCard (r - 1),
          (insert i A ∈ F ↔ insert j A ∉ F) := by
        intro A hA
        have hAc := (Finset.mem_powersetCard.1 hA).2
        rcases hnot_in_U A hA with ⟨hiA, hjA, hcA⟩
        have hXi_card : (insert i A).card = r := by
          rw [Finset.card_insert_of_notMem hiA, hAc]; omega
        have hXi_sh : insert i A ∈ shift i j F := by
          rw [hsh_ic]
          simp only [starTwoOn, Finset.mem_filter, Finset.mem_powersetCard_univ]
          exact ⟨hXi_card, Or.inl (Finset.mem_insert_self i A)⟩
        have hXj_not_sh : insert j A ∉ shift i j F := by
          rw [hsh_ic]
          simp only [starTwoOn, Finset.mem_filter, Finset.mem_powersetCard_univ,
            Finset.mem_insert, not_and, not_or]
          intro _
          exact ⟨⟨hij, hiA⟩, ⟨hjc.symm, hcA⟩⟩
        have hswap_ij : swapSet i j (insert i A) = insert j A := by
          have hcomm : swapSet i j (insert i A) = swapSet j i (insert i A) := by
            unfold swapSet
            rw [Equiv.swap_comm]
          rw [hcomm, swapSet_eq_insert_erase (i := j) (j := i) (Finset.mem_insert_self i A)
            (by simp [hij.symm, hjA]), Finset.erase_insert hiA]
        have hshift_ji : shiftSet i j (insert j A) = insert i A := by
          have hj_in : j ∈ insert j A := Finset.mem_insert_self j A
          have hi_not : i ∉ insert j A := by simp [hij, hiA]
          simp [shiftSet, hj_in, hi_not, Finset.erase_insert hjA]
        constructor
        · intro hiF hjF
          apply hXj_not_sh
          have hsm : shiftMember i j F (insert j A) = insert j A := by
            simp [shiftMember, hshift_ji, hiF]
          have hmem := Finset.mem_image_of_mem (shiftMember i j F) hjF
          rwa [hsm] at hmem
        · intro hjnotF
          by_contra hinotF
          have hmem := (mem_shift_not_mem hij hXi_sh hinotF).2.2
          rw [hswap_ij] at hmem
          exact hjnotF hmem
      -- Define predicate `P A := insert i A ∈ F` and show disjoint `A, B` have `P A ↔ P B`
      let P : Finset (Fin n) → Prop := fun A => insert i A ∈ F
      have hP_disj : ∀ A ∈ U.powersetCard (r - 1), ∀ B ∈ U.powersetCard (r - 1),
          Disjoint A B → (P A ↔ P B) := by
        suffices hdir : ∀ A ∈ U.powersetCard (r - 1), ∀ B ∈ U.powersetCard (r - 1),
            Disjoint A B → P A → P B by
          intro A hA B hB hd
          exact ⟨hdir A hA B hB hd, hdir B hB A hA hd.symm⟩
        intro A hA B hB hdAB hPA
        by_contra hnotPB
        have hjB : insert j B ∈ F := by
          have hiff := hexact_one B hB
          by_contra hjnot
          exact hnotPB (hiff.2 hjnot)
        rcases Finset.mem_powersetCard.1 hA with ⟨hAU, hAc⟩
        rcases Finset.mem_powersetCard.1 hB with ⟨hBU, hBc⟩
        rcases hnot_in_U A hA with ⟨hiA, hjA, hcA⟩
        rcases hnot_in_U B hB with ⟨hiB, hjB', hcB⟩
        have hrem_card : r - 1 ≤ (U \ (A ∪ B)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.union_subset hAU hBU),
            Finset.card_union_of_disjoint hdAB, hU_card, hAc, hBc]
          omega
        rcases Finset.exists_subset_card_eq hrem_card with ⟨C, hCU, hCc⟩
        have hC_sub_U : C ⊆ U := hCU.trans Finset.sdiff_subset
        have hC_mem : C ∈ U.powersetCard (r - 1) := Finset.mem_powersetCard.2 ⟨hC_sub_U, hCc⟩
        rcases hnot_in_U C hC_mem with ⟨hiC, hjC, hcC⟩
        have hdAC : Disjoint A C := Finset.disjoint_left.2 fun x hxA hxC =>
          (Finset.mem_sdiff.1 (hCU hxC)).2 (Finset.mem_union_left B hxA)
        have hdBC : Disjoint B C := Finset.disjoint_left.2 fun x hxB hxC =>
          (Finset.mem_sdiff.1 (hCU hxC)).2 (Finset.mem_union_right A hxB)
        have hXc_card : (insert c C).card = r := by
          rw [Finset.card_insert_of_notMem hcC, hCc]; omega
        have hXc_sh : insert c C ∈ shift i j F := by
          rw [hsh_ic]
          simp only [starTwoOn, Finset.mem_filter, Finset.mem_powersetCard_univ]
          exact ⟨hXc_card, Or.inr (Finset.mem_insert_self c C)⟩
        have hXc_F : insert c C ∈ F := by
          by_contra hnot
          have hi_in := (mem_shift_not_mem hij hXc_sh hnot).1
          simp only [Finset.mem_insert] at hi_in
          rcases hi_in with h1 | h2
          · exact hic h1
          · exact hiC h2
        have hd12 : Disjoint (insert i A) (insert j B) := by
          rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
          exact ⟨by simp [hij, hiB], hjA, hdAB⟩
        have hd13 : Disjoint (insert i A) (insert c C) := by
          rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
          exact ⟨by simp [hic, hiC], hcA, hdAC⟩
        have hd23 : Disjoint (insert j B) (insert c C) := by
          rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
          exact ⟨by simp [hjc, hjC], hcB, hdBC⟩
        exact hN ⟨insert i A, hPA, insert j B, hjB, insert c C, hXc_F, hd12, hd13, hd23⟩
      -- Pick a witness `A₀ ∈ U.powersetCard (r - 1)` to determine the constant color
      rcases Finset.exists_subset_card_eq (show r - 1 ≤ U.card by omega) with ⟨A₀, hA₀U, hA₀c⟩
      have hA₀ : A₀ ∈ U.powersetCard (r - 1) := Finset.mem_powersetCard.2 ⟨hA₀U, hA₀c⟩
      by_cases hcolor : P A₀
      · -- Color `true`: `insert i A ∈ F` and `insert j A ∉ F` for all `A ∈ U.powersetCard (r - 1)`
        have hsub : F ⊆ starTwoOn n r i c := by
          intro E hEF
          simp only [starTwoOn, Finset.mem_filter, Finset.mem_powersetCard_univ]
          refine ⟨hU E hEF, ?_⟩
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hiE, hcE⟩
          by_cases hjE : j ∈ E
          · let A := E.erase j
            have hA_sub : A ⊆ U := by
              intro x hx
              rcases Finset.mem_erase.1 hx with ⟨hxj, hxE⟩
              refine Finset.mem_sdiff.2 ⟨Finset.mem_univ x, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hiE (h ▸ hxE), hxj, fun h => hcE (h ▸ hxE)⟩
            have hA_card : A.card = r - 1 := by
              rw [Finset.card_erase_of_mem hjE, hU E hEF]
            have hA_mem : A ∈ U.powersetCard (r - 1) :=
              Finset.mem_powersetCard.2 ⟨hA_sub, hA_card⟩
            have hPA : P A := (kneser_two_color_const hU_ge hP_disj hA₀ hA_mem).1 hcolor
            have hjnot : insert j A ∉ F := (hexact_one A hA_mem).1 hPA
            exact hjnot (by rwa [Finset.insert_erase hjE])
          · have hmem := hmem_of_not_ij_ic E hEF hiE hjE
            simp only [starTwoOn, Finset.mem_filter] at hmem
            rcases hmem.2 with h1 | h2
            · exact hiE h1
            · exact hcE h2
        exact ⟨i, c, hic, Finset.eq_of_subset_of_card_le hsub (by omega)⟩
      · -- Color `false`: `insert j A ∈ F` and `insert i A ∉ F` for all `A ∈ U.powersetCard (r - 1)`
        have hsub : F ⊆ starTwoOn n r j c := by
          intro E hEF
          simp only [starTwoOn, Finset.mem_filter, Finset.mem_powersetCard_univ]
          refine ⟨hU E hEF, ?_⟩
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hjE, hcE⟩
          by_cases hiE : i ∈ E
          · let A := E.erase i
            have hA_sub : A ⊆ U := by
              intro x hx
              rcases Finset.mem_erase.1 hx with ⟨hxi, hxE⟩
              refine Finset.mem_sdiff.2 ⟨Finset.mem_univ x, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hxi, fun h => hjE (h ▸ hxE), fun h => hcE (h ▸ hxE)⟩
            have hA_card : A.card = r - 1 := by
              rw [Finset.card_erase_of_mem hiE, hU E hEF]
            have hA_mem : A ∈ U.powersetCard (r - 1) :=
              Finset.mem_powersetCard.2 ⟨hA_sub, hA_card⟩
            have hnotPA : ¬ P A := fun hPA =>
              hcolor ((kneser_two_color_const hU_ge hP_disj hA₀ hA_mem).2 hPA)
            dsimp only [P] at hnotPA
            exact hnotPA (by rwa [Finset.insert_erase hiE])
          · have hmem := hmem_of_not_ij_ic E hEF hiE hjE
            simp only [starTwoOn, Finset.mem_filter] at hmem
            rcases hmem.2 with h1 | h2
            · exact hiE h1
            · exact hcE h2
        have hcard_eq : (starTwoOn n r j c).card = F.card := by
          rw [hFcard_ic, starTwoOn_card hic, starTwoOn_card hjc]
        exact ⟨j, c, hjc, Finset.eq_of_subset_of_card_le hsub (by omega)⟩
  · push Not at hi_pq
    rcases hi_pq with ⟨hip, hiq⟩
    by_cases hj_pq : j = p ∨ j = q
    · -- Case 2: `j ∈ {p, q}` and `i ∉ {p, q}` is impossible because `shift i j F` is `(i, j)`-shifted!
      exfalso
      have hrem_card : r - 1 ≤ ((Finset.univ : Finset (Fin n)) \ {i, p, q}).card := by
        have h3 : ({i, p, q} : Finset (Fin n)).card ≤ 3 := by
          calc ({i, p, q} : Finset (Fin n)).card
              ≤ ({p, q} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
            _ = 3 := by rw [Finset.card_pair hpq]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      rcases Finset.exists_subset_card_eq hrem_card with ⟨A, hAsub, hAc⟩
      have hiA : i ∉ A := fun h => (Finset.mem_sdiff.1 (hAsub h)).2 (by simp)
      have hpA : p ∉ A := fun h => (Finset.mem_sdiff.1 (hAsub h)).2 (by simp)
      have hqA : q ∉ A := fun h => (Finset.mem_sdiff.1 (hAsub h)).2 (by simp)
      have hjA : j ∉ A := by rcases hj_pq with rfl | rfl <;> assumption
      let X := insert j A
      have hXc : X.card = r := by rw [Finset.card_insert_of_notMem hjA, hAc]; omega
      have hXsh : X ∈ shift i j F := by
        rw [hsh]
        simp only [starTwoOn, Finset.mem_filter, Finset.mem_powersetCard_univ]
        refine ⟨hXc, ?_⟩
        rcases hj_pq with rfl | rfl
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr (Finset.mem_insert_self _ _)
      have hiX : i ∉ X := by simp [X, hij, hiA]
      have hjX : j ∈ X := Finset.mem_insert_self j A
      have hswapF : swapSet i j X ∈ F := (mem_shift_of_j_not_i hij hXsh hiX hjX).2
      have hswap_eq : swapSet i j X = insert i A := by
        rw [swapSet_eq_insert_erase hjX hiX, Finset.erase_insert hjA]
      rw [hswap_eq] at hswapF
      have hj_not_iA : j ∉ insert i A := by simp [hij.symm, hjA]
      have hsm : shiftMember i j F (insert i A) = insert i A := by
        unfold shiftMember shiftSet
        simp [hj_not_iA, hswapF]
      have hmem : insert i A ∈ shift i j F := by
        rw [← hsm]
        exact Finset.mem_image_of_mem _ hswapF
      rw [hsh] at hmem
      simp only [starTwoOn, Finset.mem_filter, Finset.mem_insert] at hmem
      rcases hmem.2 with (h1 | h1) | (h2 | h2)
      · exact hip h1.symm
      · exact hpA h1
      · exact hiq h2.symm
      · exact hqA h2
    · -- Case 1: `{i, j} ∩ {p, q} = ∅`
      push Not at hj_pq
      rcases hj_pq with ⟨hjp, hjq⟩
      have hsub : F ⊆ starTwoOn n r p q := by
        intro E hEF
        simp only [starTwoOn, Finset.mem_filter, Finset.mem_powersetCard_univ]
        refine ⟨hU E hEF, ?_⟩
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hpE, hqE⟩
        have hmem : shiftMember i j F E ∈ shift i j F := Finset.mem_image_of_mem _ hEF
        rw [hsh] at hmem
        simp only [starTwoOn, Finset.mem_filter] at hmem
        -- Neither `p` nor `q` can appear in `shiftMember i j F E` since `p, q ∉ E` and `p, q ≠ i`
        have hnot_pq_sm : p ∉ shiftMember i j F E ∧ q ∉ shiftMember i j F E := by
          unfold shiftMember
          split
          · exact ⟨hpE, hqE⟩
          · unfold shiftSet
            split
            · simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
              exact ⟨⟨hip.symm, fun _ => hpE⟩, ⟨hiq.symm, fun _ => hqE⟩⟩
            · exact ⟨hpE, hqE⟩
        rcases hmem.2 with h1 | h2
        · exact hnot_pq_sm.1 h1
        · exact hnot_pq_sm.2 h2
      exact ⟨p, q, hpq, Finset.eq_of_subset_of_card_le hsub (by omega)⟩

/-! ## 4. All-Shifts Uniqueness Lifting (`isStarTwo_of_shifted_unique`) -/

/-- **All-Shifts Cover Uniqueness Lifting Theorem:**
For any `r ≥ 2` and `n ≥ 3r`, if `starTwoFamily n r` is the unique left-shifted `r`-uniform
`NoThreeMatching` family on `Fin n` of size `C(n, r) - C(n - 2, r)`, then the `C(n, 2)`
complete `2`-stars (`IsStarTwo n r F`) are the **unique** extremal families among ALL
arbitrary (unshifted) `r`-uniform `NoThreeMatching` families on `Fin n`. -/
theorem isStarTwo_of_shifted_unique {n r : ℕ} (hr : 2 ≤ r) (hn : 3 * r ≤ n)
    (huniq_sh : ∀ G : Finset (Finset (Fin n)),
      IsShifted G → IsUniform r G → NoThreeMatching G →
      G.card = Nat.choose n r - Nat.choose (n - 2) r → G = starTwoFamily n r)
    (F : Finset (Finset (Fin n))) (hU : IsUniform r F) (hN : NoThreeMatching F) :
    F.card = Nat.choose n r - Nat.choose (n - 2) r ↔ IsStarTwo n r F := by
  constructor
  · intro hcard
    suffices h : ∀ w : ℕ, ∀ G : Finset (Finset (Fin n)),
        familyWeight G ≤ w → IsUniform r G → NoThreeMatching G →
        G.card = Nat.choose n r - Nat.choose (n - 2) r → IsStarTwo n r G by
      exact h (familyWeight F) F le_rfl hU hN hcard
    intro w
    induction w with
    | zero =>
      intro G hw hUG hNG hGc
      by_cases hsh : IsShifted G
      · have hEq := huniq_sh G hsh hUG hNG hGc
        refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne Nat.zero_ne_one, ?_⟩
        rw [hEq, starTwoOn_zero_one_eq_starTwoFamily (by omega)]
      · unfold IsShifted at hsh
        push Not at hsh
        rcases hsh with ⟨i, j, hij, hne⟩
        have hlt := familyWeight_shift_lt hij hne
        omega
    | succ w ih =>
      intro G hw hUG hNG hGc
      by_cases hsh : IsShifted G
      · have hEq := huniq_sh G hsh hUG hNG hGc
        refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne Nat.zero_ne_one, ?_⟩
        rw [hEq, starTwoOn_zero_one_eq_starTwoFamily (by omega)]
      · unfold IsShifted at hsh
        push Not at hsh
        rcases hsh with ⟨i, j, hij, hne⟩
        have hij_ne : i ≠ j := fun h => by subst h; omega
        have hlt := familyWeight_shift_lt hij hne
        have hsh_star := ih (shift i j G) (by omega) (shift_isUniform i j hUG)
          (shift_noThreeMatching hij_ne hNG) (by rw [shift_card, hGc])
        rcases hsh_star with ⟨p, q, hpq, hsh_eq⟩
        exact isStarTwo_of_shift_eq_starTwoOn hr hn hij_ne hpq hUG hNG hsh_eq
  · rintro ⟨p, q, hpq, rfl⟩
    exact starTwoOn_card hpq

/-! ## 5. Inductive Uniqueness Propagation Across ALL `n ≥ 3r + 1` -/

/-- Explicit shifted link decomposition on `Fin (m + 1)`: records that the trace `F₀` on `Fin m`
is itself `IsShifted`, `r`-uniform, and `NoThreeMatching`, while the link `F₁` is `(r - 1)`-uniform
and `NoThreeMatching`, with `F.card = F₀.card + F₁.card`. -/
theorem shifted_link_decomposition_exact {r m : ℕ} (hr : 2 ≤ r) (hm : 3 * r - 1 ≤ m)
    (F : Finset (Finset (Fin (m + 1))))
    (hSh : IsShifted F) (hU : IsUniform r F) (hN : NoThreeMatching F) :
    let F₀ : Finset (Finset (Fin m)) :=
      ((Finset.univ : Finset (Fin m)).powersetCard r).filter
        (fun B => B.map Fin.castSuccEmb ∈ F)
    let F₁ : Finset (Finset (Fin m)) :=
      ((Finset.univ : Finset (Fin m)).powersetCard (r - 1)).filter
        (fun B => insert (Fin.last m) (B.map Fin.castSuccEmb) ∈ F)
    IsShifted F₀ ∧ IsUniform r F₀ ∧ NoThreeMatching F₀ ∧
    IsUniform (r - 1) F₁ ∧ NoThreeMatching F₁ ∧
    F.card = F₀.card + F₁.card := by
  intro F₀ F₁
  let emb : Fin m ↪ Fin (m + 1) := Fin.castSuccEmb
  let top : Fin (m + 1) := Fin.last m
  have hSh₀ : IsShifted F₀ := by
    rw [isShifted_iff_mem_shiftSet]
    intro B hB i j hij hj hi
    simp only [F₀, Finset.mem_filter, Finset.mem_powersetCard_univ] at hB ⊢
    have hi_er : i ∉ B.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    have hcard' : (insert i (B.erase j)).card = r := by
      rw [Finset.card_insert_of_notMem hi_er, Finset.card_erase_of_mem hj, hB.1]
      exact Nat.sub_add_cancel (hB.1 ▸ Finset.card_pos.2 ⟨j, hj⟩)
    refine ⟨hcard', ?_⟩
    have hmap_eq : (insert i (B.erase j)).map emb =
        insert (emb i) ((B.map emb).erase (emb j)) := by
      ext y
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨x, rfl | ⟨hxj, hxB⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h => hxj (emb.injective h), x, hxB, rfl⟩
      · rintro (rfl | ⟨hyj, x, hxB, rfl⟩)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inr ⟨fun h => hyj (congrArg emb h), hxB⟩, rfl⟩
    rw [hmap_eq]
    have hshF := (isShifted_iff_mem_shiftSet F).1 hSh (B.map emb) hB.2 (emb i) (emb j) hij
      (Finset.mem_map_of_mem emb hj)
      (by simpa [Finset.mem_map] using hi)
    exact hshF
  have hU₀ : IsUniform r F₀ := fun B hB =>
    (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hB).1).2
  have hU₁ : IsUniform (r - 1) F₁ := fun B hB =>
    (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hB).1).2
  have hN₀ : NoThreeMatching F₀ := by
    rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩
    exact hN ⟨A.map emb, (Finset.mem_filter.1 hA).2,
      B.map emb, (Finset.mem_filter.1 hB).2,
      C.map emb, (Finset.mem_filter.1 hC).2,
      (Finset.disjoint_map emb).2 hAB,
      (Finset.disjoint_map emb).2 hAC,
      (Finset.disjoint_map emb).2 hBC⟩
  have hN₁ : NoThreeMatching F₁ := by
    rintro ⟨B₁, hB₁, B₂, hB₂, B₃, hB₃, hd12, hd13, hd23⟩
    have hc1 : B₁.card = r - 1 := hU₁ B₁ hB₁
    have hc2 : B₂.card = r - 1 := hU₁ B₂ hB₂
    have hc3 : B₃.card = r - 1 := hU₁ B₃ hB₃
    let used : Finset (Fin m) := B₁ ∪ B₂ ∪ B₃
    have hused_card : used.card = 3 * (r - 1) := by
      rw [card_union_three_disjoint hd12 hd13 hd23, hc1, hc2, hc3]; omega
    have hfree_card : 1 < ((Finset.univ : Finset (Fin m)) \ used).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ,
        Fintype.card_fin, hused_card]
      omega
    rcases Finset.one_lt_card.1 hfree_card with ⟨u, hu, v, hv, huv⟩
    have hu_not : u ∉ used := (Finset.mem_sdiff.1 hu).2
    have hv_not : v ∉ used := (Finset.mem_sdiff.1 hv).2
    have hsh_iff := (isShifted_iff_mem_shiftSet F).1 hSh
    have htop_not_map : ∀ B : Finset (Fin m), top ∉ B.map emb := by
      intro B htop
      rcases Finset.mem_map.1 htop with ⟨x, _, hx⟩
      exact absurd (congrArg Fin.val hx) (ne_of_lt x.isLt)
    have hu_not_1 : emb u ∉ insert top (B₁.map emb) := by
      simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
      refine ⟨fun h => absurd (congrArg Fin.val h) (ne_of_lt u.isLt), fun x hx heq => ?_⟩
      exact hu_not (Finset.mem_union_left _ (Finset.mem_union_left _ (emb.injective heq ▸ hx)))
    have hv_not_2 : emb v ∉ insert top (B₂.map emb) := by
      simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
      refine ⟨fun h => absurd (congrArg Fin.val h) (ne_of_lt v.isLt), fun x hx heq => ?_⟩
      exact hv_not (Finset.mem_union_left _ (Finset.mem_union_right _ (emb.injective heq ▸ hx)))
    have hE1_in : insert (emb u) (B₁.map emb) ∈ F := by
      have h := hsh_iff (insert top (B₁.map emb)) (Finset.mem_filter.1 hB₁).2
        (emb u) top u.isLt (Finset.mem_insert_self _ _) hu_not_1
      rwa [Finset.erase_insert (htop_not_map B₁)] at h
    have hE2_in : insert (emb v) (B₂.map emb) ∈ F := by
      have h := hsh_iff (insert top (B₂.map emb)) (Finset.mem_filter.1 hB₂).2
        (emb v) top v.isLt (Finset.mem_insert_self _ _) hv_not_2
      rwa [Finset.erase_insert (htop_not_map B₂)] at h
    have hE3_in : insert top (B₃.map emb) ∈ F := (Finset.mem_filter.1 hB₃).2
    have hdE12 : Disjoint (insert (emb u) (B₁.map emb)) (insert (emb v) (B₂.map emb)) := by
      rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      refine ⟨?_, ?_, (Finset.disjoint_map emb).2 hd12⟩
      · simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
        exact ⟨fun heq => huv (emb.injective heq), fun x hx heq =>
          hu_not (Finset.mem_union_left _ (Finset.mem_union_right _ (emb.injective heq.symm ▸ hx)))⟩
      · simp only [Finset.mem_map, not_exists, not_and]
        intro x hx heq
        exact hv_not (Finset.mem_union_left _ (Finset.mem_union_left _ (emb.injective heq.symm ▸ hx)))
    have hdE13 : Disjoint (insert (emb u) (B₁.map emb)) (insert top (B₃.map emb)) := by
      rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      refine ⟨?_, htop_not_map B₁, (Finset.disjoint_map emb).2 hd13⟩
      simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
      exact ⟨fun h => absurd (congrArg Fin.val h) (ne_of_lt u.isLt),
        fun x hx heq => hu_not (Finset.mem_union_right _ (emb.injective heq.symm ▸ hx))⟩
    have hdE23 : Disjoint (insert (emb v) (B₂.map emb)) (insert top (B₃.map emb)) := by
      rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      refine ⟨?_, htop_not_map B₂, (Finset.disjoint_map emb).2 hd23⟩
      simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
      exact ⟨fun h => absurd (congrArg Fin.val h) (ne_of_lt v.isLt),
        fun x hx heq => hv_not (Finset.mem_union_right _ (emb.injective heq.symm ▸ hx))⟩
    exact hN ⟨_, hE1_in, _, hE2_in, _, hE3_in, hdE12, hdE13, hdE23⟩
  have hpart := Finset.card_filter_add_card_filter_not
    (s := F) (p := fun E : Finset (Fin (m + 1)) => top ∈ E)
  have hcard₀ : (F.filter (fun E => ¬ top ∈ E)).card = F₀.card := by
    symm
    apply Finset.card_bij (fun B _ => B.map emb)
    · intro B hB
      simp only [F₀, Finset.mem_filter] at hB ⊢
      refine ⟨hB.2, fun htop => ?_⟩
      rcases Finset.mem_map.1 htop with ⟨x, _, hx⟩
      exact absurd (congrArg Fin.val hx) (ne_of_lt x.isLt)
    · intro B₁ _ B₂ _ heq
      ext x
      have := Finset.ext_iff.1 heq (emb x)
      simpa [Finset.mem_map] using this
    · intro E hE
      simp only [Finset.mem_filter] at hE
      let B : Finset (Fin m) := Finset.univ.filter (fun x => emb x ∈ E)
      have hmap : B.map emb = E := by
        ext y
        simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy
          have hylt : y.val < m := by
            have hyne : y ≠ top := fun h => hE.2 (h ▸ hy)
            have : y.val ≠ m := fun h => hyne (Fin.ext h)
            omega
          exact ⟨⟨y.val, hylt⟩, by simpa [emb] using hy, Fin.ext rfl⟩
      refine ⟨B, ?_, hmap⟩
      simp only [F₀, Finset.mem_filter, Finset.mem_powersetCard_univ]
      have hcE := hU E hE.1
      rw [← hmap, Finset.card_map] at hcE
      exact ⟨hcE, hmap.symm ▸ hE.1⟩
  have hcard₁ : (F.filter (fun E => top ∈ E)).card = F₁.card := by
    symm
    apply Finset.card_bij (fun B _ => insert top (B.map emb))
    · intro B hB
      simp only [F₁, Finset.mem_filter] at hB ⊢
      exact ⟨hB.2, Finset.mem_insert_self _ _⟩
    · intro B₁ _ B₂ _ heq
      have htop_not : ∀ B : Finset (Fin m), top ∉ B.map emb := by
        intro B htop
        rcases Finset.mem_map.1 htop with ⟨x, _, hx⟩
        exact absurd (congrArg Fin.val hx) (ne_of_lt x.isLt)
      have heq' : B₁.map emb = B₂.map emb := by
        simpa [Finset.erase_insert (htop_not B₁), Finset.erase_insert (htop_not B₂)] using
          congrArg (fun S => S.erase top) heq
      ext x
      have := Finset.ext_iff.1 heq' (emb x)
      simpa [Finset.mem_map] using this
    · intro E hE
      simp only [Finset.mem_filter] at hE
      let B : Finset (Fin m) := Finset.univ.filter (fun x => emb x ∈ E)
      have hmap : insert top (B.map emb) = E := by
        ext y
        simp only [B, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨x, hx, rfl⟩)
          · exact hE.2
          · exact hx
        · intro hy
          by_cases hytop : y = top
          · exact Or.inl hytop
          · right
            have hylt : y.val < m := by
              have : y.val ≠ m := fun h => hytop (Fin.ext h)
              omega
            exact ⟨⟨y.val, hylt⟩, by simpa [emb] using hy, Fin.ext rfl⟩
      refine ⟨B, ?_, hmap⟩
      simp only [F₁, Finset.mem_filter, Finset.mem_powersetCard_univ]
      have htop_not : top ∉ B.map emb := by
        intro htop
        rcases Finset.mem_map.1 htop with ⟨x, _, hx⟩
        exact absurd (congrArg Fin.val hx) (ne_of_lt x.isLt)
      have hcE := hU E hE.1
      rw [← hmap, Finset.card_insert_of_notMem htop_not, Finset.card_map] at hcE
      exact ⟨by omega, hmap.symm ▸ hE.1⟩
  exact ⟨hSh₀, hU₀, hN₀, hU₁, hN₁, by omega⟩

/-- **Inductive Shifted-Uniqueness Propagation (`n ≥ 3r + 1`):**
Given `DiagHolds j` for `1 ≤ j ≤ r` (`r ≥ 2`) and shifted uniqueness on the single pivotal
diagonal `(3r + 1, r)`, `starTwoFamily n r` is the unique left-shifted extremal family on
`Fin n` for **every** `n ≥ 3r + 1` (requiring NO uniqueness hypothesis for `r - 1`!). -/
theorem shifted_unique_ge_diag_of_base {r : ℕ} (hr : 2 ≤ r)
    (hD : ∀ j : ℕ, 1 ≤ j → j ≤ r → DiagHolds j)
    (hbase : ∀ G : Finset (Finset (Fin (3 * r + 1))),
      IsShifted G → IsUniform r G → NoThreeMatching G →
      G.card = Nat.choose (3 * r + 1) r - Nat.choose (3 * r - 1) r →
      G = starTwoFamily (3 * r + 1) r) :
    ∀ n : ℕ, 3 * r + 1 ≤ n →
      ∀ F : Finset (Finset (Fin n)),
        IsShifted F → IsUniform r F → NoThreeMatching F →
        F.card = Nat.choose n r - Nat.choose (n - 2) r →
        F = starTwoFamily n r := by
  suffices hstep : ∀ d : ℕ, ∀ n : ℕ, n = (3 * r + 1) + d →
      ∀ F : Finset (Finset (Fin n)),
        IsShifted F → IsUniform r F → NoThreeMatching F →
        F.card = Nat.choose n r - Nat.choose (n - 2) r →
        F = starTwoFamily n r by
    intro n hn
    exact hstep (n - (3 * r + 1)) n (by omega)
  intro d
  induction d with
  | zero =>
    intro n hn_eq F hSh hU hN hcard
    have hn : n = 3 * r + 1 := by omega
    subst hn
    exact hbase F hSh hU hN hcard
  | succ d ih =>
    intro n hn_eq F hSh hU hN hcard
    let m : ℕ := (3 * r + 1) + d
    have hnm : n = m + 1 := by omega
    subst hnm
    have hm_ge : 3 * r + 1 ≤ m := by omega
    rcases shifted_link_decomposition_exact hr (by omega) F hSh hU hN with
      ⟨hSh₀, hU₀, hN₀, hU₁, hN₁, hsplit⟩
    let F₀ : Finset (Finset (Fin m)) :=
      ((Finset.univ : Finset (Fin m)).powersetCard r).filter
        (fun B => B.map Fin.castSuccEmb ∈ F)
    let F₁ : Finset (Finset (Fin m)) :=
      ((Finset.univ : Finset (Fin m)).powersetCard (r - 1)).filter
        (fun B => insert (Fin.last m) (B.map Fin.castSuccEmb) ∈ F)
    -- Upper bounds on `F₀` and `F₁` from `diagonal_implies_all_n`
    have hbound₀ := diagonal_implies_all_n (K := r) hD r (by omega) le_rfl m (by omega) F₀ hU₀ hN₀
    rw [max_eq_right (choose_clique_le_starTwo (by omega) hm_ge)] at hbound₀
    have hbound₁ := diagonal_implies_all_n (K := r) hD (r - 1) (by omega) (by omega) m (by omega)
      F₁ hU₁ hN₁
    rw [max_eq_right (choose_clique_le_starTwo (by omega) (by omega))] at hbound₁
    -- Pascal identity forces `F₀.card = C(m, r) - C(m - 2, r)`
    have hsub0 : Nat.choose (m - 2) r ≤ Nat.choose m r := Nat.choose_le_choose r (by omega)
    have hsub1 : Nat.choose (m - 2) (r - 1) ≤ Nat.choose m (r - 1) :=
      Nat.choose_le_choose (r - 1) (by omega)
    have hr_eq : (r - 1) + 1 = r := by omega
    have hpasc1 : Nat.choose (m + 1) r = Nat.choose m (r - 1) + Nat.choose m r := by
      rw [← hr_eq]
      exact Nat.choose_succ_succ m (r - 1)
    have hpasc2 : Nat.choose (m + 1 - 2) r = Nat.choose (m - 2) (r - 1) + Nat.choose (m - 2) r := by
      have hm2 : m + 1 - 2 = (m - 2) + 1 := by omega
      rw [hm2, ← hr_eq]
      exact Nat.choose_succ_succ (m - 2) (r - 1)
    have hF₀_eq_card : F₀.card = Nat.choose m r - Nat.choose (m - 2) r := by
      have hcard' : F₀.card + F₁.card =
          Nat.choose (m + 1) r - Nat.choose (m + 1 - 2) r := hsplit.symm.trans hcard
      omega
    have hF₀_eq : F₀ = starTwoFamily m r := ih m rfl F₀ hSh₀ hU₀ hN₀ hF₀_eq_card
    -- Now show `F ⊆ starTwoFamily (m + 1) r` by shifting any avoider off `Fin.last m` into `F₀`!
    have hsub : F ⊆ starTwoFamily (m + 1) r := by
      intro E hEF
      simp only [starTwoFamily, Finset.mem_filter, Finset.mem_powersetCard_univ]
      refine ⟨hU E hEF, ?_⟩
      by_contra hnot
      push Not at hnot
      let emb : Fin m ↪ Fin (m + 1) := Fin.castSuccEmb
      let top : Fin (m + 1) := Fin.last m
      by_cases htopE : top ∈ E
      · -- Shift `top` down to a free vertex `x ∈ Fin m` with `2 ≤ x.val` and `emb x ∉ E`
        let avail : Finset (Fin m) :=
          (Finset.univ : Finset (Fin m)).filter (fun x => 2 ≤ x.val ∧ emb x ∉ E)
        have havail_ne : avail.Nonempty := by
          have hge2 : ((Finset.univ : Finset (Fin m)).filter (fun x => 2 ≤ x.val)).card = m - 2 :=
            card_filter_val_ge (by omega)
          let inE : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun x => emb x ∈ E)
          have hinE_card : inE.card ≤ r := by
            have hmap_sub : inE.map emb ⊆ E := by
              intro y hy
              rcases Finset.mem_map.1 hy with ⟨x, hx, rfl⟩
              exact (Finset.mem_filter.1 hx).2
            have := Finset.card_le_card hmap_sub
            rw [Finset.card_map, hU E hEF] at this
            exact this
          have hdiff_sub : ((Finset.univ : Finset (Fin m)).filter (fun x => 2 ≤ x.val)) \ inE ⊆
              avail := by
            intro x hx
            rcases Finset.mem_sdiff.1 hx with ⟨h1, h2⟩
            simp only [avail, inE, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
            exact ⟨h1, h2⟩
          have hcard_pos : 0 < avail.card := by
            have h1 := Finset.card_le_card hdiff_sub
            have h2 := Finset.le_card_sdiff inE
              ((Finset.univ : Finset (Fin m)).filter (fun x => 2 ≤ x.val))
            omega
          exact Finset.card_pos.1 hcard_pos
        rcases havail_ne with ⟨x, hx_av⟩
        simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hx_av
        let E' := insert (emb x) (E.erase top)
        have hE'_F : E' ∈ F :=
          (isShifted_iff_mem_shiftSet F).1 hSh E hEF (emb x) top x.isLt htopE hx_av.2
        have htop_not_E' : top ∉ E' := by
          simp only [E', Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          exact ⟨fun h => absurd (congrArg Fin.val h).symm (ne_of_lt x.isLt), fun h => absurd rfl h⟩
        let B : Finset (Fin m) := Finset.univ.filter (fun z => emb z ∈ E')
        have hB_map : B.map emb = E' := by
          ext y
          simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨z, hz, rfl⟩; exact hz
          · intro hy
            have hylt : y.val < m := by
              have hyne : y ≠ top := fun h => htop_not_E' (h ▸ hy)
              have : y.val ≠ m := fun h => hyne (Fin.ext h)
              omega
            exact ⟨⟨y.val, hylt⟩, by simpa [emb] using hy, Fin.ext rfl⟩
        have hB_F0 : B ∈ F₀ := by
          simp only [F₀, Finset.mem_filter, Finset.mem_powersetCard_univ]
          have hcE' : E'.card = r := hU E' hE'_F
          rw [← hB_map, Finset.card_map] at hcE'
          exact ⟨hcE', hB_map.symm ▸ hE'_F⟩
        rw [hF₀_eq] at hB_F0
        simp only [starTwoFamily, Finset.mem_filter] at hB_F0
        rcases hB_F0.2 with ⟨z, hzB, hzlt⟩
        have hzE' : emb z ∈ E' := (Finset.mem_filter.1 hzB).2
        simp only [E', Finset.mem_insert, Finset.mem_erase] at hzE'
        rcases hzE' with hzx | ⟨_, hzE⟩
        · have : z = x := emb.injective hzx
          subst this
          omega
        · have := hnot (emb z) hzE
          change 2 ≤ z.val at this
          omega
      · -- `top ∉ E`, so `E` comes directly from `F₀ = starTwoFamily m r`
        let B : Finset (Fin m) := Finset.univ.filter (fun z => emb z ∈ E)
        have hB_map : B.map emb = E := by
          ext y
          simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨z, hz, rfl⟩; exact hz
          · intro hy
            have hylt : y.val < m := by
              have hyne : y ≠ top := fun h => htopE (h ▸ hy)
              have : y.val ≠ m := fun h => hyne (Fin.ext h)
              omega
            exact ⟨⟨y.val, hylt⟩, by simpa [emb] using hy, Fin.ext rfl⟩
        have hB_F0 : B ∈ F₀ := by
          simp only [F₀, Finset.mem_filter, Finset.mem_powersetCard_univ]
          have hcE : E.card = r := hU E hEF
          rw [← hB_map, Finset.card_map] at hcE
          exact ⟨hcE, hB_map.symm ▸ hEF⟩
        rw [hF₀_eq] at hB_F0
        simp only [starTwoFamily, Finset.mem_filter] at hB_F0
        rcases hB_F0.2 with ⟨z, hzB, hzlt⟩
        have hzE : emb z ∈ E := (Finset.mem_filter.1 hzB).2
        have := hnot (emb z) hzE
        change 2 ≤ z.val at this
        omega
    have hstar_card : (starTwoFamily (m + 1) r).card =
        Nat.choose (m + 1) r - Nat.choose (m + 1 - 2) r :=
      starTwoFamily_card (by omega)
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- **Full Unshifted Uniqueness Propagation Across ALL `n ≥ 3r + 1`:**
Combines `shifted_unique_ge_diag_of_base` and `isStarTwo_of_shifted_unique` to upgrade
shifted uniqueness on the single diagonal `(3r + 1, r)` into full unshifted uniqueness across
every ground set `n ≥ 3r + 1`. -/
theorem unshifted_unique_ge_diag_of_base {r : ℕ} (hr : 2 ≤ r)
    (hD : ∀ j : ℕ, 1 ≤ j → j ≤ r → DiagHolds j)
    (hbase : ∀ G : Finset (Finset (Fin (3 * r + 1))),
      IsShifted G → IsUniform r G → NoThreeMatching G →
      G.card = Nat.choose (3 * r + 1) r - Nat.choose (3 * r - 1) r →
      G = starTwoFamily (3 * r + 1) r)
    {n : ℕ} (hn : 3 * r + 1 ≤ n)
    (F : Finset (Finset (Fin n))) (hU : IsUniform r F) (hN : NoThreeMatching F) :
    F.card = Nat.choose n r - Nat.choose (n - 2) r ↔ IsStarTwo n r F :=
  isStarTwo_of_shifted_unique hr (by omega)
    (shifted_unique_ge_diag_of_base hr hD hbase n hn) F hU hN

/-! ## 6. Complementary Slackness for `BoardDualCert` & Unconditional `r = 2, 3` Uniqueness -/

/-- Helper: if a list sum of `f t` equals a list sum of `g t` with `f t ≤ g t` pointwise,
then `f t = g t` for every `t` in the list. -/
theorem list_eq_of_sum_eq_of_le {α : Type*} (l : List α) (f g : α → ℕ)
    (hle : ∀ x ∈ l, f x ≤ g x)
    (heq : (l.map f).sum = (l.map g).sum) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons] at heq
    have ha : f a ≤ g a := hle a List.mem_cons_self
    have htl_le : (tl.map f).sum ≤ (tl.map g).sum := by
      clear ih heq ha
      induction tl with
      | nil => simp
      | cons b bs ihb =>
        simp only [List.map_cons, List.sum_cons]
        have hb := hle b (List.mem_cons_of_mem a List.mem_cons_self)
        have hbs := ihb (fun x hx => hle x (by
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hx')))
        omega
    have ha_eq : f a = g a := by omega
    have htl_eq : (tl.map f).sum = (tl.map g).sum := by omega
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact ha_eq
    · exact ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) htl_eq x hx'

/-- **Complementary Slackness for `BoardDualCert`:**
If `checkBoardDualCert r T cert = true` and a left-shifted `r`-uniform `NoThreeMatching` family
`F` on `Fin (3r + 1)` achieves exact equality `F.card = T`, then on its `[3r]`-board trace `F₀`:
every cover term `(u, v, w) ∈ cert.covTerms` (`w > 0`) is tight (`x_v = x_u`), and every
3-partition term `(a, b, c, w) ∈ cert.partTerms` (`w > 0`) is tight (`x_a + x_b + x_c = 2`). -/
theorem boardDualCert_tight_of_eq {r T : ℕ} (hr : 1 ≤ r) (cert : BoardDualCert r)
    (hchk : checkBoardDualCert r T cert = true)
    (F : Finset (Finset (Fin (3 * r + 1))))
    (hSh : IsShifted F) (hU : IsUniform r F) (hN : NoThreeMatching F)
    (hcard : F.card = T) :
    let sets := chooseLists (List.finRange (3 * r)) r
    let F₀ : Finset (Finset (Fin (3 * r))) :=
      ((Finset.univ : Finset (Fin (3 * r))).powersetCard r).filter
        (fun A => A.map Fin.castSuccEmb ∈ F)
    let xAt : ℕ → ℕ := fun idx => if (sets.getD idx []).toFinset ∈ F₀ then 1 else 0
    (∀ t ∈ cert.covTerms, 0 < t.2.2 → xAt t.2.1 = xAt t.1) ∧
    (∀ t ∈ cert.partTerms, 0 < t.2.2.2 → xAt t.1 + xAt t.2.1 + xAt t.2.2.1 = 2) := by
  intro sets F₀ xAt
  let emb : Fin (3 * r) ↪ Fin (3 * r + 1) := Fin.castSuccEmb
  have hboard : F.card ≤ ∑ A ∈ F₀, (1 + (topSuffix A).card) :=
    shifted_card_le_board_weight hr F hSh hU
  have hSh₀ : IsShifted F₀ := by
    rw [isShifted_iff_mem_shiftSet]
    intro A hA i j hij hj hi
    simp only [F₀, Finset.mem_filter, Finset.mem_powersetCard_univ] at hA ⊢
    have hi_er : i ∉ A.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    have hcard' : (insert i (A.erase j)).card = r := by
      rw [Finset.card_insert_of_notMem hi_er, Finset.card_erase_of_mem hj, hA.1]
      exact Nat.sub_add_cancel (hA.1 ▸ Finset.card_pos.2 ⟨j, hj⟩)
    refine ⟨hcard', ?_⟩
    have hmap_eq : (insert i (A.erase j)).map emb =
        insert (emb i) ((A.map emb).erase (emb j)) := by
      ext y
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨x, rfl | ⟨hxj, hxA⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h => hxj (emb.injective h), x, hxA, rfl⟩
      · rintro (rfl | ⟨hyj, x, hxA, rfl⟩)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inr ⟨fun h => hyj (congrArg emb h), hxA⟩, rfl⟩
    rw [hmap_eq]
    exact (isShifted_iff_mem_shiftSet F).1 hSh (A.map emb) hA.2 (emb i) (emb j) hij
      (Finset.mem_map_of_mem emb hj) (by simpa [Finset.mem_map] using hi)
  have hN₀ : NoThreeMatching F₀ := by
    rintro ⟨A, hA, B, hB, C, hC, hdAB, hdAC, hdBC⟩
    exact hN ⟨A.map emb, (Finset.mem_filter.1 hA).2,
      B.map emb, (Finset.mem_filter.1 hB).2,
      C.map emb, (Finset.mem_filter.1 hC).2,
      (Finset.disjoint_map emb).2 hdAB,
      (Finset.disjoint_map emb).2 hdAC,
      (Finset.disjoint_map emb).2 hdBC⟩
  -- Unpack `checkBoardDualCert`
  unfold checkBoardDualCert at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, hidx⟩, hcov⟩, hpart⟩, hrhs_le⟩, hcols⟩
  rcases hidx with ⟨⟨hub_idx, hcov_idx⟩, hpart_idx⟩
  let nSets := sets.length
  let wtAt : ℕ → ℕ := fun idx => 1 + topSuffixListLen r (sets.getD idx [])
  let lhsTerm : ℕ → ℕ := fun idx =>
    (cert.ubTerms.map (fun t => if t.1 == idx then t.2 else 0)).sum +
    (cert.covTerms.map (fun t => if t.2.1 == idx then t.2.2 else 0)).sum +
    (cert.partTerms.map (fun t =>
      (if t.1 == idx then t.2.2.2 else 0) +
      (if t.2.1 == idx then t.2.2.2 else 0) +
      (if t.2.2.1 == idx then t.2.2.2 else 0))).sum
  let rhsTerm : ℕ → ℕ := fun idx =>
    (cert.covTerms.map (fun t => if t.1 == idx then t.2.2 else 0)).sum
  have hgetD_eq : ∀ idx (h : idx < nSets), sets.getD idx [] = sets[idx] := by
    intro idx h; simp [List.getD, List.getElem?_eq_getElem h]
  have hsum_F0 : ∑ A ∈ F₀, (1 + (topSuffix A).card) =
      ((List.range nSets).map (fun idx => wtAt idx * xAt idx)).sum := by
    let allFin : Finset (Finset (Fin (3 * r))) :=
      (Finset.univ : Finset (Fin (3 * r))).powersetCard r
    have hF0_sub : F₀ ⊆ allFin := Finset.filter_subset _ _
    have hsum1 : ∑ A ∈ F₀, (1 + (topSuffix A).card) =
        ∑ A ∈ allFin, (1 + (topSuffix A).card) * (if A ∈ F₀ then 1 else 0) := by
      have hpt : ∀ A ∈ allFin, (1 + (topSuffix A).card) * (if A ∈ F₀ then 1 else 0) =
          if A ∈ F₀ then 1 + (topSuffix A).card else 0 := by
        intro A _; by_cases h : A ∈ F₀ <;> simp [h]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
      congr 1
      ext A; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hF0_sub h, h⟩, fun h => h.2⟩
    have hnodup_map : (sets.map List.toFinset).Nodup := by
      rw [List.nodup_map_iff_inj_on chooseLists_nodup]
      intro s₁ hs₁ s₂ hs₂ heq
      exact chooseLists_toFinset_inj hs₁ hs₂ heq
    have htoFinset_eq : (sets.map List.toFinset).toFinset = allFin := by
      ext A
      simp only [allFin, sets, List.mem_toFinset, List.mem_map, Finset.mem_powersetCard_univ]
      constructor
      · rintro ⟨s, hs, rfl⟩
        rw [List.toFinset_card_of_nodup ((mem_chooseLists_sublist hs).nodup (List.nodup_finRange _)),
          mem_chooseLists_length hs]
      · intro hA
        exact ⟨sortedListOf A, sortedListOf_mem_chooseLists hA, sortedListOf_toFinset A⟩
    rw [hsum1, ← htoFinset_eq, List.sum_toFinset _ hnodup_map, List.map_map]
    have hidx : ∀ (l : List (List (Fin (3 * r)))) (f : List (Fin (3 * r)) → ℕ),
        (l.map f).sum = ((List.range l.length).map (fun i => f (l.getD i []))).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons,
          List.sum_cons, List.sum_cons, List.map_map, ih]
        rfl
    rw [hidx]
    congr 1
    apply List.map_congr_left
    intro idx hidx_mem
    have hlt : idx < nSets := List.mem_range.1 hidx_mem
    have hmem_s : sets[idx] ∈ sets := List.getElem_mem hlt
    have hts : (topSuffix sets[idx].toFinset).card = topSuffixListLen r sets[idx] :=
      topSuffix_card_eq_topSuffixListLen
        ((mem_chooseLists_sublist hmem_s).nodup (List.nodup_finRange (3 * r)))
    simp only [Function.comp_apply, wtAt, xAt, hgetD_eq idx hlt, hts]
  have hcol_ineq : ∀ idx ∈ List.range nSets,
      (wtAt idx + rhsTerm idx) * xAt idx ≤ lhsTerm idx * xAt idx := by
    intro idx hidx_mem
    have hlt : idx < nSets := List.mem_range.1 hidx_mem
    have hs_mem : sets[idx] ∈ chooseLists (List.finRange (3 * r)) r := List.getElem_mem hlt
    by_cases hrz : (List.range r).all
        (fun k => decide (3 * k + 2 ≤ ((sets.getD idx []).map Fin.val).getD k 0)) = true
    · have hnot : (sets.getD idx []).toFinset ∉ F₀ := by
        rw [hgetD_eq idx hlt]
        exact not_mem_of_raney_forced_zero hSh₀ hN₀ sets[idx]
          (mem_chooseLists_length hs_mem) (pairwise_lt_of_mem_chooseLists_finRange hs_mem)
          (fun k hk => by
            have hk_lt : k < r := by rw [← mem_chooseLists_length hs_mem]; exact hk
            have h1 := of_decide_eq_true (List.all_eq_true.1 hrz k (List.mem_range.2 hk_lt))
            have h2 : ((sets.getD idx []).map Fin.val).getD k 0 = (sets[idx][k]).val := by
              rw [hgetD_eq idx hlt]
              simp [List.getD, List.getElem?_eq_getElem (show k < (sets[idx].map Fin.val).length by
                simp [hk])]
            rwa [h2] at h1)
      have hx0 : xAt idx = 0 := by dsimp only [xAt]; simp only [hnot, ↓reduceIte]
      rw [hx0]; simp
    · have hcol := List.all_eq_true.1 hcols idx hidx_mem
      have hcol' : wtAt idx + rhsTerm idx ≤ lhsTerm idx := by
        have hrz_f : (List.range r).all
            (fun k => decide (3 * k + 2 ≤ ((sets.getD idx []).map Fin.val).getD k 0)) = false :=
          Bool.eq_false_iff.2 hrz
        change (if (List.range r).all
            (fun k => decide (3 * k + 2 ≤ ((sets.getD idx []).map Fin.val).getD k 0)) = true
            then true else decide (wtAt idx + rhsTerm idx ≤ lhsTerm idx)) = true at hcol
        rw [hrz_f] at hcol
        simpa using hcol
      exact Nat.mul_le_mul_right (xAt idx) hcol'
  have hsum_cols : ((List.range nSets).map (fun idx => (wtAt idx + rhsTerm idx) * xAt idx)).sum ≤
      ((List.range nSets).map (fun idx => lhsTerm idx * xAt idx)).sum := by
    have : ∀ (xs : List ℕ), (∀ idx ∈ xs, (wtAt idx + rhsTerm idx) * xAt idx ≤ lhsTerm idx * xAt idx) →
        (xs.map (fun idx => (wtAt idx + rhsTerm idx) * xAt idx)).sum ≤
        (xs.map (fun idx => lhsTerm idx * xAt idx)).sum := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons d tl ih =>
        intro h
        simp only [List.map_cons, List.sum_cons]
        have hd := h d List.mem_cons_self
        have htl := ih (fun x hx => h x (List.mem_cons_of_mem d hx))
        omega
    exact this (List.range nSets) hcol_ineq
  have hsplit_left :
      ((List.range nSets).map (fun idx => (wtAt idx + rhsTerm idx) * xAt idx)).sum =
      ((List.range nSets).map (fun idx => wtAt idx * xAt idx)).sum +
      ((List.range nSets).map (fun idx => rhsTerm idx * xAt idx)).sum := by
    have : ∀ xs : List ℕ,
        (xs.map (fun idx => (wtAt idx + rhsTerm idx) * xAt idx)).sum =
        (xs.map (fun idx => wtAt idx * xAt idx)).sum +
        (xs.map (fun idx => rhsTerm idx * xAt idx)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons d tl ih => simp only [List.map_cons, List.sum_cons]; rw [ih, Nat.add_mul]; omega
    exact this _
  have hrhs_eval :
      ((List.range nSets).map (fun idx => rhsTerm idx * xAt idx)).sum =
      (cert.covTerms.map (fun t => t.2.2 * xAt t.1)).sum := by
    have hmul : ∀ idx, rhsTerm idx * xAt idx =
        (cert.covTerms.map (fun t => (if t.1 == idx then t.2.2 else 0) * xAt idx)).sum := by
      intro idx; dsimp only [rhsTerm]
      induction cert.covTerms with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]
    simp only [hmul]
    rw [sum_list_swap_range]
    congr 1
    apply List.map_congr_left
    intro t hmem
    have hlt : t.1 < nSets := by
      have := List.all_eq_true.1 hcov_idx t hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
    have heq : ((List.range nSets).map (fun idx => (if t.1 == idx then t.2.2 else 0) * xAt idx)) =
        (List.range nSets).map (fun idx => if t.1 == idx then t.2.2 * xAt idx else 0) := by
      apply List.map_congr_left; intro idx _; split <;> simp
    rw [heq, sum_range_ite_eq hlt]
  have hlhs_eval :
      ((List.range nSets).map (fun idx => lhsTerm idx * xAt idx)).sum =
      (cert.ubTerms.map (fun t => t.2 * xAt t.1)).sum +
      (cert.covTerms.map (fun t => t.2.2 * xAt t.2.1)).sum +
      (cert.partTerms.map (fun t => t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1))).sum := by
    have hm1 : ∀ idx, (cert.ubTerms.map (fun t => if t.1 == idx then t.2 else 0)).sum * xAt idx =
        (cert.ubTerms.map (fun t => (if t.1 == idx then t.2 else 0) * xAt idx)).sum := by
      intro idx; induction cert.ubTerms with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]
    have hm2 : ∀ idx, (cert.covTerms.map (fun t => if t.2.1 == idx then t.2.2 else 0)).sum * xAt idx =
        (cert.covTerms.map (fun t => (if t.2.1 == idx then t.2.2 else 0) * xAt idx)).sum := by
      intro idx; induction cert.covTerms with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]
    have hm3 : ∀ idx, (cert.partTerms.map (fun t =>
        (if t.1 == idx then t.2.2.2 else 0) + (if t.2.1 == idx then t.2.2.2 else 0) +
        (if t.2.2.1 == idx then t.2.2.2 else 0))).sum * xAt idx =
        (cert.partTerms.map (fun t =>
        ((if t.1 == idx then t.2.2.2 else 0) + (if t.2.1 == idx then t.2.2.2 else 0) +
         (if t.2.2.1 == idx then t.2.2.2 else 0)) * xAt idx)).sum := by
      intro idx; induction cert.partTerms with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]
    have hsplit3 : ∀ xs : List ℕ,
        (xs.map (fun idx => lhsTerm idx * xAt idx)).sum =
        (xs.map (fun idx => (cert.ubTerms.map (fun t =>
          (if t.1 == idx then t.2 else 0) * xAt idx)).sum)).sum +
        (xs.map (fun idx => (cert.covTerms.map (fun t =>
          (if t.2.1 == idx then t.2.2 else 0) * xAt idx)).sum)).sum +
        (xs.map (fun idx => (cert.partTerms.map (fun t =>
          ((if t.1 == idx then t.2.2.2 else 0) + (if t.2.1 == idx then t.2.2.2 else 0) +
           (if t.2.2.1 == idx then t.2.2.2 else 0)) * xAt idx)).sum)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons d tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hd : lhsTerm d * xAt d =
            (cert.ubTerms.map (fun t => (if t.1 == d then t.2 else 0) * xAt d)).sum +
            (cert.covTerms.map (fun t => (if t.2.1 == d then t.2.2 else 0) * xAt d)).sum +
            (cert.partTerms.map (fun t =>
              ((if t.1 == d then t.2.2.2 else 0) + (if t.2.1 == d then t.2.2.2 else 0) +
               (if t.2.2.1 == d then t.2.2.2 else 0)) * xAt d)).sum := by
          dsimp only [lhsTerm]
          rw [Nat.add_mul, Nat.add_mul, hm1, hm2, hm3]
        rw [hd, ih]; omega
    rw [hsplit3, sum_list_swap_range, sum_list_swap_range, sum_list_swap_range]
    have heq1 : (cert.ubTerms.map (fun t =>
        ((List.range nSets).map (fun idx => (if t.1 == idx then t.2 else 0) * xAt idx)).sum)).sum =
        (cert.ubTerms.map (fun t => t.2 * xAt t.1)).sum := by
      congr 1; apply List.map_congr_left
      intro t hmem
      have hi : t.1 < nSets := of_decide_eq_true (List.all_eq_true.1 hub_idx t hmem)
      have heq : (List.range nSets).map (fun idx => (if t.1 == idx then t.2 else 0) * xAt idx) =
          (List.range nSets).map (fun idx => if t.1 == idx then t.2 * xAt idx else 0) := by
        apply List.map_congr_left; intro idx _; split <;> simp
      rw [heq, sum_range_ite_eq hi]
    have heq2 : (cert.covTerms.map (fun t =>
        ((List.range nSets).map (fun idx => (if t.2.1 == idx then t.2.2 else 0) * xAt idx)).sum)).sum =
        (cert.covTerms.map (fun t => t.2.2 * xAt t.2.1)).sum := by
      congr 1; apply List.map_congr_left
      intro t hmem
      have hv : t.2.1 < nSets := by
        have := List.all_eq_true.1 hcov_idx t hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2
      have heq : (List.range nSets).map (fun idx => (if t.2.1 == idx then t.2.2 else 0) * xAt idx) =
          (List.range nSets).map (fun idx => if t.2.1 == idx then t.2.2 * xAt idx else 0) := by
        apply List.map_congr_left; intro idx _; split <;> simp
      rw [heq, sum_range_ite_eq hv]
    have heq3 : (cert.partTerms.map (fun t =>
        ((List.range nSets).map (fun idx => ((if t.1 == idx then t.2.2.2 else 0) +
          (if t.2.1 == idx then t.2.2.2 else 0) +
          (if t.2.2.1 == idx then t.2.2.2 else 0)) * xAt idx)).sum)).sum =
        (cert.partTerms.map (fun t => t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1))).sum := by
      congr 1; apply List.map_congr_left
      intro t hmem
      have habc := List.all_eq_true.1 hpart_idx t hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at habc
      rcases habc with ⟨⟨ha, hb⟩, hc⟩
      have hsplit_abc : ∀ xs : List ℕ,
          (xs.map (fun idx => ((if t.1 == idx then t.2.2.2 else 0) +
            (if t.2.1 == idx then t.2.2.2 else 0) +
            (if t.2.2.1 == idx then t.2.2.2 else 0)) * xAt idx)).sum =
          (xs.map (fun idx => if t.1 == idx then t.2.2.2 * xAt idx else 0)).sum +
          (xs.map (fun idx => if t.2.1 == idx then t.2.2.2 * xAt idx else 0)).sum +
          (xs.map (fun idx => if t.2.2.1 == idx then t.2.2.2 * xAt idx else 0)).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons d tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih, Nat.add_mul, Nat.add_mul]
          by_cases h1 : t.1 == d <;> by_cases h2 : t.2.1 == d <;> by_cases h3 : t.2.2.1 == d <;>
            simp [h1, h2, h3] <;> omega
      rw [hsplit_abc, sum_range_ite_eq ha, sum_range_ite_eq hb, sum_range_ite_eq hc]
      ring
    rw [heq1, heq2, heq3]
  have hub_le : (cert.ubTerms.map (fun t => t.2 * xAt t.1)).sum ≤
      (cert.ubTerms.map Prod.snd).sum := by
    have : ∀ ts : List (ℕ × ℕ),
        (ts.map (fun t => t.2 * xAt t.1)).sum ≤ (ts.map Prod.snd).sum := by
      intro ts; induction ts with
      | nil => simp
      | cons t tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hxle : xAt t.1 ≤ 1 := by dsimp [xAt]; split <;> omega
        have hwle : t.2 * xAt t.1 ≤ t.2 := by simpa using Nat.mul_le_mul_left t.2 hxle
        omega
    exact this _
  have hcov_pt : ∀ t ∈ cert.covTerms, t.2.2 * xAt t.2.1 ≤ t.2.2 * xAt t.1 := by
    intro t ht_in
    have hidx_uv := List.all_eq_true.1 hcov_idx t ht_in
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hidx_uv
    rcases hidx_uv with ⟨hu_lt, hv_lt⟩
    have hcov_uv := List.all_eq_true.1 hcov t ht_in
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov_uv
    rcases hcov_uv with ⟨⟨_, _⟩, hall_le⟩
    have hxvu : xAt t.2.1 ≤ xAt t.1 := by
      by_cases hxv : (sets.getD t.2.1 []).toFinset ∈ F₀
      · have hu_mem : sets[t.1] ∈ chooseLists (List.finRange (3 * r)) r := List.getElem_mem hu_lt
        have hv_mem : sets[t.2.1] ∈ chooseLists (List.finRange (3 * r)) r :=
          List.getElem_mem hv_lt
        have hxu : (sets.getD t.1 []).toFinset ∈ F₀ := by
          rw [hgetD_eq t.1 hu_lt]
          refine mem_of_sorted_coord_le hSh₀ sets[t.1] sets[t.2.1]
            (mem_chooseLists_length hu_mem) (mem_chooseLists_length hv_mem)
            (pairwise_lt_of_mem_chooseLists_finRange hu_mem)
            (pairwise_lt_of_mem_chooseLists_finRange hv_mem) ?_ (hgetD_eq t.2.1 hv_lt ▸ hxv)
          intro k hkU hkV
          have hkr : k < r := by rw [← mem_chooseLists_length hu_mem]; exact hkU
          have hk_le := of_decide_eq_true (List.all_eq_true.1 hall_le k (List.mem_range.2 hkr))
          have hmu : ((sets.getD t.1 []).map Fin.val).getD k 0 = (sets[t.1][k]).val := by
            rw [hgetD_eq t.1 hu_lt]; simp [List.getD, hkU]
          have hmv : ((sets.getD t.2.1 []).map Fin.val).getD k 0 = (sets[t.2.1][k]).val := by
            rw [hgetD_eq t.2.1 hv_lt]; simp [List.getD, hkV]
          dsimp only [sets] at hmu hmv
          rw [hmu, hmv] at hk_le
          exact hk_le
        have h1 : xAt t.2.1 = 1 := by dsimp only [xAt]; simp only [hxv, ↓reduceIte]
        have h2 : xAt t.1 = 1 := by dsimp only [xAt]; simp only [hxu, ↓reduceIte]
        omega
      · have h0 : xAt t.2.1 = 0 := by dsimp only [xAt]; simp only [hxv, ↓reduceIte]
        omega
    exact Nat.mul_le_mul_left t.2.2 hxvu
  have hpart_pt : ∀ t ∈ cert.partTerms,
      t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1) ≤ 2 * t.2.2.2 := by
    intro t ht_in
    have hdisj_b := List.all_eq_true.1 hpart t ht_in
    simp only [Bool.and_eq_true] at hdisj_b
    rcases hdisj_b with ⟨⟨hd12, hd13⟩, hd23⟩
    have hsum2 : xAt t.1 + xAt t.2.1 + xAt t.2.2.1 ≤ 2 := by
      by_cases ha : (sets.getD t.1 []).toFinset ∈ F₀ <;>
        by_cases hb : (sets.getD t.2.1 []).toFinset ∈ F₀ <;>
        by_cases hc : (sets.getD t.2.2.1 []).toFinset ∈ F₀
      · exfalso
        exact hN₀ ⟨_, ha, _, hb, _, hc,
          disjoint_toFinset_of_all_not_contains hd12,
          disjoint_toFinset_of_all_not_contains hd13,
          disjoint_toFinset_of_all_not_contains hd23⟩
      all_goals
        dsimp only [xAt]
        simp only [ha, hb, hc, ↓reduceIte]
        omega
    calc t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1)
        ≤ t.2.2.2 * 2 := Nat.mul_le_mul_left t.2.2.2 hsum2
      _ = 2 * t.2.2.2 := Nat.mul_comm t.2.2.2 2
  have hcov_le : (cert.covTerms.map (fun t => t.2.2 * xAt t.2.1)).sum ≤
      (cert.covTerms.map (fun t => t.2.2 * xAt t.1)).sum := by
    have : ∀ ts : List (ℕ × ℕ × ℕ),
        (∀ t ∈ ts, t.2.2 * xAt t.2.1 ≤ t.2.2 * xAt t.1) →
        (ts.map (fun t => t.2.2 * xAt t.2.1)).sum ≤ (ts.map (fun t => t.2.2 * xAt t.1)).sum := by
      intro ts; induction ts with
      | nil => intro _; simp
      | cons t tl ih =>
        intro h; simp only [List.map_cons, List.sum_cons]
        have := h t List.mem_cons_self
        have := ih (fun x hx => h x (List.mem_cons_of_mem t hx))
        omega
    exact this _ hcov_pt
  have hpart_le : (cert.partTerms.map (fun t => t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1))).sum ≤
      (cert.partTerms.map (fun t => 2 * t.2.2.2)).sum := by
    have : ∀ ts : List (ℕ × ℕ × ℕ × ℕ),
        (∀ t ∈ ts, t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1) ≤ 2 * t.2.2.2) →
        (ts.map (fun t => t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1))).sum ≤
        (ts.map (fun t => 2 * t.2.2.2)).sum := by
      intro ts; induction ts with
      | nil => intro _; simp
      | cons t tl ih =>
        intro h; simp only [List.map_cons, List.sum_cons]
        have := h t List.mem_cons_self
        have := ih (fun x hx => h x (List.mem_cons_of_mem t hx))
        omega
    exact this _ hpart_pt
  rw [hsplit_left, hrhs_eval, hlhs_eval] at hsum_cols
  have hwt_ge : T ≤ ((List.range nSets).map (fun idx => wtAt idx * xAt idx)).sum := by
    rw [← hsum_F0, ← hcard]; exact hboard
  have hcov_eq : (cert.covTerms.map (fun t => t.2.2 * xAt t.2.1)).sum =
      (cert.covTerms.map (fun t => t.2.2 * xAt t.1)).sum := by omega
  have hpart_eq :
      (cert.partTerms.map (fun t => t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1))).sum =
      (cert.partTerms.map (fun t => 2 * t.2.2.2)).sum := by omega
  refine ⟨fun t ht hw => ?_, fun t ht hw => ?_⟩
  · have hmul := list_eq_of_sum_eq_of_le cert.covTerms
      (fun t => t.2.2 * xAt t.2.1) (fun t => t.2.2 * xAt t.1) hcov_pt hcov_eq t ht
    exact Nat.eq_of_mul_eq_mul_left hw hmul
  · have hmul := list_eq_of_sum_eq_of_le cert.partTerms
      (fun t => t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1)) (fun t => 2 * t.2.2.2)
      hpart_pt hpart_eq t ht
    have hmul' : t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1) = t.2.2.2 * 2 := by
      simpa [Nat.mul_comm] using hmul
    exact Nat.eq_of_mul_eq_mul_left hw hmul'

/-- Helper: if a left-shifted `r`-uniform family `F` on `Fin (3r + 1)` has an edge avoiding `{0, 1}`,
then `{2, 3, …, r + 1}` belongs to its `[3r]`-board trace `F₀`. -/
theorem firstAvoider_mem_board_trace {r : ℕ} (hr : 2 ≤ r)
    {F : Finset (Finset (Fin (3 * r + 1)))} (hSh : IsShifted F) (hU : IsUniform r F)
    {A : Finset (Fin (3 * r + 1))} (hAF : A ∈ F) (havoid : ∀ x ∈ A, 2 ≤ x.val) :
    let F₀ : Finset (Finset (Fin (3 * r))) :=
      ((Finset.univ : Finset (Fin (3 * r))).powersetCard r).filter
        (fun B => B.map Fin.castSuccEmb ∈ F)
    ((List.finRange (3 * r)).filter (fun x => 2 ≤ x.val ∧ x.val < r + 2)).toFinset ∈ F₀ := by
  intro F₀
  let sA := (List.finRange (3 * r + 1)).filter (· ∈ A)
  let sMin : List (Fin (3 * r + 1)) :=
    (List.finRange (3 * r + 1)).filter (fun x => 2 ≤ x.val ∧ x.val < r + 2)
  have hsA_sub : sA.Sublist (List.finRange (3 * r + 1)) := List.filter_sublist
  have hsA_to : sA.toFinset = A := by ext x; simp [sA]
  have hsA_len : sA.length = r := by
    rw [← List.toFinset_card_of_nodup (hsA_sub.nodup (List.nodup_finRange _)), hsA_to, hU A hAF]
  have hsA_pw : List.Pairwise (· < ·) sA :=
    pairwise_lt_of_mem_chooseLists_finRange (hsA_len ▸ sublist_mem_chooseLists hsA_sub)
  have hsMin_sub : sMin.Sublist (List.finRange (3 * r + 1)) := List.filter_sublist
  have hsMin_to_card : sMin.toFinset.card = r := by
    have h1 : sMin.toFinset =
        ((Finset.univ : Finset (Fin (3 * r + 1))).filter (fun x => x.val < r + 2)) \
        ((Finset.univ : Finset (Fin (3 * r + 1))).filter (fun x => x.val < 2)) := by
      ext x; simp only [sMin, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, not_lt]; omega
    have hsub : (Finset.univ : Finset (Fin (3 * r + 1))).filter (fun x => x.val < 2) ⊆
        (Finset.univ : Finset (Fin (3 * r + 1))).filter (fun x => x.val < r + 2) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
    rw [h1, Finset.card_sdiff_of_subset hsub, card_filter_val_lt (by omega),
      card_filter_val_lt (by omega)]
    omega
  have hsMin_len : sMin.length = r := by
    rw [← List.toFinset_card_of_nodup (hsMin_sub.nodup (List.nodup_finRange _)), hsMin_to_card]
  have hsMin_pw : List.Pairwise (· < ·) sMin :=
    pairwise_lt_of_mem_chooseLists_finRange (hsMin_len ▸ sublist_mem_chooseLists hsMin_sub)
  have hle : ∀ k (hk1 : k < sMin.length) (hk2 : k < sA.length), sMin[k] ≤ sA[k] := by
    have hlow : ∀ k (hk : k < sA.length), k + 2 ≤ (sA[k]).val := by
      intro k
      induction k with
      | zero =>
        intro hk0
        have hmem0 : sA[0] ∈ A := hsA_to ▸ List.mem_toFinset.2 (List.getElem_mem hk0)
        exact havoid sA[0] hmem0
      | succ k ih =>
        intro hk1
        have hprev := ih (by omega)
        rw [List.pairwise_iff_getElem] at hsA_pw
        have hlt := hsA_pw k (k + 1) (by omega) hk1 (by omega)
        change (sA[k]'(by omega)).val < (sA[k + 1]).val at hlt
        omega
    have hup : ∀ k (hk : k < sMin.length), (sMin[k]).val ≤ k + 2 := by
      intro k hk
      by_contra hgt
      have hge : k + 3 ≤ (sMin[k]).val := by omega
      -- By strict increase, `sMin[r - 1].val ≥ (r - 1) + 3 = r + 2`, contradicting `< r + 2`!
      have hstep : ∀ d (hd : k + d < sMin.length), (sMin[k]).val + d ≤ (sMin[k + d]).val := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ihd =>
          intro hkd
          have hprev := ihd (by omega)
          rw [List.pairwise_iff_getElem] at hsMin_pw
          have hlt : (sMin[k + d]'(by omega)).val < (sMin[k + d + 1]'hkd).val :=
            hsMin_pw (k + d) (k + d + 1) (by omega) hkd (by omega)
          have hidx_eq : sMin[k + (d + 1)]'hkd = sMin[k + d + 1]'hkd := by congr 1
          rw [hidx_eq]
          omega
      have hlast := hstep (r - 1 - k) (by omega)
      have hmem_last : sMin[k + (r - 1 - k)]'(by omega) ∈ sMin := List.getElem_mem (by omega)
      have hlt_last : (sMin[k + (r - 1 - k)]'(by omega)).val < r + 2 := by
        simp only [sMin, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem_last
        exact hmem_last.2
      omega
    intro k hk1 hk2
    change (sMin[k]).val ≤ (sA[k]).val
    exact le_trans (hup k hk1) (hlow k hk2)
  have hMin_in_F : sMin.toFinset ∈ F :=
    mem_of_sorted_coord_le hSh sMin sA hsMin_len hsA_len hsMin_pw hsA_pw hle (hsA_to.symm ▸ hAF)
  let B0 : Finset (Fin (3 * r)) :=
    ((List.finRange (3 * r)).filter (fun x => 2 ≤ x.val ∧ x.val < r + 2)).toFinset
  have hmap_B0 : B0.map Fin.castSuccEmb = sMin.toFinset := by
    ext y
    simp only [B0, sMin, Finset.mem_map, List.mem_toFinset, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      exact ⟨⟨y.val, by omega⟩, hy, Fin.ext rfl⟩
  simp only [F₀, Finset.mem_filter, Finset.mem_powersetCard_univ]
  have hcB0 : B0.card = r := by
    rw [← Finset.card_map Fin.castSuccEmb, hmap_B0, hsMin_to_card]
  exact ⟨hcB0, hmap_B0.symm ▸ hMin_in_F⟩

/-- Helper: Gale monotonicity along indices `i, j` of `chooseLists (List.finRange (3 * r)) r`. -/
theorem board_xAt_mono_of_coord_le {r : ℕ}
    {F₀ : Finset (Finset (Fin (3 * r)))} (hSh₀ : IsShifted F₀)
    {u v : ℕ}
    (hu : u < (chooseLists (List.finRange (3 * r)) r).length)
    (hv : v < (chooseLists (List.finRange (3 * r)) r).length)
    (hle : ∀ k (h1 : k < ((chooseLists (List.finRange (3 * r)) r)[u]).length)
      (h2 : k < ((chooseLists (List.finRange (3 * r)) r)[v]).length),
      (chooseLists (List.finRange (3 * r)) r)[u][k] ≤
      (chooseLists (List.finRange (3 * r)) r)[v][k])
    (hxv : ((chooseLists (List.finRange (3 * r)) r).getD v []).toFinset ∈ F₀) :
    ((chooseLists (List.finRange (3 * r)) r).getD u []).toFinset ∈ F₀ := by
  let sets := chooseLists (List.finRange (3 * r)) r
  have hu_mem : sets[u] ∈ sets := List.getElem_mem hu
  have hv_mem : sets[v] ∈ sets := List.getElem_mem hv
  have hgu : sets.getD u [] = sets[u] := by rw [List.getD, List.getElem?_eq_getElem hu]; rfl
  have hgv : sets.getD v [] = sets[v] := by rw [List.getD, List.getElem?_eq_getElem hv]; rfl
  change (sets.getD u []).toFinset ∈ F₀
  rw [hgu]
  exact mem_of_sorted_coord_le hSh₀ sets[u] sets[v]
    (mem_chooseLists_length hu_mem) (mem_chooseLists_length hv_mem)
    (pairwise_lt_of_mem_chooseLists_finRange hu_mem)
    (pairwise_lt_of_mem_chooseLists_finRange hv_mem)
    hle (hgv ▸ hxv)

/-- **Unconditional Shifted Extremal Uniqueness on `(7, 2)` (Erdős–Gallai `s = 2`):**
derived directly from `dualCertR2` complementary slackness. -/
theorem uniqueness_shifted_starTwo_7_2
    (F : Finset (Finset (Fin 7)))
    (hSh : IsShifted F) (hU : IsUniform 2 F) (hN : NoThreeMatching F)
    (hcard : F.card = Nat.choose 7 2 - Nat.choose 5 2) :
    F = starTwoFamily 7 2 := by
  have h11 : F.card = 11 := by
    have hc : Nat.choose 7 2 - Nat.choose 5 2 = 11 := by decide
    omega
  have hstar_card : (starTwoFamily 7 2).card = 11 := by
    rw [starTwoFamily_card (by omega)]; decide
  by_cases hsub : F ⊆ starTwoFamily 7 2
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
    have hmin_in := firstAvoider_mem_board_trace (r := 2) (by omega) hSh hU hAF havoid
    rcases boardDualCert_tight_of_eq (r := 2) (T := 11) (by omega) dualCertR2
      checkBoardDualCert_r2 F hSh hU hN h11 with ⟨hcov, hpart⟩
    let sets := chooseLists (List.finRange 6) 2
    let F₀ : Finset (Finset (Fin 6)) :=
      ((Finset.univ : Finset (Fin 6)).powersetCard 2).filter
        (fun B => B.map Fin.castSuccEmb ∈ F)
    let xAt : ℕ → ℕ := fun idx => if (sets.getD idx []).toFinset ∈ F₀ then 1 else 0
    have hSh₀ : IsShifted F₀ := (shifted_link_decomposition_exact (r := 2) (m := 6)
      (by omega) (by omega) F hSh hU hN).1
    have h9_eq : (sets.getD 9 []).toFinset =
        ((List.finRange 6).filter (fun x => 2 ≤ x.val ∧ x.val < 4)).toFinset := by decide
    have hx9 : xAt 9 = 1 := by
      dsimp only [xAt]; rw [h9_eq]
      exact ite_eq_left_iff.2 (fun h => absurd hmin_in h)
    have hp479 : xAt 4 + xAt 7 + xAt 9 = 2 := hpart (4, 7, 9, 1) (by decide) (by decide)
    have hc48 : xAt 8 = xAt 4 := hcov (4, 8, 1) (by decide) (by decide)
    have hc78 : xAt 8 = xAt 7 := hcov (7, 8, 1) (by decide) (by decide)
    -- `xAt 4 = xAt 8 = xAt 7`, contradicting `xAt 4 + xAt 7 + 1 = 2`!
    have h47 : xAt 4 = xAt 7 := hc48.symm.trans hc78
    omega

/-- **Unconditional Full Unshifted Extremal Uniqueness for `r = 2` and ALL `n ≥ 7`**
(Erdős–Gallai `s = 2` uniqueness). -/
theorem uniqueness_unshifted_starTwo_ge_7_2 {n : ℕ} (hn : 7 ≤ n)
    (F : Finset (Finset (Fin n))) (hU : IsUniform 2 F) (hN : NoThreeMatching F) :
    F.card = Nat.choose n 2 - Nat.choose (n - 2) 2 ↔ IsStarTwo n 2 F := by
  refine unshifted_unique_ge_diag_of_base (r := 2) (by omega) ?_
    uniqueness_shifted_starTwo_7_2 hn F hU hN
  intro j hj1 hj2
  have : j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl
  · exact diagHolds_1
  · exact diagHolds_2

/-- **Unconditional Shifted Extremal Uniqueness on `(10, 3)` (`D(3) = 64`):**
derived directly from `dualCertR3` complementary slackness (2-branch deduction on `x_{27}`). -/
theorem uniqueness_shifted_starTwo_10_3
    (F : Finset (Finset (Fin 10)))
    (hSh : IsShifted F) (hU : IsUniform 3 F) (hN : NoThreeMatching F)
    (hcard : F.card = Nat.choose 10 3 - Nat.choose 8 3) :
    F = starTwoFamily 10 3 := by
  have h64 : F.card = 64 := by
    have hc : Nat.choose 10 3 - Nat.choose 8 3 = 64 := by decide
    omega
  have hstar_card : (starTwoFamily 10 3).card = 64 := by
    rw [starTwoFamily_card (by omega)]; decide
  by_cases hsub : F ⊆ starTwoFamily 10 3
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
    have hmin_in := firstAvoider_mem_board_trace (r := 3) (by omega) hSh hU hAF havoid
    rcases boardDualCert_tight_of_eq (r := 3) (T := 64) (by omega) dualCertR3
      checkBoardDualCert_r3 F hSh hU hN h64 with ⟨hcov, hpart⟩
    let sets := chooseLists (List.finRange 9) 3
    let F₀ : Finset (Finset (Fin 9)) :=
      ((Finset.univ : Finset (Fin 9)).powersetCard 3).filter
        (fun B => B.map Fin.castSuccEmb ∈ F)
    let xAt : ℕ → ℕ := fun idx => if (sets.getD idx []).toFinset ∈ F₀ then 1 else 0
    have hSh₀ : IsShifted F₀ := (shifted_link_decomposition_exact (r := 3) (m := 9)
      (by omega) (by omega) F hSh hU hN).1
    have hmono : ∀ (u v : ℕ) (hu : u < sets.length) (hv : v < sets.length),
        (∀ k (h1 : k < (sets[u]'hu).length) (h2 : k < (sets[v]'hv).length),
          (sets[u]'hu)[k]'h1 ≤ (sets[v]'hv)[k]'h2) →
        xAt v ≤ xAt u := by
      intro u v hu hv hle
      dsimp only [xAt]
      by_cases hxv : (sets.getD v []).toFinset ∈ F₀
      · have hxu : (sets.getD u []).toFinset ∈ F₀ :=
          board_xAt_mono_of_coord_le (r := 3) hSh₀ hu hv hle hxv
        simp only [hxv, hxu, ↓reduceIte, le_rfl]
      · simp only [hxv, ↓reduceIte, Nat.zero_le]
    have hx_le1 : ∀ i : ℕ, xAt i ≤ 1 := fun i => by dsimp only [xAt]; split <;> omega
    have h49_eq : (sets.getD 49 []).toFinset =
        ((List.finRange 9).filter (fun x => 2 ≤ x.val ∧ x.val < 5)).toFinset := by decide
    have hx49 : xAt 49 = 1 := by
      dsimp only [xAt]; rw [h49_eq]
      exact ite_eq_left_iff.2 (fun h => absurd hmin_in h)
    have hp27_43_49 : xAt 27 + xAt 43 + xAt 49 = 2 :=
      hpart (27, 43, 49, 1) (by decide) (by decide)
    by_cases h27 : xAt 27 = 1
    · -- Branch 1 (`xAt 27 = 1`): forces `xAt 43 = 0`, hence `xAt 47 = xAt 69 = 0`,
      -- contradicting `xAt 8 + xAt 47 + xAt 69 = 2`!
      have hx43 : xAt 43 = 0 := by omega
      have h43_47 : xAt 47 ≤ xAt 43 := hmono 43 47 (by decide) (by decide) (by decide)
      have h43_69 : xAt 69 ≤ xAt 43 := hmono 43 69 (by decide) (by decide) (by decide)
      have hp8_47_69 : xAt 8 + xAt 47 + xAt 69 = 2 :=
        hpart (8, 47, 69, 1) (by decide) (by decide)
      have h8_le := hx_le1 8
      omega
    · -- Branch 2 (`xAt 27 = 0`): forces `xAt 43 = 1`, propagating `xAt 25 = xAt 39 = xAt 53 = 1`,
      -- contradicting `xAt 25 + xAt 39 + xAt 53 = 2`!
      have hx27 : xAt 27 = 0 := by have := hx_le1 27; omega
      have hx43 : xAt 43 = 1 := by omega
      have h27_48 : xAt 48 ≤ xAt 27 := hmono 27 48 (by decide) (by decide) (by decide)
      have h18_43 : xAt 43 ≤ xAt 18 := hmono 18 43 (by decide) (by decide) (by decide)
      have h39_43 : xAt 43 ≤ xAt 39 := hmono 39 43 (by decide) (by decide) (by decide)
      have hc43_44 : xAt 44 = xAt 43 := hcov (43, 44, 2) (by decide) (by decide)
      have hc44_46 : xAt 46 = xAt 44 := hcov (44, 46, 1) (by decide) (by decide)
      have h25_46 : xAt 46 ≤ xAt 25 := hmono 25 46 (by decide) (by decide) (by decide)
      have hp18_48_51 : xAt 18 + xAt 48 + xAt 51 = 2 :=
        hpart (18, 48, 51, 1) (by decide) (by decide)
      have hc51_52 : xAt 52 = xAt 51 := hcov (51, 52, 1) (by decide) (by decide)
      have hc52_53 : xAt 53 = xAt 52 := hcov (52, 53, 1) (by decide) (by decide)
      have hp25_39_53 : xAt 25 + xAt 39 + xAt 53 = 2 :=
        hpart (25, 39, 53, 1) (by decide) (by decide)
      have h18_le := hx_le1 18
      have h25_le := hx_le1 25
      have h39_le := hx_le1 39
      omega

/-- **Unconditional Full Unshifted Extremal Uniqueness for `r = 3` and ALL `n ≥ 10`**
(Frankl / Łuczak–Mieczkowska `s = 2` uniqueness). -/
theorem uniqueness_unshifted_starTwo_ge_10_3 {n : ℕ} (hn : 10 ≤ n)
    (F : Finset (Finset (Fin n))) (hU : IsUniform 3 F) (hN : NoThreeMatching F) :
    F.card = Nat.choose n 3 - Nat.choose (n - 2) 3 ↔ IsStarTwo n 3 F := by
  refine unshifted_unique_ge_diag_of_base (r := 3) (by omega) ?_
    uniqueness_shifted_starTwo_10_3 hn F hU hN
  intro j hj1 hj3
  have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact diagHolds_1
  · exact diagHolds_2
  · exact diagHolds_3

/-! ## 7. Headline Full Unshifted Extremal Uniqueness for `r = 5` (`n = 16` & ALL `n ≥ 16`) -/

/-- **Headline Full Unshifted Extremal Uniqueness on `(16, 5)` (Closes Draft 1 Open Question 3!):**
Given `Unsat shiftedEMC5_unique_CNF`, the `C(16, 2) = 120` complete `2`-stars `starTwoOn 16 5 p q`
are the **unique** extremal families of size `2,366` among ALL arbitrary (unshifted) `5`-uniform
`NoThreeMatching` hypergraphs on `Fin 16`. -/
theorem uniqueness_unshifted_starTwo_16_5
    (h_unsat_unique : Unsat shiftedEMC5_unique_CNF)
    (F : Finset (Finset (Fin 16))) (hU : IsUniform 5 F) (hN : NoThreeMatching F) :
    F.card = 2366 ↔ IsStarTwo 16 5 F := by
  have hc : Nat.choose 16 5 - Nat.choose (16 - 2) 5 = 2366 := by decide
  rw [← hc]
  refine isStarTwo_of_shifted_unique (n := 16) (r := 5) (by omega) (by omega) ?_ F hU hN
  intro G hSh hUG hNG hGc
  exact (uniqueness_shifted_starTwo_16_5 h_unsat_unique G hSh hUG hNG).1 (hc ▸ hGc)

/-- **RUP-Certificate Form of Full Unshifted Extremal Uniqueness on `(16, 5)`:**
parameterized solely by `h_rup_unique` (matching `rv_16_5_2366_force34567.cnf`). -/
theorem uniqueness_unshifted_starTwo_16_5_of_rup
    (h_rup_unique : ∃ proof, checkRUPProof shiftedEMC5_forceAvoider_CNF proof = true)
    (F : Finset (Finset (Fin 16))) (hU : IsUniform 5 F) (hN : NoThreeMatching F) :
    F.card = 2366 ↔ IsStarTwo 16 5 F := by
  rcases h_rup_unique with ⟨proof, hproof⟩
  exact uniqueness_unshifted_starTwo_16_5
    (unsat_shiftedEMC5_unique_iff_forceAvoider.2 (checkRUPProof_sound _ proof hproof))
    F hU hN

/-- **Headline Full Unshifted Extremal Uniqueness for `r = 5` Across ALL `n ≥ 16`:**
Given `h_rup_4`, `h_rup_5`, and `h_rup_unique`, for EVERY ground set `n ≥ 16`, an arbitrary
(unshifted) `5`-uniform `NoThreeMatching` family on `Fin n` attains the extremal size
`C(n, 5) - C(n - 2, 5)` if and only if it is one of the `C(n, 2)` complete `2`-stars. -/
theorem uniqueness_unshifted_starTwo_ge_16_5_of_rup
    (h_rup_4 : ∃ proof, checkRUPProof shiftedEMC4_CNF proof = true)
    (h_rup_5 : ∃ proof, checkRUPProof shiftedEMC5_CNF proof = true)
    (h_rup_unique : ∃ proof, checkRUPProof shiftedEMC5_forceAvoider_CNF proof = true)
    {n : ℕ} (hn : 16 ≤ n)
    (F : Finset (Finset (Fin n))) (hU : IsUniform 5 F) (hN : NoThreeMatching F) :
    F.card = Nat.choose n 5 - Nat.choose (n - 2) 5 ↔ IsStarTwo n 5 F := by
  rcases h_rup_4 with ⟨p4, hp4⟩
  rcases h_rup_5 with ⟨p5, hp5⟩
  have hD4 : DiagHolds 4 :=
    diag4_iff_unsat_shiftedEMC4_CNF.1 (checkRUPProof_sound shiftedEMC4_CNF p4 hp4)
  have hD5 : DiagHolds 5 :=
    diag5_iff_unsat_shiftedEMC5_CNF.1 (checkRUPProof_sound shiftedEMC5_CNF p5 hp5)
  refine unshifted_unique_ge_diag_of_base (r := 5) (by omega) ?_ ?_ hn F hU hN
  · intro j hj1 hj5
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact diagHolds_1
    · exact diagHolds_2
    · exact diagHolds_3
    · exact hD4
    · exact hD5
  · intro G hSh hUG hNG hGc
    have hc : Nat.choose (3 * 5 + 1) 5 - Nat.choose (3 * 5 - 1) 5 = 2366 := by decide
    exact (uniqueness_shifted_starTwo_16_5_of_rup h_rup_unique G hSh hUG hNG).1 (hc ▸ hGc)

end ErdosMatching5
