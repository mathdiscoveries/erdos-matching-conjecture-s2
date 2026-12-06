/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Tactic

/-!
# Hypergraph Matching `ν ≤ 2`, Frankl Shifting, Kleitman `n = 3r`, & Pivotal Diagonal Reduction

Formalizes the unconditional structural backbone of the `s = 2` Erdős Matching Conjecture
(Erdős 1965, Problem #1020) for `r`-uniform hypergraphs without three pairwise disjoint edges:

1. **Hypergraph Definitions & Extremal Constructions:**
   - `IsUniform r F`, `HasThreeMatching F`, `NoThreeMatching F`;
   - `cliqueFamily n r` (`C(3r - 1, r)` edges inside `{0, …, 3r - 2}`),
     `starTwoFamily n r` (`C(n, r) - C(n - 2, r)` edges meeting `{0, 1}`),
     and Frankl's general threshold family `franklA n r l` (`|A ∩ [3l - 1]| ≥ l`);
   - Unconditional `NoThreeMatching` and exact lower bounds for all `n ≥ 3r - 1`
     (including `2002` at `(15, 5)`, `2366` at `(16, 5)`, and `C(n, 5) - C(n - 2, 5)` for `n ≥ 16`).
2. **Frankl Left-Shifting (`shift`, `IsShifted`, `exists_shifted_same_card`):**
   - Coordinate compression `shift i j F` (`i < j`) preserves uniformity, cardinality, and
     `NoThreeMatching`, while strictly decreasing total coordinate weight whenever `shift i j F ≠ F`;
   - Every `r`-uniform `NoThreeMatching` family on `Fin n` admits a left-shifted `r`-uniform
     `NoThreeMatching` family on `Fin n` of identical cardinality.
3. **Kleitman's `n = 3r` Theorem (`kleitman_3r`):**
   - Unconditional proof for all `r ≥ 1` via double-counting disjoint `r`-subset pairs on `Fin (3r)`
     and the exact binomial identity `2 * C(3r, r) = 3 * C(3r - 1, r)`.
4. **Pivotal Diagonal Reduction (`DiagHolds`, `diagonal_implies_all_n`):**
   - Frankl's link induction (Prop. 5.2 / `R19-1` reduction): if `DiagHolds j` holds for all
     `1 ≤ j ≤ K`, then the `s = 2` Erdős Matching Conjecture holds for every `1 ≤ r ≤ K` and
     every `n ≥ 3r - 1`.
5. **Weighted `[3r]`-Board Reduction & Unconditional `DiagHolds 1`, `DiagHolds 2`, `DiagHolds 3`:**
   - Exact `[3r]`-board trailing-suffix upper bound `F.card ≤ ∑_{A ∈ F₀} (1 + (topSuffix A).card)`
     for shifted families on `Fin (3r + 1)`;
   - Pure-integer dual certificates (`DUAL_KR_R2`, `DUAL_KR_R3` from `emc-s2-all-r`) proving
     `DiagHolds 2` (`|F| ≤ 11`, Erdős–Gallai) and `DiagHolds 3` (`|F| ≤ 64`,
     Łuczak–Mieczkowska / Frankl), settling `EMC(r, s = 2)` unconditionally for all `1 ≤ r ≤ 3`
     and all `n`.
-/

@[expose] public section

namespace ErdosMatching5

/-! ## 1. `r`-Uniform Hypergraphs & Matching Number `ν ≤ 2` -/

/-- A hypergraph `F` on `Fin n` is `r`-uniform if every edge has cardinality `r`. -/
def IsUniform (r : ℕ) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, A.card = r

/-- `F` contains three pairwise disjoint edges (`ν(F) ≥ 3`). -/
def HasThreeMatching {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C

/-- `F` has no three pairwise disjoint edges (`ν(F) ≤ 2`). -/
def NoThreeMatching {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ¬ HasThreeMatching F

theorem noThreeMatching_mono {n : ℕ} {F G : Finset (Finset (Fin n))}
    (hsub : F ⊆ G) (hG : NoThreeMatching G) : NoThreeMatching F := by
  intro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩
  exact hG ⟨A, hsub hA, B, hsub hB, C, hsub hC, hAB, hAC, hBC⟩

theorem subset_powersetCard_of_isUniform {r n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) : F ⊆ (Finset.univ : Finset (Fin n)).powersetCard r := by
  intro A hA
  rw [Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ A, hF A hA⟩

theorem card_le_choose_of_isUniform {r n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) : F.card ≤ Nat.choose n r := by
  calc
    F.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard r).card :=
      Finset.card_le_card (subset_powersetCard_of_isUniform hF)
    _ = Nat.choose n r := by simp [Finset.card_powersetCard]

theorem card_union_three_disjoint {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (A ∪ B ∪ C).card = A.card + B.card + C.card := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.2 ⟨hAC, hBC⟩
  rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB]

theorem noThreeMatching_of_lt_three_mul {r n : ℕ} (hn : n < 3 * r)
    {F : Finset (Finset (Fin n))} (hF : IsUniform r F) : NoThreeMatching F := by
  rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩
  have hcard : (A ∪ B ∪ C).card = 3 * r := by
    rw [card_union_three_disjoint hAB hAC hBC, hF A hA, hF B hB, hF C hC]
    omega
  have hle : (A ∪ B ∪ C).card ≤ n := by
    have := Finset.card_le_univ (A ∪ B ∪ C)
    simpa using this
  omega

theorem powersetCard_noThreeMatching_of_lt_three_mul {r n : ℕ} (hn : n < 3 * r) :
    NoThreeMatching ((Finset.univ : Finset (Fin n)).powersetCard r) :=
  noThreeMatching_of_lt_three_mul hn (fun _ hA => (Finset.mem_powersetCard.1 hA).2)

/-! ## 2. Extremal Constructions: `cliqueFamily`, `starTwoFamily`, and `franklA` -/

/-- Helper cardinality of `{x : Fin n | x.val < k}` when `k ≤ n`. -/
theorem card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun x => x.val < k)).card = k := by
  calc
    ((Finset.univ : Finset (Fin n)).filter (fun x => x.val < k)).card
      = (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun (x : Fin n) hx =>
          ⟨x.val, (Finset.mem_filter.1 hx).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h
          exact Fin.ext (Fin.mk.inj h)
        · intro y _
          refine ⟨⟨y.val, Nat.lt_of_lt_of_le y.isLt hk⟩, ?_, Fin.ext rfl⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, y.isLt⟩
    _ = k := by simp

/-- Helper cardinality of `{x : Fin n | k ≤ x.val}` when `k ≤ n`. -/
theorem card_filter_val_ge {n k : ℕ} (hk : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun x => k ≤ x.val)).card = n - k := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun x : Fin n => x.val < k)
  have hneg : (Finset.univ.filter (fun x : Fin n => ¬ x.val < k)) =
      Finset.univ.filter (fun x : Fin n => k ≤ x.val) := by
    ext x; simp
  rw [card_filter_val_lt hk, hneg, Finset.card_univ, Fintype.card_fin] at hpart
  omega

/-- The `(3r - 1)`-clique extremal family `{A ∈ C([n], r) | A ⊆ {0, …, 3r - 2}}`. -/
def cliqueFamily (n r : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun A => ∀ x ∈ A, x.val < 3 * r - 1)

theorem cliqueFamily_eq_powersetCard_filter (n r : ℕ) :
    cliqueFamily n r =
      ((Finset.univ : Finset (Fin n)).filter (fun x => x.val < 3 * r - 1)).powersetCard r := by
  ext A
  simp only [cliqueFamily, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hcard⟩, hall⟩
    exact ⟨fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ x, hall x hx⟩, hcard⟩
  · rintro ⟨hsub, hcard⟩
    exact ⟨⟨Finset.subset_univ A, hcard⟩, fun x hx => (Finset.mem_filter.1 (hsub hx)).2⟩

theorem cliqueFamily_isUniform (n r : ℕ) : IsUniform r (cliqueFamily n r) := by
  intro A hA
  simp only [cliqueFamily, Finset.mem_filter, Finset.mem_powersetCard_univ] at hA
  exact hA.1

theorem cliqueFamily_card {n r : ℕ} (hn : 3 * r - 1 ≤ n) :
    (cliqueFamily n r).card = Nat.choose (3 * r - 1) r := by
  rw [cliqueFamily_eq_powersetCard_filter, Finset.card_powersetCard, card_filter_val_lt hn]

theorem cliqueFamily_noThreeMatching {n r : ℕ} (hr : 1 ≤ r) :
    NoThreeMatching (cliqueFamily n r) := by
  rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩
  rw [cliqueFamily_eq_powersetCard_filter, Finset.mem_powersetCard] at hA hB hC
  have hsub : A ∪ B ∪ C ⊆ (Finset.univ : Finset (Fin n)).filter (fun x => x.val < 3 * r - 1) := by
    intro x hx
    rcases Finset.mem_union.1 hx with hABx | hCx
    · rcases Finset.mem_union.1 hABx with hAx | hBx
      · exact hA.1 hAx
      · exact hB.1 hBx
    · exact hC.1 hCx
  have h1 : (A ∪ B ∪ C).card = 3 * r := by
    rw [card_union_three_disjoint hAB hAC hBC, hA.2, hB.2, hC.2]
    omega
  have h2 : ((Finset.univ : Finset (Fin n)).filter (fun x => x.val < 3 * r - 1)).card ≤
      3 * r - 1 := by
    by_cases hle : 3 * r - 1 ≤ n
    · rw [card_filter_val_lt hle]
    · have hle_n : ((Finset.univ : Finset (Fin n)).filter (fun x => x.val < 3 * r - 1)).card ≤ n := by
        simpa using Finset.card_le_univ
          ((Finset.univ : Finset (Fin n)).filter (fun x => x.val < 3 * r - 1))
      omega
  have h3 := Finset.card_le_card hsub
  omega

/-- The `2`-star (2-cover) extremal family `{A ∈ C([n], r) | A ∩ {0, 1} ≠ ∅}`. -/
def starTwoFamily (n r : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun A => ∃ x ∈ A, x.val < 2)

theorem mem_starTwoFamily_iff {n r : ℕ} (hn : 2 ≤ n) (A : Finset (Fin n)) :
    A ∈ starTwoFamily n r ↔
      A ∈ (Finset.univ : Finset (Fin n)).powersetCard r ∧
      ((⟨0, by omega⟩ : Fin n) ∈ A ∨ (⟨1, by omega⟩ : Fin n) ∈ A) := by
  simp only [starTwoFamily, Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨v, hv⟩, hx, hlt⟩
    change v < 2 at hlt
    have hv01 : v = 0 ∨ v = 1 := by omega
    rcases hv01 with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (h0 | h1)
    · exact ⟨⟨0, by omega⟩, h0, show (0 : ℕ) < 2 by omega⟩
    · exact ⟨⟨1, by omega⟩, h1, show (1 : ℕ) < 2 by omega⟩

theorem starTwoFamily_isUniform (n r : ℕ) : IsUniform r (starTwoFamily n r) := by
  intro A hA
  simp only [starTwoFamily, Finset.mem_filter, Finset.mem_powersetCard_univ] at hA
  exact hA.1

theorem starTwoFamily_card {n r : ℕ} (hn : 2 ≤ n) :
    (starTwoFamily n r).card = Nat.choose n r - Nat.choose (n - 2) r := by
  let S := (Finset.univ : Finset (Fin n)).powersetCard r
  have hpart := Finset.card_filter_add_card_filter_not
    (s := S) (p := fun A : Finset (Fin n) => ∃ x ∈ A, x.val < 2)
  have hneg : S.filter (fun A : Finset (Fin n) => ¬ ∃ x ∈ A, x.val < 2) =
      ((Finset.univ : Finset (Fin n)).filter (fun x => 2 ≤ x.val)).powersetCard r := by
    ext A
    simp only [S, Finset.mem_filter, Finset.mem_powersetCard, not_exists, not_and, Nat.not_lt]
    constructor
    · rintro ⟨⟨_, hcard⟩, hall⟩
      exact ⟨fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ x, hall x hx⟩, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨Finset.subset_univ A, hcard⟩, fun x hx => (Finset.mem_filter.1 (hsub hx)).2⟩
  have hS : S.card = Nat.choose n r := by simp [S, Finset.card_powersetCard]
  have hrem : (((Finset.univ : Finset (Fin n)).filter (fun x => 2 ≤ x.val)).powersetCard r).card =
      Nat.choose (n - 2) r := by
    rw [Finset.card_powersetCard, card_filter_val_ge hn]
  rw [hneg, hrem, hS] at hpart
  change (S.filter (fun A => ∃ x ∈ A, x.val < 2)).card = _
  omega

theorem starTwoFamily_noThreeMatching (n r : ℕ) : NoThreeMatching (starTwoFamily n r) := by
  rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩
  simp only [starTwoFamily, Finset.mem_filter] at hA hB hC
  rcases hA.2 with ⟨xA, hxA, hltA⟩
  rcases hB.2 with ⟨xB, hxB, hltB⟩
  rcases hC.2 with ⟨xC, hxC, hltC⟩
  have hneAB : xA.val ≠ xB.val := fun h =>
    Finset.disjoint_left.1 hAB hxA (Fin.ext h ▸ hxB)
  have hneAC : xA.val ≠ xC.val := fun h =>
    Finset.disjoint_left.1 hAC hxA (Fin.ext h ▸ hxC)
  have hneBC : xB.val ≠ xC.val := fun h =>
    Finset.disjoint_left.1 hBC hxB (Fin.ext h ▸ hxC)
  omega

/-- Frankl's shifted family `A_l(n, r) = {A ∈ C([n], r) | |A ∩ {0, …, 3l - 2}| ≥ l}` (`1 ≤ l ≤ r`). -/
def franklA (n r l : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).filter
    (fun A => l ≤ (A.filter (fun x => x.val < 3 * l - 1)).card)

theorem franklA_one_eq_starTwo (n r : ℕ) : franklA n r 1 = starTwoFamily n r := by
  ext A
  simp only [franklA, starTwoFamily, Finset.mem_filter, show 3 * 1 - 1 = 2 by rfl]
  refine and_congr_right fun _ => ?_
  rw [Finset.one_le_card, Finset.Nonempty]
  simp only [Finset.mem_filter]

theorem franklA_self_eq_clique {n r : ℕ} : franklA n r r = cliqueFamily n r := by
  ext A
  simp only [franklA, cliqueFamily, Finset.mem_filter, Finset.mem_powersetCard_univ]
  refine and_congr_right fun hcard => ?_
  constructor
  · intro hle
    have hsub : A.filter (fun x => x.val < 3 * r - 1) ⊆ A := Finset.filter_subset _ _
    have heq : A.filter (fun x => x.val < 3 * r - 1) = A :=
      Finset.eq_of_subset_of_card_le hsub (hcard ▸ hle)
    intro x hx
    have hx' : x ∈ A.filter (fun x => x.val < 3 * r - 1) := heq.symm ▸ hx
    exact (Finset.mem_filter.1 hx').2
  · intro hall
    have heq : A.filter (fun x => x.val < 3 * r - 1) = A :=
      Finset.filter_eq_self.2 hall
    rw [heq, hcard]

theorem franklA_isUniform (n r l : ℕ) : IsUniform r (franklA n r l) := by
  intro A hA
  simp only [franklA, Finset.mem_filter, Finset.mem_powersetCard_univ] at hA
  exact hA.1

theorem franklA_noThreeMatching {n r l : ℕ} (hl : 1 ≤ l) :
    NoThreeMatching (franklA n r l) := by
  rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩
  simp only [franklA, Finset.mem_filter] at hA hB hC
  let P : Fin n → Prop := fun x => x.val < 3 * l - 1
  let Af := A.filter P
  let Bf := B.filter P
  let Cf := C.filter P
  have hdAB : Disjoint Af Bf := hAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdAC : Disjoint Af Cf := hAC.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdBC : Disjoint Bf Cf := hBC.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsub : Af ∪ Bf ∪ Cf ⊆ (Finset.univ : Finset (Fin n)).filter P := by
    intro x hx
    simp only [Af, Bf, Cf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with (⟨_, hP⟩ | ⟨_, hP⟩) | ⟨_, hP⟩ <;> exact hP
  have hAcard : l ≤ Af.card := hA.2
  have hBcard : l ≤ Bf.card := hB.2
  have hCcard : l ≤ Cf.card := hC.2
  have h1 : 3 * l ≤ (Af ∪ Bf ∪ Cf).card := by
    rw [card_union_three_disjoint hdAB hdAC hdBC]
    omega
  have h2 : ((Finset.univ : Finset (Fin n)).filter P).card ≤ 3 * l - 1 := by
    by_cases hle : 3 * l - 1 ≤ n
    · rw [card_filter_val_lt hle]
    · have hle_n : ((Finset.univ : Finset (Fin n)).filter P).card ≤ n := by
        simpa using Finset.card_le_univ ((Finset.univ : Finset (Fin n)).filter P)
      omega
  have h3 := Finset.card_le_card hsub
  omega

/-- Two-step Pascal difference identity:
`C(m + 2, r) - C(m, r) = C(m + 1, r - 1) + C(m, r - 1)` for `r ≥ 1`. -/
theorem choose_add_two_sub_choose (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    Nat.choose (m + 2) r - Nat.choose m r =
      Nat.choose (m + 1) (r - 1) + Nat.choose m (r - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
  have h1 : Nat.choose (m + 2) (k + 1) = Nat.choose (m + 1) k + Nat.choose (m + 1) (k + 1) :=
    Nat.choose_succ_succ (m + 1) k
  have h2 : Nat.choose (m + 1) (k + 1) = Nat.choose m k + Nat.choose m (k + 1) :=
    Nat.choose_succ_succ m k
  change Nat.choose (m + 2) (k + 1) - Nat.choose m (k + 1) =
    Nat.choose (m + 1) k + Nat.choose m k
  omega

/-- Key binomial identity `C(3r - 1, r) = 2 * C(3r - 1, r - 1)` for `r ≥ 1`. -/
theorem choose_three_mul_sub_one {r : ℕ} (hr : 1 ≤ r) :
    Nat.choose (3 * r - 1) r = 2 * Nat.choose (3 * r - 1) (r - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
  have h := Nat.choose_succ_right_eq (3 * (k + 1) - 1) k
  have hsub : 3 * (k + 1) - 1 - k = 2 * (k + 1) := by omega
  rw [hsub] at h
  change Nat.choose (3 * (k + 1) - 1) (k + 1) = 2 * Nat.choose (3 * (k + 1) - 1) k
  have h' : Nat.choose (3 * (k + 1) - 1) (k + 1) * (k + 1) =
      (2 * Nat.choose (3 * (k + 1) - 1) k) * (k + 1) := by linarith
  exact Nat.eq_of_mul_eq_mul_right (by omega) h'

/-- From the pivotal diagonal `n ≥ 3r + 1` onward, the 2-star dominates the `(3r - 1)`-clique:
`C(3r - 1, r) ≤ C(n, r) - C(n - 2, r)`. -/
theorem choose_clique_le_starTwo {r n : ℕ} (hr : 1 ≤ r) (hn : 3 * r + 1 ≤ n) :
    Nat.choose (3 * r - 1) r ≤ Nat.choose n r - Nat.choose (n - 2) r := by
  have hm : 3 * r - 1 ≤ n - 2 := by omega
  have hdiff : Nat.choose n r - Nat.choose (n - 2) r =
      Nat.choose (n - 2 + 1) (r - 1) + Nat.choose (n - 2) (r - 1) := by
    have hn_eq : n = (n - 2) + 2 := by omega
    conv_lhs => rw [hn_eq]
    exact choose_add_two_sub_choose (n - 2) hr
  rw [hdiff, choose_three_mul_sub_one hr]
  have hmono1 : Nat.choose (3 * r - 1) (r - 1) ≤ Nat.choose (n - 2) (r - 1) :=
    Nat.choose_le_choose (r - 1) hm
  have hmono2 : Nat.choose (3 * r - 1) (r - 1) ≤ Nat.choose (n - 2 + 1) (r - 1) :=
    Nat.choose_le_choose (r - 1) (by omega)
  omega

/-- Exact lower bound across all `r ≥ 1` and `n ≥ 3r - 1`: there exists an `r`-uniform
`NoThreeMatching` family on `Fin n` of cardinality `max (C(3r - 1, r)) (C(n, r) - C(n - 2, r))`. -/
theorem exists_extremal_lower_bound {r n : ℕ} (hr : 1 ≤ r) (hn : 3 * r - 1 ≤ n) :
    ∃ F : Finset (Finset (Fin n)),
      IsUniform r F ∧ NoThreeMatching F ∧
      F.card = max (Nat.choose (3 * r - 1) r) (Nat.choose n r - Nat.choose (n - 2) r) := by
  have hn2 : 2 ≤ n := by omega
  by_cases hcmp : Nat.choose (3 * r - 1) r ≤ Nat.choose n r - Nat.choose (n - 2) r
  · refine ⟨starTwoFamily n r, starTwoFamily_isUniform n r, starTwoFamily_noThreeMatching n r, ?_⟩
    rw [starTwoFamily_card hn2, max_eq_right hcmp]
  · refine ⟨cliqueFamily n r, cliqueFamily_isUniform n r, cliqueFamily_noThreeMatching hr, ?_⟩
    rw [cliqueFamily_card hn, max_eq_left (by omega)]

theorem exists_lower_bound_15_5 :
    ∃ F : Finset (Finset (Fin 15)), IsUniform 5 F ∧ NoThreeMatching F ∧ F.card = 2002 := by
  rcases exists_extremal_lower_bound (r := 5) (n := 15) (by omega) (by omega) with ⟨F, h1, h2, h3⟩
  have hval : max (Nat.choose (3 * 5 - 1) 5) (Nat.choose 15 5 - Nat.choose (15 - 2) 5) = 2002 := by
    decide
  exact ⟨F, h1, h2, h3.trans hval⟩

theorem exists_lower_bound_16_5 :
    ∃ F : Finset (Finset (Fin 16)), IsUniform 5 F ∧ NoThreeMatching F ∧ F.card = 2366 := by
  rcases exists_extremal_lower_bound (r := 5) (n := 16) (by omega) (by omega) with ⟨F, h1, h2, h3⟩
  have hval : max (Nat.choose (3 * 5 - 1) 5) (Nat.choose 16 5 - Nat.choose (16 - 2) 5) = 2366 := by
    decide
  exact ⟨F, h1, h2, h3.trans hval⟩

theorem exists_lower_bound_ge_16_5 {n : ℕ} (hn : 16 ≤ n) :
    ∃ F : Finset (Finset (Fin n)),
      IsUniform 5 F ∧ NoThreeMatching F ∧ F.card = Nat.choose n 5 - Nat.choose (n - 2) 5 := by
  refine ⟨starTwoFamily n 5, starTwoFamily_isUniform n 5, starTwoFamily_noThreeMatching n 5, ?_⟩
  exact starTwoFamily_card (by omega)

/-! ## 3. Frankl Left-Shifting (`shift`, `IsShifted`, `exists_shifted_same_card`) -/

/-- Swap coordinates `i` and `j` inside a subset `A : Finset (Fin n)`. -/
def swapSet {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  A.map (Equiv.swap i j).toEmbedding

theorem swapSet_involutive {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) :
    swapSet i j (swapSet i j A) = A := by
  ext x
  simp [swapSet]

theorem swapSet_card {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) :
    (swapSet i j A).card = A.card := by
  simp [swapSet]

theorem swapSet_disjoint_iff {n : ℕ} (i j : Fin n) (A B : Finset (Fin n)) :
    Disjoint (swapSet i j A) (swapSet i j B) ↔ Disjoint A B := by
  simp [swapSet, Finset.disjoint_map]

theorem swapSet_eq_insert_erase {n : ℕ} {i j : Fin n} {A : Finset (Fin n)}
    (hj : j ∈ A) (hi : i ∉ A) :
    swapSet i j A = insert i (A.erase j) := by
  ext x
  simp only [swapSet, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨a, ha, rfl⟩
    by_cases haj : a = j
    · subst haj; simp
    · right
      have hai : a ≠ i := fun h => hi (h ▸ ha)
      rw [Equiv.swap_apply_of_ne_of_ne hai haj]
      exact ⟨haj, ha⟩
  · rintro (rfl | ⟨hxj, hx⟩)
    · exact ⟨j, hj, Equiv.swap_apply_right x j⟩
    · have hxi : x ≠ i := fun h => hi (h ▸ hx)
      exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxi hxj⟩

theorem swapSet_eq_self_of_iff {n : ℕ} {i j : Fin n} {A : Finset (Fin n)}
    (hiff : i ∈ A ↔ j ∈ A) : swapSet i j A = A := by
  ext x
  simp only [swapSet, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a, ha, rfl⟩
    by_cases hai : a = i
    · subst hai; rw [Equiv.swap_apply_left]; exact hiff.1 ha
    · by_cases haj : a = j
      · subst haj; rw [Equiv.swap_apply_right]; exact hiff.2 ha
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj]; exact ha
  · intro hx
    refine ⟨Equiv.swap i j x, ?_, Equiv.swap_apply_self i j x⟩
    by_cases hxi : x = i
    · subst hxi; rw [Equiv.swap_apply_left]; exact hiff.1 hx
    · by_cases hxj : x = j
      · subst hxj; rw [Equiv.swap_apply_right]; exact hiff.2 hx
      · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]; exact hx

/-- Single-edge `(i, j)`-compression: replaces `j ∈ A` by `i ∉ A`, else leaves `A` unchanged. -/
def shiftSet {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A

theorem shiftSet_eq_swapSet {n : ℕ} {i j : Fin n} {A : Finset (Fin n)}
    (hj : j ∈ A) (hi : i ∉ A) : shiftSet i j A = swapSet i j A := by
  simp [shiftSet, hj, hi, swapSet_eq_insert_erase (i := i) (j := j) hj hi]

theorem shiftSet_card {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) :
    (shiftSet i j A).card = A.card := by
  by_cases h : j ∈ A ∧ i ∉ A
  · rw [shiftSet_eq_swapSet h.1 h.2, swapSet_card]
  · simp [shiftSet, h]

/-- Member-level Frankl compression inside `F`: compress `A` to `shiftSet i j A` unless
`shiftSet i j A` is already in `F`. -/
def shiftMember {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Finset (Fin n) :=
  if shiftSet i j A ∈ F then A else shiftSet i j A

/-- Frankl `(i, j)`-compression of a hypergraph `F`. -/
def shift {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.image (shiftMember i j F)

theorem shiftMember_card {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n)))
    (A : Finset (Fin n)) : (shiftMember i j F A).card = A.card := by
  unfold shiftMember
  split
  · rfl
  · exact shiftSet_card i j A

theorem shiftMember_injOn {n : ℕ} (i j : Fin n)
    (F : Finset (Finset (Fin n))) : Set.InjOn (shiftMember i j F) F := by
  intro A hA B hB heq
  rw [Finset.mem_coe] at hA hB
  unfold shiftMember at heq
  split at heq <;> split at heq
  · exact heq
  · rename_i hAF hBF
    exfalso; apply hBF
    rw [← heq]
    exact hA
  · rename_i hAF hBF
    exfalso; apply hAF
    rw [heq]
    exact hB
  · rename_i hAF hBF
    have hAc : j ∈ A ∧ i ∉ A := by
      by_contra hc
      simp only [shiftSet, hc, ↓reduceIte] at hAF
      exact hAF hA
    have hBc : j ∈ B ∧ i ∉ B := by
      by_contra hc
      simp only [shiftSet, hc, ↓reduceIte] at hBF
      exact hBF hB
    rw [shiftSet_eq_swapSet hAc.1 hAc.2, shiftSet_eq_swapSet hBc.1 hBc.2] at heq
    have := congrArg (swapSet i j) heq
    simpa [swapSet_involutive] using this

/-- `shift i j F` preserves `r`-uniformity. -/
theorem shift_isUniform {r n : ℕ} (i j : Fin n) {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) : IsUniform r (shift i j F) := by
  intro X hX
  rcases Finset.mem_image.1 hX with ⟨A, hA, rfl⟩
  rw [shiftMember_card, hF A hA]

/-- `shift i j F` preserves cardinality. -/
theorem shift_card {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) :
    (shift i j F).card = F.card :=
  Finset.card_image_of_injOn (shiftMember_injOn i j F)

/-- Total coordinate weight `∑_{A ∈ F} ∑_{x ∈ A} x.val`. -/
def familyWeight {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ A ∈ F, ∑ x ∈ A, x.val

theorem setWeight_shiftSet_lt {n : ℕ} {i j : Fin n} (hij : i.val < j.val)
    {A : Finset (Fin n)} (hj : j ∈ A) (hi : i ∉ A) :
    (∑ x ∈ shiftSet i j A, x.val) < ∑ x ∈ A, x.val := by
  have h1 : shiftSet i j A = insert i (A.erase j) := by simp [shiftSet, hj, hi]
  have hi_er : i ∉ A.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  rw [h1, Finset.sum_insert hi_er]
  have hsumA : (∑ x ∈ A.erase j, x.val) + j.val = ∑ x ∈ A, x.val :=
    Finset.sum_erase_add A (fun x => x.val) hj
  omega

/-- Whenever `i < j` and `shift i j F ≠ F`, `shift i j F` has strictly smaller total weight. -/
theorem familyWeight_shift_lt {n : ℕ} {i j : Fin n} (hij : i.val < j.val)
    {F : Finset (Finset (Fin n))} (hne : shift i j F ≠ F) :
    familyWeight (shift i j F) < familyWeight F := by
  unfold familyWeight shift
  rw [Finset.sum_image (shiftMember_injOn i j F)]
  apply Finset.sum_lt_sum
  · intro A _
    unfold shiftMember
    split
    · exact le_rfl
    · by_cases hc : j ∈ A ∧ i ∉ A
      · exact Nat.le_of_lt (setWeight_shiftSet_lt hij hc.1 hc.2)
      · simp [shiftSet, hc]
  · by_contra hall
    push Not at hall
    apply hne
    unfold shift
    have heq : ∀ A ∈ F, shiftMember i j F A = A := by
      intro A hA
      have hle := hall A hA
      unfold shiftMember at hle ⊢
      split at hle
      · rename_i h; simp [h]
      · rename_i h
        by_cases hc : j ∈ A ∧ i ∉ A
        · exact absurd (setWeight_shiftSet_lt hij hc.1 hc.2) (by omega)
        · simp [shiftSet, hc]
    calc
      F.image (shiftMember i j F) = F.image id := Finset.image_congr heq
      _ = F := Finset.image_id

theorem mem_shift_not_mem {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {F : Finset (Finset (Fin n))} {X : Finset (Fin n)}
    (hX : X ∈ shift i j F) (hnotF : X ∉ F) :
    i ∈ X ∧ j ∉ X ∧ swapSet i j X ∈ F := by
  rcases Finset.mem_image.1 hX with ⟨A, hA, hmem⟩
  unfold shiftMember at hmem
  split at hmem
  · subst hmem; exact absurd hA hnotF
  · rename_i hAsnot
    have hc : j ∈ A ∧ i ∉ A := by
      by_contra hnc
      simp only [shiftSet, hnc, ↓reduceIte] at hAsnot
      exact hAsnot hA
    rw [shiftSet_eq_swapSet hc.1 hc.2] at hmem
    subst hmem
    refine ⟨?_, ?_, ?_⟩
    · rw [swapSet_eq_insert_erase hc.1 hc.2]
      exact Finset.mem_insert_self i _
    · rw [swapSet_eq_insert_erase hc.1 hc.2]
      simp [hij.symm]
    · simpa [swapSet_involutive] using hA

theorem mem_shift_of_j_not_i {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {F : Finset (Finset (Fin n))} {X : Finset (Fin n)}
    (hX : X ∈ shift i j F) (hi : i ∉ X) (hj : j ∈ X) :
    X ∈ F ∧ swapSet i j X ∈ F := by
  by_cases hXF : X ∈ F
  · refine ⟨hXF, ?_⟩
    rcases Finset.mem_image.1 hX with ⟨A, hA, hmem⟩
    unfold shiftMember at hmem
    split at hmem
    · rename_i hAsF
      subst hmem
      rwa [← shiftSet_eq_swapSet hj hi]
    · rename_i hAsnot
      have hc : j ∈ A ∧ i ∉ A := by
        by_contra hnc
        simp only [shiftSet, hnc, ↓reduceIte] at hAsnot
        exact hAsnot hA
      rw [shiftSet_eq_swapSet hc.1 hc.2, swapSet_eq_insert_erase hc.1 hc.2] at hmem
      have hiX : i ∈ X := hmem ▸ Finset.mem_insert_self i _
      exact absurd hiX hi
  · rcases mem_shift_not_mem hij hX hXF with ⟨hiX, _, _⟩
    exact absurd hiX hi

/-- **Frankl's Shifting Theorem (`ν ≤ 2`):** coordinate compression preserves `NoThreeMatching`. -/
theorem shift_noThreeMatching {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {F : Finset (Finset (Fin n))} (hF : NoThreeMatching F) :
    NoThreeMatching (shift i j F) := by
  rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩
  suffices haux : ∀ X Y Z : Finset (Fin n),
      X ∈ shift i j F → Y ∈ shift i j F → Z ∈ shift i j F →
      Disjoint X Y → Disjoint X Z → Disjoint Y Z →
      X ∉ F → False by
    by_cases hAF : A ∈ F
    · by_cases hBF : B ∈ F
      · by_cases hCF : C ∈ F
        · exact hF ⟨A, hAF, B, hBF, C, hCF, hAB, hAC, hBC⟩
        · exact haux C A B hC hA hB hAC.symm hBC.symm hAB hCF
      · exact haux B A C hB hA hC hAB.symm hBC hAC hBF
    · exact haux A B C hA hB hC hAB hAC hBC hAF
  intro X Y Z hX hY hZ hXY hXZ hYZ hXnotF
  rcases mem_shift_not_mem hij hX hXnotF with ⟨hiX, _, hXswap⟩
  have hiY : i ∉ Y := Finset.disjoint_left.1 hXY hiX
  have hiZ : i ∉ Z := Finset.disjoint_left.1 hXZ hiX
  have hYF : Y ∈ F := by
    by_contra hYn
    exact hiY (mem_shift_not_mem hij hY hYn).1
  have hZF : Z ∈ F := by
    by_contra hZn
    exact hiZ (mem_shift_not_mem hij hZ hZn).1
  by_cases hjY : j ∈ Y
  · have hjZ : j ∉ Z := Finset.disjoint_left.1 hYZ hjY
    have hYswap : swapSet i j Y ∈ F := (mem_shift_of_j_not_i hij hY hiY hjY).2
    have hZswap : swapSet i j Z = Z :=
      swapSet_eq_self_of_iff ⟨fun h => absurd h hiZ, fun h => absurd h hjZ⟩
    exact hF ⟨swapSet i j X, hXswap, swapSet i j Y, hYswap, swapSet i j Z, hZswap.symm ▸ hZF,
      (swapSet_disjoint_iff i j X Y).2 hXY,
      (swapSet_disjoint_iff i j X Z).2 hXZ,
      (swapSet_disjoint_iff i j Y Z).2 hYZ⟩
  · by_cases hjZ : j ∈ Z
    · have hZswap : swapSet i j Z ∈ F := (mem_shift_of_j_not_i hij hZ hiZ hjZ).2
      have hYswap : swapSet i j Y = Y :=
        swapSet_eq_self_of_iff ⟨fun h => absurd h hiY, fun h => absurd h hjY⟩
      exact hF ⟨swapSet i j X, hXswap, swapSet i j Y, hYswap.symm ▸ hYF, swapSet i j Z, hZswap,
        (swapSet_disjoint_iff i j X Y).2 hXY,
        (swapSet_disjoint_iff i j X Z).2 hXZ,
        (swapSet_disjoint_iff i j Y Z).2 hYZ⟩
    · have hYswap : swapSet i j Y = Y :=
        swapSet_eq_self_of_iff ⟨fun h => absurd h hiY, fun h => absurd h hjY⟩
      have hZswap : swapSet i j Z = Z :=
        swapSet_eq_self_of_iff ⟨fun h => absurd h hiZ, fun h => absurd h hjZ⟩
      exact hF ⟨swapSet i j X, hXswap, swapSet i j Y, hYswap.symm ▸ hYF, swapSet i j Z,
        hZswap.symm ▸ hZF,
        (swapSet_disjoint_iff i j X Y).2 hXY,
        (swapSet_disjoint_iff i j X Z).2 hXZ,
        (swapSet_disjoint_iff i j Y Z).2 hYZ⟩

/-- A hypergraph `F` on `Fin n` is left-shifted if `shift i j F = F` for all `i < j`. -/
def IsShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ i j : Fin n, i.val < j.val → shift i j F = F

theorem isShifted_iff_mem_shiftSet {n : ℕ} (F : Finset (Finset (Fin n))) :
    IsShifted F ↔
      ∀ A ∈ F, ∀ i j : Fin n, i.val < j.val → j ∈ A → i ∉ A → insert i (A.erase j) ∈ F := by
  constructor
  · intro hsh A hA i j hij hj hi
    by_contra hnot
    have hnot' : shiftSet i j A ∉ F := by simpa [shiftSet, hj, hi] using hnot
    have hmem : shiftSet i j A ∈ shift i j F := by
      refine Finset.mem_image.2 ⟨A, hA, ?_⟩
      simp [shiftMember, hnot']
    rw [hsh i j hij] at hmem
    exact hnot' hmem
  · intro hall i j hij
    ext X
    constructor
    · intro hX
      rcases Finset.mem_image.1 hX with ⟨A, hA, rfl⟩
      unfold shiftMember
      split
      · exact hA
      · rename_i hnot
        by_cases hc : j ∈ A ∧ i ∉ A
        · have hmem := hall A hA i j hij hc.1 hc.2
          have : shiftSet i j A ∈ F := by simpa [shiftSet, hc.1, hc.2] using hmem
          exact absurd this hnot
        · simpa [shiftSet, hc] using hA
    · intro hX
      refine Finset.mem_image.2 ⟨X, hX, ?_⟩
      unfold shiftMember
      by_cases hc : j ∈ X ∧ i ∉ X
      · have hmem : shiftSet i j X ∈ F := by
          simpa [shiftSet, hc.1, hc.2] using hall X hX i j hij hc.1 hc.2
        simp [hmem]
      · have hself : shiftSet i j X = X := by simp [shiftSet, hc]
        simp [hself, hX]

theorem filter_lt_card_le_insert_erase {n : ℕ} {i j : Fin n} (hij : i.val < j.val)
    {A : Finset (Fin n)} (hj : j ∈ A) (hi : i ∉ A) (m : ℕ) :
    (A.filter (fun x => x.val < m)).card ≤
      ((insert i (A.erase j)).filter (fun x => x.val < m)).card := by
  have hi_er : i ∉ A.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  by_cases hjm : j.val < m
  · have him : i.val < m := Nat.lt_trans hij hjm
    have h1 : (insert i (A.erase j)).filter (fun x => x.val < m) =
        insert i ((A.erase j).filter (fun x => x.val < m)) := by
      simp [Finset.filter_insert, him]
    have h2 : A.filter (fun x => x.val < m) =
        insert j ((A.erase j).filter (fun x => x.val < m)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hxm⟩
        by_cases hxj : x = j
        · exact Or.inl hxj
        · exact Or.inr ⟨⟨hxj, hx⟩, hxm⟩
      · rintro (rfl | ⟨⟨_, hx⟩, hxm⟩)
        · exact ⟨hj, hjm⟩
        · exact ⟨hx, hxm⟩
    have hinot : i ∉ (A.erase j).filter (fun x => x.val < m) :=
      fun h => hi_er (Finset.mem_filter.1 h).1
    have hjnot : j ∉ (A.erase j).filter (fun x => x.val < m) :=
      fun h => (Finset.mem_erase.1 (Finset.mem_filter.1 h).1).1 rfl
    rw [h1, h2, Finset.card_insert_of_notMem hinot, Finset.card_insert_of_notMem hjnot]
  · have hsub : A.filter (fun x => x.val < m) ⊆
        (insert i (A.erase j)).filter (fun x => x.val < m) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hx ⊢
      refine ⟨?_, hx.2⟩
      right
      refine ⟨?_, hx.1⟩
      rintro rfl
      exact hjm hx.2
    exact Finset.card_le_card hsub

theorem franklA_isShifted (n r l : ℕ) : IsShifted (franklA n r l) := by
  rw [isShifted_iff_mem_shiftSet]
  intro A hA i j hij hj hi
  simp only [franklA, Finset.mem_filter, Finset.mem_powersetCard_univ] at hA ⊢
  have hi_er : i ∉ A.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  refine ⟨?_, le_trans hA.2 (filter_lt_card_le_insert_erase hij hj hi (3 * l - 1))⟩
  rw [Finset.card_insert_of_notMem hi_er, Finset.card_erase_of_mem hj, hA.1]
  exact Nat.sub_add_cancel (hA.1 ▸ Finset.card_pos.2 ⟨j, hj⟩)

theorem starTwoFamily_isShifted (n r : ℕ) : IsShifted (starTwoFamily n r) := by
  rw [← franklA_one_eq_starTwo]
  exact franklA_isShifted n r 1

theorem cliqueFamily_isShifted (n r : ℕ) : IsShifted (cliqueFamily n r) := by
  rw [← franklA_self_eq_clique]
  exact franklA_isShifted n r r

/-- **Existence of Left-Shifted Extremals:** every `r`-uniform `NoThreeMatching` family `F`
on `Fin n` admits a left-shifted `r`-uniform `NoThreeMatching` family `F'` on `Fin n`
with `F'.card = F.card`. -/
theorem exists_shifted_same_card {r n : ℕ} (F : Finset (Finset (Fin n)))
    (hU : IsUniform r F) (hN : NoThreeMatching F) :
    ∃ F' : Finset (Finset (Fin n)),
      IsShifted F' ∧ IsUniform r F' ∧ NoThreeMatching F' ∧ F'.card = F.card := by
  suffices h : ∀ w : ℕ, ∀ G : Finset (Finset (Fin n)),
      familyWeight G ≤ w → IsUniform r G → NoThreeMatching G →
      ∃ F' : Finset (Finset (Fin n)),
        IsShifted F' ∧ IsUniform r F' ∧ NoThreeMatching F' ∧ F'.card = G.card by
    exact h (familyWeight F) F le_rfl hU hN
  intro w
  induction w with
  | zero =>
    intro G hw hUG hNG
    by_cases hsh : IsShifted G
    · exact ⟨G, hsh, hUG, hNG, rfl⟩
    · unfold IsShifted at hsh
      push Not at hsh
      rcases hsh with ⟨i, j, hij, hne⟩
      have hlt := familyWeight_shift_lt hij hne
      omega
  | succ w ih =>
    intro G hw hUG hNG
    by_cases hsh : IsShifted G
    · exact ⟨G, hsh, hUG, hNG, rfl⟩
    · unfold IsShifted at hsh
      push Not at hsh
      rcases hsh with ⟨i, j, hij, hne⟩
      have hij_ne : i ≠ j := fun h => by subst h; omega
      have hlt := familyWeight_shift_lt hij hne
      rcases ih (shift i j G) (by omega) (shift_isUniform i j hUG)
        (shift_noThreeMatching hij_ne hNG) with ⟨F', hsh', hU', hN', hcard'⟩
      exact ⟨F', hsh', hU', hN', hcard'.trans (shift_card i j G)⟩

/-! ## 4. Kleitman's `n = 3r` Theorem (`kleitman_3r`) -/

/-- Exact binomial identity `2 * C(3r, r) = 3 * C(3r - 1, r)` for all `r ≥ 1`. -/
theorem two_mul_choose_three_mul {r : ℕ} (hr : 1 ≤ r) :
    2 * Nat.choose (3 * r) r = 3 * Nat.choose (3 * r - 1) r := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
  have h1 : 3 * (k + 1) = (3 * (k + 1) - 1) + 1 := by omega
  have h2 : Nat.choose (3 * (k + 1)) (k + 1) =
      Nat.choose (3 * (k + 1) - 1) k + Nat.choose (3 * (k + 1) - 1) (k + 1) := by
    conv_lhs => rw [h1]
    exact Nat.choose_succ_succ (3 * (k + 1) - 1) k
  have h3 : Nat.choose (3 * (k + 1) - 1) (k + 1) = 2 * Nat.choose (3 * (k + 1) - 1) k :=
    choose_three_mul_sub_one (r := k + 1) (by omega)
  change 2 * Nat.choose (3 * (k + 1)) (k + 1) = 3 * Nat.choose (3 * (k + 1) - 1) (k + 1)
  omega

/-- **Kleitman's `n = 3r` Theorem:** on `Fin (3r)` (`r ≥ 1`), every `r`-uniform `NoThreeMatching`
family `F` satisfies `F.card ≤ Nat.choose (3 * r - 1) r`. -/
theorem kleitman_3r {r : ℕ} (hr : 1 ≤ r) (F : Finset (Finset (Fin (3 * r))))
    (hU : IsUniform r F) (hN : NoThreeMatching F) :
    F.card ≤ Nat.choose (3 * r - 1) r := by
  let U : Finset (Fin (3 * r)) := Finset.univ
  let R : Finset (Finset (Fin (3 * r))) := U.powersetCard r
  let P : Finset (Finset (Fin (3 * r)) × Finset (Fin (3 * r))) :=
    R.biUnion (fun A => ((U \ A).powersetCard r).map
      ⟨fun B => (A, B), fun _ _ h => Prod.mk.inj h |>.2⟩)
  have hmemP : ∀ p : Finset (Fin (3 * r)) × Finset (Fin (3 * r)),
      p ∈ P ↔ p.1.card = r ∧ p.2.card = r ∧ Disjoint p.1 p.2 := by
    rintro ⟨A, B⟩
    simp only [P, R, U, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_map,
      Finset.subset_sdiff]
    constructor
    · rintro ⟨A', ⟨_, hA'⟩, B', ⟨⟨_, hd⟩, hB'⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨hA', hB', hd.symm⟩
    · rintro ⟨hA, hB, hd⟩
      exact ⟨A, ⟨Finset.subset_univ A, hA⟩, B, ⟨⟨Finset.subset_univ B, hd.symm⟩, hB⟩, rfl⟩
  have hcard_sdiff : ∀ A : Finset (Fin (3 * r)), A.card = r → (U \ A).card = 2 * r := by
    intro A hA
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hA]
    omega
  have hP_card : P.card = Nat.choose (3 * r) r * Nat.choose (2 * r) r := by
    have hd : (R : Set (Finset (Fin (3 * r)))).PairwiseDisjoint
        (fun A => ((U \ A).powersetCard r).map
          ⟨fun B => (A, B), fun _ _ h => Prod.mk.inj h |>.2⟩) := by
      intro A₁ _ A₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    rw [Finset.card_biUnion hd]
    have hconst : ∀ A ∈ R, (((U \ A).powersetCard r).map
        ⟨fun B => (A, B), fun _ _ h => Prod.mk.inj h |>.2⟩).card = Nat.choose (2 * r) r := by
      intro A hA
      rw [Finset.card_map, Finset.card_powersetCard,
        hcard_sdiff A (Finset.mem_powersetCard.1 hA).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    simp [R, U, Finset.card_powersetCard]
  let P1 := P.filter (fun p => p.1 ∈ F)
  let P2 := P.filter (fun p => p.2 ∈ F)
  let compl : Finset (Fin (3 * r)) × Finset (Fin (3 * r)) → Finset (Fin (3 * r)) :=
    fun p => U \ (p.1 ∪ p.2)
  let P3 := P.filter (fun p => compl p ∈ F)
  have hP1_card : P1.card = F.card * Nat.choose (2 * r) r := by
    have hP1_eq : P1 = F.biUnion (fun A => ((U \ A).powersetCard r).map
        ⟨fun B => (A, B), fun _ _ h => Prod.mk.inj h |>.2⟩) := by
      ext ⟨A, B⟩
      simp only [P1, U, Finset.mem_filter, hmemP, Finset.mem_biUnion, Finset.mem_map,
        Finset.mem_powersetCard, Finset.subset_sdiff]
      constructor
      · rintro ⟨⟨_, hB, hd⟩, hAF⟩
        exact ⟨A, hAF, B, ⟨⟨Finset.subset_univ B, hd.symm⟩, hB⟩, rfl⟩
      · rintro ⟨A', hA'F, B', ⟨⟨_, hd⟩, hB'⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨hU A' hA'F, hB', hd.symm⟩, hA'F⟩
    have hd : (F : Set (Finset (Fin (3 * r)))).PairwiseDisjoint
        (fun A => ((U \ A).powersetCard r).map
          ⟨fun B => (A, B), fun _ _ h => Prod.mk.inj h |>.2⟩) := by
      intro A₁ _ A₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    rw [hP1_eq, Finset.card_biUnion hd]
    have hconst : ∀ A ∈ F, (((U \ A).powersetCard r).map
        ⟨fun B => (A, B), fun _ _ h => Prod.mk.inj h |>.2⟩).card = Nat.choose (2 * r) r := by
      intro A hA
      rw [Finset.card_map, Finset.card_powersetCard, hcard_sdiff A (hU A hA)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hP2_card : P2.card = P1.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro ⟨A, B⟩ hp
      simp only [P2, P1, Finset.mem_filter, hmemP] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · intro ⟨A₁, B₁⟩ _ ⟨A₂, B₂⟩ _ h
      cases h; rfl
    · intro ⟨A, B⟩ hp
      refine ⟨(B, A), ?_, rfl⟩
      simp only [P2, P1, Finset.mem_filter, hmemP] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
  have hcompl_props : ∀ p ∈ P,
      (compl p).card = r ∧ Disjoint p.1 (compl p) ∧ Disjoint p.2 (compl p) ∧
      U \ (compl p ∪ p.2) = p.1 := by
    rintro ⟨A, B⟩ hp
    rcases (hmemP (A, B)).1 hp with ⟨hA, hB, hdAB⟩
    have hAB_card : (A ∪ B).card = 2 * r := by
      rw [Finset.card_union_of_disjoint hdAB, hA, hB]; omega
    have hc_card : (U \ (A ∪ B)).card = r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hAB_card]
      omega
    have hd1 : Disjoint A (U \ (A ∪ B)) :=
      Finset.disjoint_left.2 fun x hxA hxC =>
        (Finset.mem_sdiff.1 hxC).2 (Finset.mem_union_left B hxA)
    have hd2 : Disjoint B (U \ (A ∪ B)) :=
      Finset.disjoint_left.2 fun x hxB hxC =>
        (Finset.mem_sdiff.1 hxC).2 (Finset.mem_union_right A hxB)
    have hinv : U \ ((U \ (A ∪ B)) ∪ B) = A := by
      ext x
      simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        by_contra hxA
        by_cases hxB : x ∈ B
        · exact h (Or.inr hxB)
        · exact h (Or.inl (by simp [hxA, hxB]))
      · intro hxA
        rintro (h1 | h2)
        · exact h1 (Or.inl hxA)
        · exact Finset.disjoint_left.1 hdAB hxA h2
    exact ⟨hc_card, hd1, hd2, hinv⟩
  have hP3_card : P3.card = P1.card := by
    apply Finset.card_bij (fun p _ => (compl p, p.2))
    · intro ⟨A, B⟩ hp
      simp only [P3, Finset.mem_filter] at hp
      rcases hcompl_props (A, B) hp.1 with ⟨hcc, _, hd2, _⟩
      rcases (hmemP (A, B)).1 hp.1 with ⟨_, hB, _⟩
      simp only [P1, Finset.mem_filter, hmemP]
      exact ⟨⟨hcc, hB, hd2.symm⟩, hp.2⟩
    · intro ⟨A₁, B₁⟩ hp1 ⟨A₂, B₂⟩ hp2 heq
      simp only [P3, Finset.mem_filter] at hp1 hp2
      have hB : B₁ = B₂ := (Prod.mk.inj heq).2
      subst hB
      have hcEq : compl (A₁, B₁) = compl (A₂, B₁) := (Prod.mk.inj heq).1
      have hinv1 := (hcompl_props (A₁, B₁) hp1.1).2.2.2
      have hinv2 := (hcompl_props (A₂, B₁) hp2.1).2.2.2
      exact Prod.ext (by rw [← hinv1, hcEq, hinv2]) rfl
    · intro ⟨A, B⟩ hp
      simp only [P1, Finset.mem_filter] at hp
      rcases hcompl_props (A, B) hp.1 with ⟨hcc, _, hd2, hinv⟩
      rcases (hmemP (A, B)).1 hp.1 with ⟨_, hB, _⟩
      have hp' : (compl (A, B), B) ∈ P := (hmemP _).2 ⟨hcc, hB, hd2.symm⟩
      refine ⟨(compl (A, B), B), ?_, ?_⟩
      · simp only [P3, Finset.mem_filter]
        exact ⟨hp', by simpa [compl] using hinv.symm ▸ hp.2⟩
      · exact Prod.ext hinv rfl
  have hsum_eq : P1.card + P2.card + P3.card =
      ∑ p ∈ P, ((if p.1 ∈ F then 1 else 0) + (if p.2 ∈ F then 1 else 0) +
        (if compl p ∈ F then 1 else 0)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, P1, P2, P3]
  have hpointwise : ∀ p ∈ P,
      (if p.1 ∈ F then 1 else 0) + (if p.2 ∈ F then 1 else 0) +
        (if compl p ∈ F then 1 else 0) ≤ 2 := by
    intro p hp
    by_cases h1 : p.1 ∈ F <;> by_cases h2 : p.2 ∈ F <;> by_cases h3 : compl p ∈ F
    · exfalso
      rcases (hmemP p).1 hp with ⟨_, _, hd12⟩
      rcases hcompl_props p hp with ⟨_, hd13, hd23, _⟩
      exact hN ⟨p.1, h1, p.2, h2, compl p, h3, hd12, hd13, hd23⟩
    all_goals simp [h1, h2, h3]
  have hle : P1.card + P2.card + P3.card ≤ 2 * P.card := by
    rw [hsum_eq]
    calc
      ∑ p ∈ P, ((if p.1 ∈ F then 1 else 0) + (if p.2 ∈ F then 1 else 0) +
          (if compl p ∈ F then 1 else 0)) ≤ ∑ _p ∈ P, 2 := Finset.sum_le_sum hpointwise
      _ = 2 * P.card := by simp [Finset.sum_const, Nat.mul_comm]
  rw [hP2_card, hP3_card, hP1_card, hP_card] at hle
  have hpos : 0 < Nat.choose (2 * r) r := Nat.choose_pos (by omega)
  have h32 : 3 * F.card * Nat.choose (2 * r) r ≤
      (2 * Nat.choose (3 * r) r) * Nat.choose (2 * r) r := by linarith
  have hcancel : 3 * F.card ≤ 2 * Nat.choose (3 * r) r :=
    Nat.le_of_mul_le_mul_right h32 hpos
  rw [two_mul_choose_three_mul hr] at hcancel
  omega

/-- Exactness of Kleitman's `n = 3r` bound: `cliqueFamily (3 * r) r` attains `C(3r - 1, r)`. -/
theorem kleitman_3r_exact {r : ℕ} (hr : 1 ≤ r) :
    (∀ F : Finset (Finset (Fin (3 * r))),
      IsUniform r F → NoThreeMatching F → F.card ≤ Nat.choose (3 * r - 1) r) ∧
    (∃ F : Finset (Finset (Fin (3 * r))),
      IsUniform r F ∧ NoThreeMatching F ∧ F.card = Nat.choose (3 * r - 1) r) :=
  ⟨fun F hU hN => kleitman_3r hr F hU hN,
   cliqueFamily (3 * r) r,
   cliqueFamily_isUniform (3 * r) r,
   cliqueFamily_noThreeMatching hr,
   cliqueFamily_card (by omega)⟩

/-! ## 5. Pivotal Diagonal Link Reduction (`DiagHolds`, `diagonal_implies_all_n`) -/

/-- Frankl's pivotal diagonal statement `D(r)` at `n = 3r + 1`:
every `r`-uniform `NoThreeMatching` family on `Fin (3r + 1)` has size at most
`C(3r + 1, r) - C(3r - 1, r)`. -/
def DiagHolds (r : ℕ) : Prop :=
  ∀ F : Finset (Finset (Fin (3 * r + 1))),
    IsUniform r F → NoThreeMatching F →
    F.card ≤ Nat.choose (3 * r + 1) r - Nat.choose (3 * r - 1) r

/-- Every `1`-uniform `NoThreeMatching` family on `Fin n` has at most `2` edges. -/
theorem emc_r1_all_n {n : ℕ} (F : Finset (Finset (Fin n)))
    (hU : IsUniform 1 F) (hN : NoThreeMatching F) : F.card ≤ 2 := by
  by_contra hgt
  have h2lt : 2 < F.card := by omega
  rcases Finset.two_lt_card.1 h2lt with ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩
  rcases Finset.card_eq_one.1 (hU A hA) with ⟨a, rfl⟩
  rcases Finset.card_eq_one.1 (hU B hB) with ⟨b, rfl⟩
  rcases Finset.card_eq_one.1 (hU C hC) with ⟨c, rfl⟩
  have hab : a ≠ b := fun h => hAB (h ▸ rfl)
  have hac : a ≠ c := fun h => hAC (h ▸ rfl)
  have hbc : b ≠ c := fun h => hBC (h ▸ rfl)
  exact hN ⟨{a}, hA, {b}, hB, {c}, hC,
    Finset.disjoint_singleton.2 hab,
    Finset.disjoint_singleton.2 hac,
    Finset.disjoint_singleton.2 hbc⟩

/-- **Unconditional `D(1)`:** `DiagHolds 1` (`F.card ≤ 2` on `Fin 4`). -/
theorem diagHolds_1 : DiagHolds 1 := by
  intro F hU hN
  have := emc_r1_all_n F hU hN
  have hval : Nat.choose (3 * 1 + 1) 1 - Nat.choose (3 * 1 - 1) 1 = 2 := by decide
  omega

/-- Link-step recurrence for a shifted `r`-uniform `NoThreeMatching` family on `Fin (m + 1)`
(`r ≥ 2`, `m ≥ 3r - 1`): `F` decomposes into `F₀` (`r`-uniform `NoThreeMatching` on `Fin m`)
and `F₁` (`(r - 1)`-uniform `NoThreeMatching` on `Fin m`) with `F.card = F₀.card + F₁.card`. -/
theorem shifted_link_decomposition {r m : ℕ} (hr : 2 ≤ r) (hm : 3 * r - 1 ≤ m)
    (F : Finset (Finset (Fin (m + 1))))
    (hSh : IsShifted F) (hU : IsUniform r F) (hN : NoThreeMatching F) :
    ∃ (F₀ F₁ : Finset (Finset (Fin m))),
      IsUniform r F₀ ∧ NoThreeMatching F₀ ∧
      IsUniform (r - 1) F₁ ∧ NoThreeMatching F₁ ∧
      F.card = F₀.card + F₁.card := by
  let emb : Fin m ↪ Fin (m + 1) := Fin.castSuccEmb
  let top : Fin (m + 1) := Fin.last m
  let F₀ : Finset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)).powersetCard r).filter (fun B => B.map emb ∈ F)
  let F₁ : Finset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)).powersetCard (r - 1)).filter
      (fun B => insert top (B.map emb) ∈ F)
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
    have htop_val : top.val = m := rfl
    have hemb_val : ∀ x : Fin m, (emb x).val = x.val := fun _ => rfl
    have htop_not_map : ∀ B : Finset (Fin m), top ∉ B.map emb := by
      intro B htop
      rcases Finset.mem_map.1 htop with ⟨x, _, hx⟩
      have h1 : (emb x).val = top.val := congrArg Fin.val hx
      rw [hemb_val, htop_val] at h1
      exact absurd h1 (ne_of_lt x.isLt)
    have hu_not_1 : emb u ∉ insert top (B₁.map emb) := by
      simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
      refine ⟨fun h => ?_, fun x hx heq => ?_⟩
      · have h1 := congrArg Fin.val h
        rw [hemb_val, htop_val] at h1
        exact absurd h1 (ne_of_lt u.isLt)
      · exact hu_not (Finset.mem_union_left _ (Finset.mem_union_left _ (emb.injective heq ▸ hx)))
    have hv_not_2 : emb v ∉ insert top (B₂.map emb) := by
      simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
      refine ⟨fun h => ?_, fun x hx heq => ?_⟩
      · have h1 := congrArg Fin.val h
        rw [hemb_val, htop_val] at h1
        exact absurd h1 (ne_of_lt v.isLt)
      · exact hv_not (Finset.mem_union_left _ (Finset.mem_union_right _ (emb.injective heq ▸ hx)))
    have hE1_in : insert (emb u) (B₁.map emb) ∈ F := by
      have h := hsh_iff (insert top (B₁.map emb)) (Finset.mem_filter.1 hB₁).2
        (emb u) top (by rw [hemb_val, htop_val]; exact u.isLt) (Finset.mem_insert_self _ _) hu_not_1
      rwa [Finset.erase_insert (htop_not_map B₁)] at h
    have hE2_in : insert (emb v) (B₂.map emb) ∈ F := by
      have h := hsh_iff (insert top (B₂.map emb)) (Finset.mem_filter.1 hB₂).2
        (emb v) top (by rw [hemb_val, htop_val]; exact v.isLt) (Finset.mem_insert_self _ _) hv_not_2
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
      refine ⟨fun h => ?_, fun x hx heq => ?_⟩
      · have h1 := congrArg Fin.val h; rw [hemb_val, htop_val] at h1
        exact absurd h1 (ne_of_lt u.isLt)
      · exact hu_not (Finset.mem_union_right _ (emb.injective heq.symm ▸ hx))
    have hdE23 : Disjoint (insert (emb v) (B₂.map emb)) (insert top (B₃.map emb)) := by
      rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      refine ⟨?_, htop_not_map B₂, (Finset.disjoint_map emb).2 hd23⟩
      simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
      refine ⟨fun h => ?_, fun x hx heq => ?_⟩
      · have h1 := congrArg Fin.val h; rw [hemb_val, htop_val] at h1
        exact absurd h1 (ne_of_lt v.isLt)
      · exact hv_not (Finset.mem_union_right _ (emb.injective heq.symm ▸ hx))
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
      have h1 : x.val = m := congrArg Fin.val hx
      exact absurd h1 (ne_of_lt x.isLt)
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
  refine ⟨F₀, F₁, hU₀, hN₀, hU₁, hN₁, ?_⟩
  omega

/-- **Pivotal Diagonal Reduction (`R19-1` / Frankl Prop. 5.2):**
If `DiagHolds j` holds for all `1 ≤ j ≤ K`, then for EVERY `1 ≤ r ≤ K` and EVERY `n ≥ 3r - 1`,
every `r`-uniform `NoThreeMatching` family `F` on `Fin n` satisfies
`F.card ≤ max (Nat.choose (3 * r - 1) r) (Nat.choose n r - Nat.choose (n - 2) r)`. -/
theorem diagonal_implies_all_n {K : ℕ} (hD : ∀ j : ℕ, 1 ≤ j → j ≤ K → DiagHolds j) :
    ∀ r : ℕ, 1 ≤ r → r ≤ K → ∀ n : ℕ, 3 * r - 1 ≤ n →
      ∀ F : Finset (Finset (Fin n)), IsUniform r F → NoThreeMatching F →
        F.card ≤ max (Nat.choose (3 * r - 1) r) (Nat.choose n r - Nat.choose (n - 2) r) := by
  intro r
  induction r with
  | zero =>
    intro hr; omega
  | succ r₀ ihr =>
    intro _ hrK
    by_cases hr0 : r₀ = 0
    · subst hr0
      intro n _ F hU hN
      have h2 := emc_r1_all_n F hU hN
      have hc : Nat.choose (3 * (0 + 1) - 1) (0 + 1) = 2 := by decide
      exact le_trans (hc ▸ h2) (le_max_left _ _)
    · have hr2 : 2 ≤ r₀ + 1 := by omega
      have ih_prev := ihr (by omega) (by omega)
      intro n hn
      suffices hstep : ∀ d : ℕ, ∀ n : ℕ, n = (3 * (r₀ + 1) - 1) + d →
          ∀ F : Finset (Finset (Fin n)), IsUniform (r₀ + 1) F → NoThreeMatching F →
            F.card ≤ max (Nat.choose (3 * (r₀ + 1) - 1) (r₀ + 1))
              (Nat.choose n (r₀ + 1) - Nat.choose (n - 2) (r₀ + 1)) by
        exact hstep (n - (3 * (r₀ + 1) - 1)) n (by omega)
      intro d
      induction d with
      | zero =>
        intro n hn_eq F hU _
        subst hn_eq
        simp only [Nat.add_zero]
        exact le_trans (card_le_choose_of_isUniform hU) (le_max_left _ _)
      | succ d₀ ihd =>
        cases d₀ with
        | zero =>
          intro n hn_eq F hU hN
          have hn3 : n = 3 * (r₀ + 1) := by omega
          subst hn3
          exact le_trans (kleitman_3r (by omega) F hU hN) (le_max_left _ _)
        | succ d₁ =>
          cases d₁ with
          | zero =>
            intro n hn_eq F hU hN
            have hn31 : n = 3 * (r₀ + 1) + 1 := by omega
            subst hn31
            exact le_trans (hD (r₀ + 1) (by omega) hrK F hU hN) (le_max_right _ _)
          | succ d₂ =>
            intro n hn_eq F hU hN
            let m : ℕ := (3 * (r₀ + 1) - 1) + (d₂ + 2)
            have hnm : n = m + 1 := by omega
            subst hnm
            have hm_ge : 3 * (r₀ + 1) + 1 ≤ m := by omega
            rcases exists_shifted_same_card F hU hN with ⟨F', hSh', hU', hN', hcard'⟩
            rcases shifted_link_decomposition hr2 (by omega) F' hSh' hU' hN' with
              ⟨F₀, F₁, hU₀, hN₀, hU₁, hN₁, hsplit⟩
            have hbound₀ := ihd m rfl F₀ hU₀ hN₀
            rw [max_eq_right (choose_clique_le_starTwo (by omega) hm_ge)] at hbound₀
            have hU₁' : IsUniform r₀ F₁ := by simpa using hU₁
            have hbound₁ := ih_prev m (by omega) F₁ hU₁' hN₁
            rw [max_eq_right (choose_clique_le_starTwo (by omega) (by omega))] at hbound₁
            have hsub0 : Nat.choose (m - 2) (r₀ + 1) ≤ Nat.choose m (r₀ + 1) :=
              Nat.choose_le_choose (r₀ + 1) (by omega)
            have hsub1 : Nat.choose (m - 2) r₀ ≤ Nat.choose m r₀ :=
              Nat.choose_le_choose r₀ (by omega)
            have hpasc1 : Nat.choose (m + 1) (r₀ + 1) =
                Nat.choose m r₀ + Nat.choose m (r₀ + 1) := Nat.choose_succ_succ m r₀
            have hpasc2 : Nat.choose (m + 1 - 2) (r₀ + 1) =
                Nat.choose (m - 2) r₀ + Nat.choose (m - 2) (r₀ + 1) := by
              have hm2 : m + 1 - 2 = (m - 2) + 1 := by omega
              rw [hm2]
              exact Nat.choose_succ_succ (m - 2) r₀
            have htot : F.card ≤ Nat.choose (m + 1) (r₀ + 1) - Nat.choose (m + 1 - 2) (r₀ + 1) := by
              omega
            exact le_trans htot (le_max_right _ _)

/-! ## 6. Weighted `[3r]`-Board Reduction & Unconditional `DiagHolds 2` and `DiagHolds 3` -/

/-- Trailing top-suffix elements `{z ∈ A | ∀ y : Fin (3 * r), z ≤ y → y ∈ A}` of an edge `A`
on `Fin (3 * r)`. -/
def topSuffix {r : ℕ} (A : Finset (Fin (3 * r))) : Finset (Fin (3 * r)) :=
  A.filter (fun z => ∀ y : Fin (3 * r), z.val ≤ y.val → y ∈ A)

/-- For any left-shifted `r`-uniform family `F` on `Fin (3r + 1)` (`r ≥ 1`), restricting to
`F₀ = {A ∈ C(Fin (3r), r) | A.map castSucc ∈ F}` bounds `F.card` by the `[3r]`-board weight
`∑_{A ∈ F₀} (1 + (topSuffix A).card)`. -/
theorem shifted_card_le_board_weight {r : ℕ} (hr : 1 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1))))
    (hSh : IsShifted F) (hU : IsUniform r F) :
    let emb : Fin (3 * r) ↪ Fin (3 * r + 1) := Fin.castSuccEmb
    let F₀ : Finset (Finset (Fin (3 * r))) :=
      ((Finset.univ : Finset (Fin (3 * r))).powersetCard r).filter (fun A => A.map emb ∈ F)
    F.card ≤ ∑ A ∈ F₀, (1 + (topSuffix A).card) := by
  intro emb F₀
  let top : Fin (3 * r + 1) := Fin.last (3 * r)
  let F_no : Finset (Finset (Fin (3 * r + 1))) := F.filter (fun E => ¬ top ∈ E)
  let F_yes : Finset (Finset (Fin (3 * r + 1))) := F.filter (fun E => top ∈ E)
  have hpart : F.card = F_no.card + F_yes.card := by
    have h := Finset.card_filter_add_card_filter_not (s := F) (p := fun E => top ∈ E)
    dsimp only [F_no, F_yes]
    omega
  have hFno_card : F_no.card = F₀.card := by
    symm
    apply Finset.card_bij (fun A _ => A.map emb)
    · intro A hA
      simp only [F₀, F_no, Finset.mem_filter] at hA ⊢
      refine ⟨hA.2, fun htop => ?_⟩
      rcases Finset.mem_map.1 htop with ⟨x, _, hx⟩
      exact absurd (congrArg Fin.val hx) (ne_of_lt x.isLt)
    · intro A₁ _ A₂ _ heq
      ext x
      have := Finset.ext_iff.1 heq (emb x)
      simpa [Finset.mem_map] using this
    · intro E hE
      simp only [F_no, Finset.mem_filter] at hE
      let A : Finset (Fin (3 * r)) := Finset.univ.filter (fun x => emb x ∈ E)
      have hmap : A.map emb = E := by
        ext y
        simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy
          have hylt : y.val < 3 * r := by
            have hyne : y ≠ top := fun h => hE.2 (h ▸ hy)
            have : y.val ≠ 3 * r := fun h => hyne (Fin.ext h)
            omega
          exact ⟨⟨y.val, hylt⟩, by simpa [emb] using hy, Fin.ext rfl⟩
      refine ⟨A, ?_, hmap⟩
      simp only [F₀, Finset.mem_filter, Finset.mem_powersetCard_univ]
      have hcE := hU E hE.1
      rw [← hmap, Finset.card_map] at hcE
      exact ⟨hcE, hmap.symm ▸ hE.1⟩
  have hmiss_nonempty : ∀ E ∈ F_yes,
      ((Finset.univ : Finset (Fin (3 * r))).filter (fun x => emb x ∉ E)).Nonempty := by
    intro E hE
    have hE' : E ∈ F ∧ top ∈ E := Finset.mem_filter.1 hE
    let B : Finset (Fin (3 * r)) := Finset.univ.filter (fun x => emb x ∈ E)
    have hsub : B.map emb ⊆ E.erase top := by
      intro y hy
      rcases Finset.mem_map.1 hy with ⟨x, hx, rfl⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine Finset.mem_erase.2 ⟨fun h => ?_, hx⟩
      exact absurd (congrArg Fin.val h) (ne_of_lt x.isLt)
    have hBcard : B.card ≤ r - 1 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_erase_of_mem hE'.2, hU E hE'.1] at this
      exact this
    have hpartB := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (3 * r)))) (p := fun x => emb x ∈ E)
    rw [Finset.card_univ, Fintype.card_fin] at hpartB
    change B.card + ((Finset.univ : Finset (Fin (3 * r))).filter (fun x => emb x ∉ E)).card =
      3 * r at hpartB
    exact Finset.card_pos.1 (by omega)
  let zOf : ∀ E ∈ F_yes, Fin (3 * r) := fun E hE =>
    ((Finset.univ : Finset (Fin (3 * r))).filter (fun x => emb x ∉ E)).max' (hmiss_nonempty E hE)
  let piOf : ∀ E ∈ F_yes, Finset (Fin (3 * r)) := fun E hE =>
    insert (zOf E hE) (Finset.univ.filter (fun x => emb x ∈ E))
  have hpi_map : ∀ E (hE : E ∈ F_yes),
      (piOf E hE).map emb = insert (emb (zOf E hE)) (E.erase top) := by
    intro E hE
    ext y
    simp only [piOf, Finset.mem_map, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase]
    constructor
    · rintro ⟨x, rfl | hxE, rfl⟩
      · exact Or.inl rfl
      · right
        refine ⟨fun h => ?_, hxE⟩
        exact absurd (congrArg Fin.val h) (ne_of_lt x.isLt)
    · rintro (rfl | ⟨hyne, hyE⟩)
      · exact ⟨zOf E hE, Or.inl rfl, rfl⟩
      · have hylt : y.val < 3 * r := by
          have : y.val ≠ 3 * r := fun h => hyne (Fin.ext h)
          omega
        exact ⟨⟨y.val, hylt⟩, Or.inr (by simpa [emb] using hyE), Fin.ext rfl⟩
  have hFyes_le : F_yes.card ≤ (F₀.sigma topSuffix).card := by
    apply Finset.card_le_card_of_injOn
      (fun E => if hE : E ∈ F_yes then ⟨piOf E hE, zOf E hE⟩
                else ⟨∅, ⟨0, by omega⟩⟩)
    · intro E hE
      rw [Finset.mem_coe] at hE ⊢
      simp only [hE, ↓reduceDIte, Finset.mem_sigma]
      have hE' : E ∈ F ∧ top ∈ E := Finset.mem_filter.1 hE
      have hz_mem := Finset.max'_mem
        ((Finset.univ : Finset (Fin (3 * r))).filter (fun x => emb x ∉ E)) (hmiss_nonempty E hE)
      have hz_not : emb (zOf E hE) ∉ E := (Finset.mem_filter.1 hz_mem).2
      have hsh_iff := (isShifted_iff_mem_shiftSet F).1 hSh
      have hpi_in_F : (piOf E hE).map emb ∈ F := by
        rw [hpi_map E hE]
        exact hsh_iff E hE'.1 (emb (zOf E hE)) top (zOf E hE).isLt hE'.2 hz_not
      have hpi_card : (piOf E hE).card = r := by
        have hc := hU _ hpi_in_F
        rwa [Finset.card_map] at hc
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hpi_card⟩,
        hpi_in_F⟩, ?_⟩
      simp only [topSuffix, Finset.mem_filter]
      refine ⟨Finset.mem_insert_self _ _, fun y hzy => ?_⟩
      by_cases hyz : y = zOf E hE
      · subst hyz; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hynot
        have hyle : y ≤ zOf E hE :=
          Finset.le_max' _ y (Finset.mem_filter.2 ⟨Finset.mem_univ y, hynot⟩)
        have : y.val = (zOf E hE).val := by omega
        exact hyz (Fin.ext this)
    · intro E₁ hE₁ E₂ hE₂ heq
      rw [Finset.mem_coe] at hE₁ hE₂
      simp only [hE₁, hE₂, ↓reduceDIte, Sigma.mk.injEq] at heq
      rcases heq with ⟨hpi_eq, hz_eq⟩
      have hz_eq' : zOf E₁ hE₁ = zOf E₂ hE₂ := eq_of_heq hz_eq
      have hz1_mem := Finset.max'_mem
        ((Finset.univ : Finset (Fin (3 * r))).filter (fun x => emb x ∉ E₁)) (hmiss_nonempty E₁ hE₁)
      have hz2_mem := Finset.max'_mem
        ((Finset.univ : Finset (Fin (3 * r))).filter (fun x => emb x ∉ E₂)) (hmiss_nonempty E₂ hE₂)
      have hz1_not : emb (zOf E₁ hE₁) ∉ E₁.erase top := fun h =>
        (Finset.mem_filter.1 hz1_mem).2 (Finset.mem_of_mem_erase h)
      have hz2_not : emb (zOf E₂ hE₂) ∉ E₂.erase top := fun h =>
        (Finset.mem_filter.1 hz2_mem).2 (Finset.mem_of_mem_erase h)
      have hmap_eq : (piOf E₁ hE₁).map emb = (piOf E₂ hE₂).map emb := congrArg (·.map emb) hpi_eq
      rw [hpi_map E₁ hE₁, hpi_map E₂ hE₂] at hmap_eq
      have herase_eq : E₁.erase top = E₂.erase top := by
        have h1 := congrArg (fun S => S.erase (emb (zOf E₁ hE₁))) hmap_eq
        rw [Finset.erase_insert hz1_not, hz_eq', Finset.erase_insert hz2_not] at h1
        exact h1
      have htop1 : top ∈ E₁ := (Finset.mem_filter.1 hE₁).2
      have htop2 : top ∈ E₂ := (Finset.mem_filter.1 hE₂).2
      rw [← Finset.insert_erase htop1, ← Finset.insert_erase htop2, herase_eq]
  rw [Finset.card_sigma] at hFyes_le
  calc
    F.card = F₀.card + F_yes.card := by rw [hpart, hFno_card]
    _ ≤ (∑ _A ∈ F₀, 1) + ∑ A ∈ F₀, (topSuffix A).card := by
      simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one]
      omega
    _ = ∑ A ∈ F₀, (1 + (topSuffix A).card) := by rw [← Finset.sum_add_distrib]

/-- Computable `k`-combinations of a list, preserving input order. -/
def chooseLists {α : Type*} : List α → ℕ → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, k + 1 => (chooseLists xs k).map (x :: ·) ++ chooseLists xs (k + 1)

theorem mem_chooseLists_length {α : Type*} {xs : List α} :
    ∀ {k : ℕ} {ys : List α}, ys ∈ chooseLists xs k → ys.length = k := by
  induction xs with
  | nil =>
    intro k ys h
    cases k with
    | zero => simp [chooseLists] at h; simp [h]
    | succ k => simp [chooseLists] at h
  | cons x xs ih =>
    intro k ys h
    cases k with
    | zero => simp [chooseLists] at h; simp [h]
    | succ k =>
      simp only [chooseLists, List.mem_append, List.mem_map] at h
      rcases h with ⟨zs, hzs, rfl⟩ | hzs
      · simp [@ih k zs hzs]
      · exact @ih (k + 1) ys hzs

theorem mem_chooseLists_sublist {α : Type*} {xs : List α} :
    ∀ {k : ℕ} {ys : List α}, ys ∈ chooseLists xs k → ys.Sublist xs := by
  induction xs with
  | nil =>
    intro k ys h
    cases k with
    | zero => simp [chooseLists] at h; subst h; exact List.nil_sublist []
    | succ k => simp [chooseLists] at h
  | cons x xs ih =>
    intro k ys h
    cases k with
    | zero => simp [chooseLists] at h; subst h; exact List.nil_sublist _
    | succ k =>
      simp only [chooseLists, List.mem_append, List.mem_map] at h
      rcases h with ⟨zs, hzs, rfl⟩ | hzs
      · exact List.Sublist.cons_cons x (@ih k zs hzs)
      · exact List.Sublist.cons x (@ih (k + 1) ys hzs)

theorem sublist_mem_chooseLists {α : Type*} {xs ys : List α} (h : ys.Sublist xs) :
    ys ∈ chooseLists xs ys.length := by
  induction h with
  | slnil => simp [chooseLists]
  | @cons l₁ l₂ x _ ih =>
    cases l₁ with
    | nil => simp [chooseLists]
    | cons y ys' =>
      simp only [List.length_cons, chooseLists, List.mem_append, List.mem_map]
      exact Or.inr ih
  | @cons_cons l₁ l₂ x _ ih =>
    simp only [List.length_cons, chooseLists, List.mem_append, List.mem_map]
    exact Or.inl ⟨l₁, ih, rfl⟩

/-- Computable list of all `r`-subsets of `Fin n` (as sorted lists mapped to `Finset`). -/
def allRSetsList (n r : ℕ) : List (Finset (Fin n)) :=
  (chooseLists (List.finRange n) r).map List.toFinset

theorem mem_allRSetsList_iff {n r : ℕ} (A : Finset (Fin n)) :
    A ∈ allRSetsList n r ↔ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r := by
  simp only [allRSetsList, List.mem_map, Finset.mem_powersetCard_univ]
  constructor
  · rintro ⟨ys, hys, rfl⟩
    have hnd : ys.Nodup := (mem_chooseLists_sublist hys).nodup (List.nodup_finRange n)
    rw [List.toFinset_card_of_nodup hnd, mem_chooseLists_length hys]
  · intro hcard
    let ys := (List.finRange n).filter (· ∈ A)
    have hsub : ys.Sublist (List.finRange n) := List.filter_sublist
    have hto : ys.toFinset = A := by
      ext x
      simp [ys]
    have hnd : ys.Nodup := hsub.nodup (List.nodup_finRange n)
    have hlen : ys.length = r := by
      rw [← List.toFinset_card_of_nodup hnd, hto, hcard]
    exact ⟨ys, hlen ▸ sublist_mem_chooseLists hsub, hto⟩

/-- Iterated coordinatewise shift from `B : List (Fin n)` to `A : List (Fin n)` when `A` and `B`
are strictly increasing of the same length with `A[k] ≤ B[k]` everywhere: if `F` is shifted and
`B.toFinset ∈ F`, then `A.toFinset ∈ F`. -/
theorem mem_of_sorted_coord_le {n : ℕ} {F : Finset (Finset (Fin n))} (hSh : IsShifted F) :
    ∀ {r : ℕ} (A B : List (Fin n)),
      A.length = r → B.length = r →
      List.Pairwise (· < ·) A → List.Pairwise (· < ·) B →
      (∀ k (hkA : k < A.length) (hkB : k < B.length), A[k] ≤ B[k]) →
      B.toFinset ∈ F → A.toFinset ∈ F := by
  intro r A B hA hB hPA hPB hle hBF
  let gap : List (Fin n) → List (Fin n) → ℕ :=
    fun X Y => (List.zipWith (fun x y : Fin n => y.val - x.val) X Y).sum
  suffices h : ∀ g : ℕ, ∀ B' : List (Fin n),
      gap A B' ≤ g → B'.length = r → List.Pairwise (· < ·) B' →
      (∀ k (hkA : k < A.length) (hkB : k < B'.length), A[k] ≤ B'[k]) →
      B'.toFinset ∈ F → A.toFinset ∈ F by
    exact h (gap A B) B le_rfl hB hPB hle hBF
  intro g
  induction g with
  | zero =>
    intro B' hgap hB' _ hle' hB'F
    have heq : A = B' := by
      apply List.ext_getElem (hA.trans hB'.symm)
      intro k hkA hkB
      have hle_k : (A[k]).val ≤ (B'[k]).val := hle' k hkA hkB
      have hzero : (List.zipWith (fun x y : Fin n => y.val - x.val) A B').sum = 0 := by
        simpa [gap] using hgap
      have hkZ : k < (List.zipWith (fun x y : Fin n => y.val - x.val) A B').length := by
        simp [hkA, hkB]
      have hmem : (B'[k]).val - (A[k]).val ∈
          List.zipWith (fun x y : Fin n => y.val - x.val) A B' := by
        have hget : (List.zipWith (fun x y : Fin n => y.val - x.val) A B')[k] =
            (B'[k]).val - (A[k]).val := List.getElem_zipWith
        rw [← hget]
        exact List.getElem_mem hkZ
      have hd0 : (B'[k]).val - (A[k]).val = 0 :=
        Nat.eq_zero_of_le_zero (le_trans (List.le_sum_of_mem hmem) (by omega))
      exact Fin.ext (by omega)
    rwa [heq]
  | succ g ih =>
    intro B' hgap hB' hPB' hle' hB'F
    by_cases heq : A = B'
    · rwa [heq]
    · have hex : ∃ k : Fin r, A[k.val]'(by omega) < B'[k.val]'(by omega) := by
        by_contra hno
        push Not at hno
        apply heq
        apply List.ext_getElem (hA.trans hB'.symm)
        intro k hkA hkB
        have h1 : A[k] ≤ B'[k] := hle' k hkA hkB
        have h2 : B'[k] ≤ A[k] := hno ⟨k, by omega⟩
        exact le_antisymm h1 h2
      let P : Fin r → Prop := fun k => A[k.val]'(by omega) < B'[k.val]'(by omega)
      have hne_fin : (Finset.univ.filter P).Nonempty := by
        rcases hex with ⟨k, hk⟩
        exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
      let k₀ : Fin r := (Finset.univ.filter P).min' hne_fin
      have hk₀P : A[k₀.val]'(by omega) < B'[k₀.val]'(by omega) :=
        (Finset.mem_filter.1 (Finset.min'_mem _ hne_fin)).2
      have hk₀_min : ∀ j : Fin r, j < k₀ → A[j.val]'(by omega) = B'[j.val]'(by omega) := by
        intro j hj
        have h1 : A[j.val]'(by omega) ≤ B'[j.val]'(by omega) := hle' j.val (by omega) (by omega)
        have h2 : ¬ P j := fun hPj =>
          not_lt_of_ge (Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hPj⟩)) hj
        exact le_antisymm h1 (not_lt.1 h2)
      let oldV : Fin n := B'[k₀.val]'(by omega)
      have hold_pos : 0 < oldV.val := by
        have : (A[k₀.val]'(by omega)).val < oldV.val := hk₀P
        omega
      let newV : Fin n := ⟨oldV.val - 1, by omega⟩
      let B'' : List (Fin n) := B'.set k₀.val newV
      have hB''_len : B''.length = r := by simp [B'', hB']
      have hPB'' : List.Pairwise (· < ·) B'' := by
        rw [List.pairwise_iff_getElem] at hPB' ⊢
        intro i j hi hj hij
        simp only [B'', List.getElem_set]
        by_cases hik : k₀.val = i
        · subst hik
          simp only [↓reduceIte, show k₀.val ≠ j by omega]
          have hlt_orig : oldV < B'[j]'(by omega) := hPB' k₀.val j (by omega) (by omega) hij
          exact lt_trans (Fin.mk_lt_of_lt_val (by omega)) hlt_orig
        · simp only [hik, ↓reduceIte]
          by_cases hjk : k₀.val = j
          · subst hjk
            simp only [↓reduceIte]
            have hik_lt : (⟨i, by omega⟩ : Fin r) < k₀ := Fin.mk_lt_of_lt_val (by omega)
            have heq_i := hk₀_min ⟨i, by omega⟩ hik_lt
            have hA_lt : A[i]'(by omega) < A[k₀.val]'(by omega) := by
              rw [List.pairwise_iff_getElem] at hPA
              exact hPA i k₀.val (by omega) (by omega) hij
            change (B'[i]'(by omega)).val < oldV.val - 1
            have : (A[i]'(by omega)).val = (B'[i]'(by omega)).val := congrArg Fin.val heq_i
            have : (A[i]'(by omega)).val < (A[k₀.val]'(by omega)).val := hA_lt
            have : (A[k₀.val]'(by omega)).val < oldV.val := hk₀P
            omega
          · simp only [hjk, ↓reduceIte]
            exact hPB' i j (by omega) (by omega) hij
      have hnew_not : newV ∉ B'.toFinset := by
        intro hmem
        rw [List.mem_toFinset, List.mem_iff_getElem] at hmem
        rcases hmem with ⟨idx, hidx, hget⟩
        by_cases hcmp : idx < k₀.val
        · have heq_idx := hk₀_min ⟨idx, by omega⟩ (Fin.mk_lt_of_lt_val hcmp)
          rw [List.pairwise_iff_getElem] at hPA
          have hA_lt : (A[idx]'(by omega)).val < (A[k₀.val]'(by omega)).val :=
            hPA idx k₀.val (by omega) (by omega) hcmp
          have hv1 : (B'[idx]).val = oldV.val - 1 := congrArg Fin.val hget
          have hv2 : (A[idx]'(by omega)).val = (B'[idx]).val := congrArg Fin.val heq_idx
          have hv3 : (A[k₀.val]'(by omega)).val < oldV.val := hk₀P
          omega
        · by_cases heqk : idx = k₀.val
          · subst heqk
            have : oldV.val = oldV.val - 1 := congrArg Fin.val hget
            omega
          · rw [List.pairwise_iff_getElem] at hPB'
            have hgt : oldV.val < (B'[idx]).val := hPB' k₀.val idx (by omega) hidx (by omega)
            have : (B'[idx]).val = oldV.val - 1 := congrArg Fin.val hget
            omega
      have htoFinset_B'' : B''.toFinset = insert newV (B'.toFinset.erase oldV) := by
        ext x
        simp only [B'', List.mem_toFinset, List.mem_iff_getElem, List.length_set, List.getElem_set,
          Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨idx, hidx, hget⟩
          by_cases hidxk : k₀.val = idx
          · subst hidxk; simp only [↓reduceIte] at hget; exact Or.inl hget.symm
          · simp only [hidxk, ↓reduceIte] at hget
            right
            refine ⟨?_, idx, hidx, hget⟩
            rintro rfl
            rw [List.pairwise_iff_getElem] at hPB'
            rcases Nat.lt_or_gt_of_ne hidxk with hlt | hgt
            · have : oldV < B'[idx] := hPB' k₀.val idx (by omega) hidx hlt
              rw [hget] at this; exact lt_irrefl _ this
            · have : B'[idx] < oldV := hPB' idx k₀.val hidx (by omega) hgt
              rw [hget] at this; exact lt_irrefl _ this
        · rintro (rfl | ⟨hxne, idx, hidx, hget⟩)
          · exact ⟨k₀.val, by omega, by simp⟩
          · have hidxk : k₀.val ≠ idx := by
              rintro rfl; exact hxne hget.symm
            exact ⟨idx, hidx, by simp [hidxk, hget]⟩
      have hold_mem : oldV ∈ B'.toFinset :=
        List.mem_toFinset.2 (List.getElem_mem (by omega))
      have hB''_in_F : B''.toFinset ∈ F := by
        rw [htoFinset_B'']
        exact (isShifted_iff_mem_shiftSet F).1 hSh B'.toFinset hB'F newV oldV
          (by change oldV.val - 1 < oldV.val; omega) hold_mem hnew_not
      have hle'' : ∀ k (hkA : k < A.length) (hkB : k < B''.length), A[k] ≤ B''[k] := by
        intro k hkA hkB
        simp only [B'', List.getElem_set]
        split
        · rename_i hkk
          subst hkk
          change (A[k₀.val]).val ≤ oldV.val - 1
          have : (A[k₀.val]).val < oldV.val := hk₀P
          omega
        · exact hle' k hkA (by omega)
      have hgap_lt : gap A B'' < gap A B' := by
        have hzip_eq : List.zipWith (fun x y : Fin n => y.val - x.val) A B'' =
            (List.zipWith (fun x y : Fin n => y.val - x.val) A B').set k₀.val
              (newV.val - (A[k₀.val]'(by omega)).val) := by
          apply List.ext_getElem
          · simp [hA, hB', B'']
          · intro idx h1 h2
            rw [List.getElem_set, List.getElem_zipWith]
            simp only [B'', List.getElem_set]
            split
            · rename_i heqk
              subst heqk
              rfl
            · rw [List.getElem_zipWith]
        let L := List.zipWith (fun x y : Fin n => y.val - x.val) A B'
        have hkL : k₀.val < L.length := by simp [L, hA, hB']
        have hLget : L[k₀.val] = oldV.val - (A[k₀.val]'(by omega)).val := by
          simp [L, oldV]
        have hsum_set : ∀ (xs : List ℕ) (idx : ℕ) (hidx : idx < xs.length) (v : ℕ),
            v < xs[idx] → (xs.set idx v).sum < xs.sum := by
          intro xs
          induction xs with
          | nil => intro _ h; simp at h
          | cons hd tl ihtl =>
            intro idx hidx v hv
            cases idx with
            | zero => simp at hv ⊢; omega
            | succ idx' =>
              simp only [List.length_cons, List.getElem_cons_succ, List.set_cons_succ,
                List.sum_cons] at hidx hv ⊢
              have := ihtl idx' (by omega) v hv
              omega
        change (List.zipWith (fun x y : Fin n => y.val - x.val) A B'').sum < L.sum
        rw [hzip_eq]
        apply hsum_set L k₀.val hkL
        rw [hLget]
        have : (A[k₀.val]'(by omega)).val < oldV.val := hk₀P
        change oldV.val - 1 - (A[k₀.val]'(by omega)).val < oldV.val - (A[k₀.val]'(by omega)).val
        omega
      exact ih B'' (by omega) hB''_len hPB'' hle'' hB''_in_F

/-- Raney forced-zero lemma on `Fin (3r)`: if `F₀` is shifted and `NoThreeMatching`, no sorted
`r`-list `B` with `B.toFinset ∈ F₀` can satisfy `3 * k + 2 ≤ B[k].val` for all `k < r`. -/
theorem not_mem_of_raney_forced_zero {r : ℕ} {F₀ : Finset (Finset (Fin (3 * r)))}
    (hSh : IsShifted F₀) (hN : NoThreeMatching F₀)
    (B : List (Fin (3 * r))) (hBlen : B.length = r) (hPB : List.Pairwise (· < ·) B)
    (hran : ∀ k (hk : k < B.length), 3 * k + 2 ≤ (B[k]).val) :
    B.toFinset ∉ F₀ := by
  intro hBF
  let mkList (c : ℕ) (hc : c < 3) : List (Fin (3 * r)) :=
    (List.range r).attach.map (fun ⟨k, hk⟩ =>
      ⟨3 * k + c, by have := List.mem_range.1 hk; omega⟩)
  have hlen : ∀ c hc, (mkList c hc).length = r := by intro c hc; simp [mkList]
  have hget : ∀ c hc k (hk : k < (mkList c hc).length),
      ((mkList c hc)[k]).val = 3 * k + c := by
    intro c hc k hk
    simp [mkList]
  have hpw : ∀ c hc, List.Pairwise (· < ·) (mkList c hc) := by
    intro c hc
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hv : ((mkList c hc)[i]).val < ((mkList c hc)[j]).val := by
      rw [hget c hc i hi, hget c hc j hj]; omega
    exact hv
  have hle : ∀ c (hc : c < 3) k (hk1 : k < (mkList c hc).length) (hk2 : k < B.length),
      (mkList c hc)[k] ≤ B[k] := by
    intro c hc k hk1 hk2
    have hv : ((mkList c hc)[k]).val ≤ (B[k]).val := by
      rw [hget c hc k hk1]
      have := hran k hk2
      omega
    exact hv
  have hc0 : 0 < 3 := by omega
  have hc1 : 1 < 3 := by omega
  have hc2 : 2 < 3 := by omega
  have h0 := mem_of_sorted_coord_le hSh (mkList 0 hc0) B (hlen 0 hc0) hBlen (hpw 0 hc0) hPB
    (hle 0 hc0) hBF
  have h1 := mem_of_sorted_coord_le hSh (mkList 1 hc1) B (hlen 1 hc1) hBlen (hpw 1 hc1) hPB
    (hle 1 hc1) hBF
  have h2 := mem_of_sorted_coord_le hSh (mkList 2 hc2) B (hlen 2 hc2) hBlen (hpw 2 hc2) hPB
    (hle 2 hc2) hBF
  have hdisj : ∀ c₁ c₂ (hc1' : c₁ < 3) (hc2' : c₂ < 3), c₁ ≠ c₂ →
      Disjoint (mkList c₁ hc1').toFinset (mkList c₂ hc2').toFinset := by
    intro c₁ c₂ hc1' hc2' hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [List.mem_toFinset, List.mem_iff_getElem] at hx1 hx2
    rcases hx1 with ⟨i, hi, hgi⟩
    rcases hx2 with ⟨j, hj, hgj⟩
    have hv1 : x.val = 3 * i + c₁ := by rw [← hgi, hget c₁ hc1' i hi]
    have hv2 : x.val = 3 * j + c₂ := by rw [← hgj, hget c₂ hc2' j hj]
    omega
  exact hN ⟨_, h0, _, h1, _, h2,
    hdisj 0 1 hc0 hc1 (by omega), hdisj 0 2 hc0 hc2 (by omega), hdisj 1 2 hc1 hc2 (by omega)⟩

/-- Pure-integer `[3r]`-board LP dual certificate structure (matching `verify_dual_kr_certificate`
in `emc-s2-all-r/theoretician/m1_verify.py`). -/
structure BoardDualCert (r : ℕ) where
  /-- Upper-bound terms `(idx, mult)` representing `mult * x_{idx} ≤ mult`. -/
  ubTerms : List (ℕ × ℕ)
  /-- Gale-shift cover terms `(uIdx, vIdx, mult)` representing `mult * x_{vIdx} ≤ mult * x_{uIdx}`. -/
  covTerms : List (ℕ × ℕ × ℕ)
  /-- Disjoint 3-matching terms `(i1, i2, i3, mult)` representing
      `mult * (x_{i1} + x_{i2} + x_{i3}) ≤ 2 * mult`. -/
  partTerms : List (ℕ × ℕ × ℕ × ℕ)

/-- Pure-`List` computable trailing top-suffix length on `Fin (3r)`. -/
def topSuffixListLen (r : ℕ) (s : List (Fin (3 * r))) : ℕ :=
  (s.filter (fun z =>
    (List.finRange (3 * r)).all (fun y => decide (y.val < z.val) || s.contains y))).length

theorem topSuffix_card_eq_topSuffixListLen {r : ℕ} {s : List (Fin (3 * r))} (hnd : s.Nodup) :
    (topSuffix s.toFinset).card = topSuffixListLen r s := by
  let pred : Fin (3 * r) → Bool := fun z =>
    (List.finRange (3 * r)).all (fun y => decide (y.val < z.val) || s.contains y)
  have heq : topSuffix s.toFinset = (s.filter pred).toFinset := by
    ext z
    simp only [topSuffix, Finset.mem_filter, List.mem_toFinset, List.mem_filter]
    refine and_congr_right fun _ => ?_
    simp only [pred, List.all_eq_true, List.mem_finRange, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem, true_implies]
    constructor
    · intro h y
      by_cases hlt : y.val < z.val
      · exact Or.inl hlt
      · exact Or.inr (h y (by omega))
    · intro h y hzy
      rcases h y with hlt | hmem
      · omega
      · exact hmem
  rw [heq, List.toFinset_card_of_nodup (hnd.filter pred)]
  rfl

/-- Computable boolean verifier for a `[3r]`-board dual certificate against target bound `T`
(pure `List`/`Bool` computation so kernel `rfl` evaluates certificates directly). -/
def checkBoardDualCert (r T : ℕ) (cert : BoardDualCert r) : Bool :=
  let sets : List (List (Fin (3 * r))) := chooseLists (List.finRange (3 * r)) r
  let nSets := sets.length
  let getSet (idx : ℕ) : List (Fin (3 * r)) := sets.getD idx []
  let idxOk :=
    cert.ubTerms.all (fun t => decide (t.1 < nSets)) &&
    cert.covTerms.all (fun t => decide (t.1 < nSets) && decide (t.2.1 < nSets)) &&
    cert.partTerms.all (fun t =>
      decide (t.1 < nSets) && decide (t.2.1 < nSets) && decide (t.2.2.1 < nSets))
  let covOk := cert.covTerms.all (fun t =>
    let su := (getSet t.1).map Fin.val
    let sv := (getSet t.2.1).map Fin.val
    decide (su.length = r) && decide (sv.length = r) &&
    (List.range r).all (fun k => decide (su.getD k 0 ≤ sv.getD k 0)))
  let partOk := cert.partTerms.all (fun t =>
    let sa := getSet t.1
    let sb := getSet t.2.1
    let sc := getSet t.2.2.1
    sa.all (fun x => !(sb.contains x)) &&
    sa.all (fun x => !(sc.contains x)) &&
    sb.all (fun x => !(sc.contains x)))
  let obj :=
    (cert.ubTerms.map Prod.snd).sum +
    (cert.partTerms.map (fun t => 2 * t.2.2.2)).sum
  let colsOk := (List.range nSets).all (fun idx =>
    let s := getSet idx
    let sv := s.map Fin.val
    let isRaney := (List.range r).all (fun k => decide (3 * k + 2 ≤ sv.getD k 0))
    if isRaney then true
    else
      let wt := 1 + topSuffixListLen r s
      let lhs :=
        ((cert.ubTerms.map (fun t => if t.1 == idx then t.2 else 0)).sum) +
        ((cert.covTerms.map (fun t => if t.2.1 == idx then t.2.2 else 0)).sum) +
        ((cert.partTerms.map (fun t =>
          (if t.1 == idx then t.2.2.2 else 0) + (if t.2.1 == idx then t.2.2.2 else 0) +
          (if t.2.2.1 == idx then t.2.2.2 else 0))).sum)
      let rhs :=
        (cert.covTerms.map (fun t => if t.1 == idx then t.2.2 else 0)).sum
      decide (wt + rhs ≤ lhs))
  decide (1 ≤ r) && idxOk && covOk && partOk && decide (obj ≤ T) && colsOk

theorem pairwise_of_sublist {α : Type*} {R : α → α → Prop} :
    ∀ {xs ys : List α}, ys.Sublist xs → List.Pairwise R xs → List.Pairwise R ys
  | _, _, .slnil, _ => .nil
  | _ :: _, _, .cons _ h, .cons _ hpx => pairwise_of_sublist h hpx
  | _ :: _, _ :: _, .cons_cons _ h, .cons hrel hpx =>
    .cons (fun z hz => hrel z (h.subset hz)) (pairwise_of_sublist h hpx)

theorem pairwise_lt_of_mem_chooseLists_finRange {m r : ℕ} {s : List (Fin m)}
    (hs : s ∈ chooseLists (List.finRange m) r) : List.Pairwise (· < ·) s :=
  pairwise_of_sublist (mem_chooseLists_sublist hs) (by
    rw [List.pairwise_iff_getElem]
    intro i j _ _ hij
    simp only [List.getElem_finRange]
    exact Fin.mk_lt_of_lt_val hij)

theorem eq_of_pairwise_lt_toFinset_eq {m : ℕ} :
    ∀ {s₁ s₂ : List (Fin m)},
      List.Pairwise (· < ·) s₁ → List.Pairwise (· < ·) s₂ →
      s₁.toFinset = s₂.toFinset → s₁ = s₂
  | [], [], _, _, _ => rfl
  | x :: xs, [], _, _, heq => by
    have hx0 := Finset.ext_iff.1 heq x
    simp at hx0
  | [], y :: ys, _, _, heq => by
    have hy0 := Finset.ext_iff.1 heq y
    simp at hy0
  | x :: xs, y :: ys, .cons hx hpxs, .cons hy hpys, heq => by
    have hx_mem : x ∈ (y :: ys).toFinset := heq ▸ List.mem_toFinset.2 List.mem_cons_self
    have hy_mem : y ∈ (x :: xs).toFinset := heq.symm ▸ List.mem_toFinset.2 List.mem_cons_self
    rw [List.mem_toFinset] at hx_mem hy_mem
    have hxy : x = y := by
      rcases List.mem_cons.1 hx_mem with rfl | hxs
      · rfl
      · rcases List.mem_cons.1 hy_mem with rfl | hys
        · rfl
        · exact absurd (lt_trans (hy x hxs) (hx y hys)) (lt_irrefl y)
    subst hxy
    congr 1
    apply eq_of_pairwise_lt_toFinset_eq hpxs hpys
    ext z
    simp only [List.mem_toFinset]
    constructor
    · intro hz
      have hz' : z ∈ (x :: ys).toFinset :=
        heq ▸ List.mem_toFinset.2 (List.mem_cons_of_mem x hz)
      rcases List.mem_cons.1 (List.mem_toFinset.1 hz') with rfl | hzy
      · exact absurd (hx z hz) (lt_irrefl z)
      · exact hzy
    · intro hz
      have hz' : z ∈ (x :: xs).toFinset :=
        heq.symm ▸ List.mem_toFinset.2 (List.mem_cons_of_mem x hz)
      rcases List.mem_cons.1 (List.mem_toFinset.1 hz') with rfl | hzx
      · exact absurd (hy z hz) (lt_irrefl z)
      · exact hzx

theorem chooseLists_toFinset_inj {m r : ℕ} {s₁ s₂ : List (Fin m)}
    (h1 : s₁ ∈ chooseLists (List.finRange m) r)
    (h2 : s₂ ∈ chooseLists (List.finRange m) r)
    (heq : s₁.toFinset = s₂.toFinset) : s₁ = s₂ :=
  eq_of_pairwise_lt_toFinset_eq
    (pairwise_lt_of_mem_chooseLists_finRange h1)
    (pairwise_lt_of_mem_chooseLists_finRange h2)
    heq

theorem chooseLists_nodup {m r : ℕ} : (chooseLists (List.finRange m) r).Nodup := by
  have h : ∀ (xs : List (Fin m)) (k : ℕ), xs.Nodup → (chooseLists xs k).Nodup := by
    intro xs
    induction xs with
    | nil =>
      intro k _
      cases k <;> simp [chooseLists]
    | cons x xs ih =>
      intro k hnd
      rcases List.nodup_cons.1 hnd with ⟨hx, hnd_xs⟩
      cases k with
      | zero => simp [chooseLists]
      | succ k =>
        simp only [chooseLists]
        rw [List.nodup_append]
        refine ⟨(ih k hnd_xs).map (fun _ _ h => List.cons.inj h |>.2), ih (k + 1) hnd_xs, ?_⟩
        intro ys hys1 ys2 hys2 heq
        subst heq
        rw [List.mem_map] at hys1
        rcases hys1 with ⟨zs, _, rfl⟩
        have hx_in : x ∈ xs := (mem_chooseLists_sublist hys2).subset List.mem_cons_self
        exact hx hx_in
  exact h (List.finRange m) r (List.nodup_finRange m)

theorem sum_list_swap_range {α : Type*} (xs : List α) (n : ℕ) (f : α → ℕ → ℕ) :
    ((List.range n).map (fun idx => (xs.map (fun a => f a idx)).sum)).sum =
      (xs.map (fun a => ((List.range n).map (fun idx => f a idx)).sum)).sum := by
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ihn]
    clear ihn
    induction xs with
    | nil => simp
    | cons x xs ihx =>
      simp only [List.map_cons, List.sum_cons]
      have hx_eq : ((List.range n ++ [n]).map (fun idx => f x idx)).sum =
          ((List.range n).map (fun idx => f x idx)).sum + f x n := by
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rw [← ihx, hx_eq]
      omega

theorem sum_range_ite_eq {n i : ℕ} (hi : i < n) (g : ℕ → ℕ) :
    ((List.range n).map (fun idx => if i == idx then g idx else 0)).sum = g i := by
  induction n with
  | zero => omega
  | succ n ihn =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hin : i = n
    · subst hin
      simp only [beq_self_eq_true, ↓reduceIte]
      have hzero : ((List.range i).map (fun idx => if i == idx then g idx else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        rcases List.mem_map.1 hv with ⟨idx, hidx, rfl⟩
        have hlt : idx < i := List.mem_range.1 hidx
        have hne : (i == idx) = false := beq_eq_false_iff_ne.2 (by omega)
        rw [hne]; rfl
      omega
    · have hlt : i < n := by omega
      have hne : (i == n) = false := beq_eq_false_iff_ne.2 hin
      rw [hne, cond_false, ihn hlt, Nat.add_zero]
where
  cond_false {a : ℕ} : (if false = true then a else 0) = 0 := rfl

theorem disjoint_toFinset_of_all_not_contains {α : Type*} [DecidableEq α]
    {a b : List α} (h : a.all (fun x => !(b.contains x)) = true) :
    Disjoint a.toFinset b.toFinset := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  rw [List.mem_toFinset] at hxa hxb
  have hx := List.all_eq_true.1 h x hxa
  simp [hxb] at hx

/-- **Soundness of `[3r]`-Board Dual Certificates (`m1_verify.py`):**
any certificate accepted by `checkBoardDualCert r T cert` proves `F.card ≤ T` for every
`r`-uniform `NoThreeMatching` family `F` on `Fin (3r + 1)`. -/
theorem card_le_of_boardDualCert {r T : ℕ} (cert : BoardDualCert r)
    (hcert : checkBoardDualCert r T cert = true) :
    ∀ F : Finset (Finset (Fin (3 * r + 1))), IsUniform r F → NoThreeMatching F → F.card ≤ T := by
  unfold checkBoardDualCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨hr, hidx⟩, hcov⟩, hpart⟩, hobj⟩, hcols⟩
  rcases hidx with ⟨⟨hub_idx, hcov_idx⟩, hpart_idx⟩
  intro F_orig hU_orig hN_orig
  rcases exists_shifted_same_card F_orig hU_orig hN_orig with ⟨F, hSh, hU, hN, hcard_eq⟩
  rw [← hcard_eq]
  let emb : Fin (3 * r) ↪ Fin (3 * r + 1) := Fin.castSuccEmb
  let F₀ : Finset (Finset (Fin (3 * r))) :=
    ((Finset.univ : Finset (Fin (3 * r))).powersetCard r).filter (fun A => A.map emb ∈ F)
  have hSh₀ : IsShifted F₀ := by
    rw [isShifted_iff_mem_shiftSet]
    intro A hA i j hij hj hi
    simp only [F₀, Finset.mem_filter, Finset.mem_powersetCard_univ] at hA ⊢
    have hi_er : i ∉ A.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi_er, Finset.card_erase_of_mem hj, hA.1]
      exact Nat.sub_add_cancel (hA.1 ▸ Finset.card_pos.2 ⟨j, hj⟩)
    · have hmap_eq : (insert i (A.erase j)).map emb =
          insert (emb i) ((A.map emb).erase (emb j)) := by
        ext y
        simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨x, rfl | ⟨hxj, hxA⟩, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨fun h => hxj (emb.injective h), x, hxA, rfl⟩
        · rintro (rfl | ⟨hyne, x, hxA, rfl⟩)
          · exact ⟨i, Or.inl rfl, rfl⟩
          · exact ⟨x, Or.inr ⟨fun h => hyne (h ▸ rfl), hxA⟩, rfl⟩
      rw [hmap_eq]
      exact (isShifted_iff_mem_shiftSet F).1 hSh (A.map emb) hA.2 (emb i) (emb j)
        hij (Finset.mem_map_of_mem emb hj) (by simpa [Finset.mem_map] using hi)
  have hN₀ : NoThreeMatching F₀ := by
    rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩
    exact hN ⟨A.map emb, (Finset.mem_filter.1 hA).2,
      B.map emb, (Finset.mem_filter.1 hB).2,
      C.map emb, (Finset.mem_filter.1 hC).2,
      (Finset.disjoint_map emb).2 hAB,
      (Finset.disjoint_map emb).2 hAC,
      (Finset.disjoint_map emb).2 hBC⟩
  have hboard := shifted_card_le_board_weight hr F hSh hU
  dsimp only at hboard
  let sets : List (List (Fin (3 * r))) := chooseLists (List.finRange (3 * r)) r
  let nSets := sets.length
  let xAt (idx : ℕ) : ℕ := if (sets.getD idx []).toFinset ∈ F₀ then 1 else 0
  let wtAt (idx : ℕ) : ℕ := 1 + topSuffixListLen r (sets.getD idx [])
  have hsets_nd : (sets.map List.toFinset).Nodup := by
    rw [List.nodup_map_iff_inj_on chooseLists_nodup]
    intro s₁ hs₁ s₂ hs₂ heq
    exact chooseLists_toFinset_inj hs₁ hs₂ heq
  have hgetD_eq : ∀ idx (hidx : idx < sets.length), sets.getD idx [] = sets[idx] := by
    intro idx hidx
    simp [List.getD, hidx]
  have hsum_F0 : (∑ A ∈ F₀, (1 + (topSuffix A).card)) =
      ((List.range nSets).map (fun idx => wtAt idx * xAt idx)).sum := by
    have h1 : ((List.range nSets).map (fun idx => wtAt idx * xAt idx)).sum =
        (sets.map (fun s => (1 + topSuffixListLen r s) *
          (if s.toFinset ∈ F₀ then 1 else 0))).sum := by
      congr 1
      apply List.ext_getElem (by simp [nSets])
      intro idx h1 _
      simp only [List.getElem_map, List.getElem_range]
      have hidx : idx < sets.length := by simpa [nSets] using h1
      dsimp only [wtAt, xAt]
      rw [hgetD_eq idx hidx]
    rw [h1]
    have h2 : sets.map (fun s => (1 + topSuffixListLen r s) *
          (if s.toFinset ∈ F₀ then 1 else 0)) =
        (sets.map List.toFinset).map (fun sf =>
          if sf ∈ F₀ then 1 + (topSuffix sf).card else 0) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro s hs
      have hs_nd : s.Nodup :=
        (mem_chooseLists_sublist hs).nodup (List.nodup_finRange (3 * r))
      rw [Function.comp_apply, topSuffix_card_eq_topSuffixListLen hs_nd]
      by_cases h : s.toFinset ∈ F₀ <;> simp [h]
    rw [h2, ← List.sum_toFinset _ hsets_nd, Finset.sum_ite_mem]
    have hinter : (sets.map List.toFinset).toFinset ∩ F₀ = F₀ := by
      rw [Finset.inter_eq_right]
      intro A hA
      rw [List.mem_toFinset]
      exact (mem_allRSetsList_iff A).2 (Finset.mem_filter.1 hA).1
    rw [hinter]
  let lhsTerm (idx : ℕ) : ℕ :=
    ((cert.ubTerms.map (fun t => if t.1 == idx then t.2 else 0)).sum) +
    ((cert.covTerms.map (fun t => if t.2.1 == idx then t.2.2 else 0)).sum) +
    ((cert.partTerms.map (fun t =>
      (if t.1 == idx then t.2.2.2 else 0) + (if t.2.1 == idx then t.2.2.2 else 0) +
      (if t.2.2.1 == idx then t.2.2.2 else 0))).sum)
  let rhsTerm (idx : ℕ) : ℕ :=
    (cert.covTerms.map (fun t => if t.1 == idx then t.2.2 else 0)).sum
  have hcol_each : ∀ idx ∈ List.range nSets,
      (wtAt idx + rhsTerm idx) * xAt idx ≤ lhsTerm idx * xAt idx := by
    intro idx hidx_mem
    have hidx_lt : idx < sets.length := List.mem_range.1 hidx_mem
    by_cases hx : (sets.getD idx []).toFinset ∈ F₀
    · have hx1 : xAt idx = 1 := by dsimp only [xAt]; simp only [hx, ↓reduceIte]
      rw [hx1, Nat.mul_one, Nat.mul_one]
      have hc_idx := List.all_eq_true.1 hcols idx hidx_mem
      have hs_mem : sets[idx] ∈ chooseLists (List.finRange (3 * r)) r := List.getElem_mem hidx_lt
      have hs_len : sets[idx].length = r := mem_chooseLists_length hs_mem
      have hs_pw : List.Pairwise (· < ·) sets[idx] := pairwise_lt_of_mem_chooseLists_finRange hs_mem
      have hnot_raney : ¬ ((List.range r).all (fun k =>
          decide (3 * k + 2 ≤ ((sets.getD idx []).map Fin.val).getD k 0)) = true) := by
        intro hran_all
        apply not_mem_of_raney_forced_zero hSh₀ hN₀ sets[idx] hs_len hs_pw ?_
          (hgetD_eq idx hidx_lt ▸ hx)
        intro k hk
        have hk_mem : k ∈ List.range r := List.mem_range.2 (by omega)
        have hk_le := of_decide_eq_true (List.all_eq_true.1 hran_all k hk_mem)
        have hmap_get : ((sets.getD idx []).map Fin.val).getD k 0 = (sets[idx][k]).val := by
          rw [hgetD_eq idx hidx_lt]
          simp [List.getD, hk]
        omega
      cases hb : (List.range r).all (fun k =>
          decide (3 * k + 2 ≤ ((sets.getD idx []).map Fin.val).getD k 0))
      · rw [hb] at hc_idx
        exact of_decide_eq_true hc_idx
      · exact absurd hb hnot_raney
    · have hx0 : xAt idx = 0 := by dsimp only [xAt]; simp only [hx, ↓reduceIte]
      rw [hx0, Nat.mul_zero, Nat.mul_zero]
  have hsum_cols :
      ((List.range nSets).map (fun idx => (wtAt idx + rhsTerm idx) * xAt idx)).sum ≤
      ((List.range nSets).map (fun idx => lhsTerm idx * xAt idx)).sum := by
    suffices h : ∀ xs : List ℕ,
        (∀ idx ∈ xs, (wtAt idx + rhsTerm idx) * xAt idx ≤ lhsTerm idx * xAt idx) →
        (xs.map (fun idx => (wtAt idx + rhsTerm idx) * xAt idx)).sum ≤
        (xs.map (fun idx => lhsTerm idx * xAt idx)).sum by
      exact h (List.range nSets) hcol_each
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons idx rest ih =>
      intro hall
      simp only [List.map_cons, List.sum_cons]
      have h1 := hall idx List.mem_cons_self
      have h2 := ih (fun j hj => hall j (List.mem_cons_of_mem idx hj))
      omega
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
      | cons d tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih, Nat.add_mul]; omega
    exact this _
  have hrhs_eval :
      ((List.range nSets).map (fun idx => rhsTerm idx * xAt idx)).sum =
      (cert.covTerms.map (fun t => t.2.2 * xAt t.1)).sum := by
    have hmul : ∀ idx, rhsTerm idx * xAt idx =
        (cert.covTerms.map (fun t => (if t.1 == idx then t.2.2 else 0) * xAt idx)).sum := by
      intro idx
      dsimp only [rhsTerm]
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
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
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
        rw [hd, ih]
        omega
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
  have hcov_le : (cert.covTerms.map (fun t => t.2.2 * xAt t.2.1)).sum ≤
      (cert.covTerms.map (fun t => t.2.2 * xAt t.1)).sum := by
    suffices h : ∀ ts : List (ℕ × ℕ × ℕ),
        (∀ t ∈ ts, t ∈ cert.covTerms) →
        (ts.map (fun t => t.2.2 * xAt t.2.1)).sum ≤
        (ts.map (fun t => t.2.2 * xAt t.1)).sum by
      exact h cert.covTerms (fun _ h => h)
    intro ts
    induction ts with
    | nil => intro _; simp
    | cons t tl ih =>
      intro hmem
      simp only [List.map_cons, List.sum_cons]
      have ht_in := hmem t List.mem_cons_self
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
      have hw : t.2.2 * xAt t.2.1 ≤ t.2.2 * xAt t.1 := Nat.mul_le_mul_left t.2.2 hxvu
      have htl := ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      omega
  have hpart_le : (cert.partTerms.map (fun t => t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1))).sum ≤
      (cert.partTerms.map (fun t => 2 * t.2.2.2)).sum := by
    suffices h : ∀ ts : List (ℕ × ℕ × ℕ × ℕ),
        (∀ t ∈ ts, t ∈ cert.partTerms) →
        (ts.map (fun t => t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1))).sum ≤
        (ts.map (fun t => 2 * t.2.2.2)).sum by
      exact h cert.partTerms (fun _ h => h)
    intro ts
    induction ts with
    | nil => intro _; simp
    | cons t tl ih =>
      intro hmem
      simp only [List.map_cons, List.sum_cons]
      have ht_in := hmem t List.mem_cons_self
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
      have hw : t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1) ≤ 2 * t.2.2.2 := by
        calc
          t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1) ≤ t.2.2.2 * 2 :=
            Nat.mul_le_mul_left t.2.2.2 hsum2
          _ = 2 * t.2.2.2 := Nat.mul_comm t.2.2.2 2
      have htl := ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      omega
  rw [hsplit_left, hrhs_eval, hlhs_eval] at hsum_cols
  have hwt_le : ((List.range nSets).map (fun idx => wtAt idx * xAt idx)).sum ≤ T := by
    omega
  exact le_trans hboard (hsum_F0.symm ▸ hwt_le)

/-- Pure-integer dual certificate for `D(2) = 11` (`DUAL_KR_R2` from `m1_verify.py`). -/
def dualCertR2 : BoardDualCert 2 where
  ubTerms := [(0, 1), (1, 1), (2, 1), (3, 1), (5, 1)]
  covTerms := [(4, 8, 1), (6, 7, 1), (7, 8, 1), (10, 12, 1)]
  partTerms := [(4, 6, 10, 2), (4, 7, 9, 1)]

theorem checkBoardDualCert_r2 : checkBoardDualCert 2 11 dualCertR2 = true := rfl

/-- **Unconditional `D(2)` (Erdős–Gallai `s = 2` on `Fin 7`):** `F.card ≤ 11`. -/
theorem diagHolds_2 : DiagHolds 2 := by
  intro F hU hN
  have h11 : Nat.choose (3 * 2 + 1) 2 - Nat.choose (3 * 2 - 1) 2 = 11 := by decide
  rw [h11]
  exact card_le_of_boardDualCert dualCertR2 checkBoardDualCert_r2 F hU hN

/-- Pure-integer dual certificate for `D(3) = 64` (`DUAL_KR_R3` from `m1_verify.py`:
49 nonzero integer terms in `{1, 2}` over the `84` 3-subsets of `Fin 9`). -/
def dualCertR3 : BoardDualCert 3 where
  ubTerms := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (7, 2), (9, 2)]
  covTerms := [
    (7, 28, 1), (9, 10, 1), (12, 17, 1), (16, 17, 2), (17, 21, 1),
    (19, 40, 1), (25, 26, 1), (29, 34, 1), (31, 32, 1), (43, 44, 2),
    (44, 46, 1), (50, 51, 1), (51, 52, 1), (52, 53, 1), (55, 56, 2),
    (56, 57, 2), (64, 65, 1), (71, 77, 1)]
  partTerms := [
    (8, 47, 69, 1), (11, 43, 67, 1), (12, 37, 74, 1), (12, 41, 68, 1),
    (12, 43, 66, 1), (13, 33, 80, 1), (14, 42, 61, 1), (15, 33, 75, 1),
    (16, 45, 55, 2), (16, 47, 54, 1), (18, 48, 51, 1), (19, 48, 50, 2),
    (20, 38, 58, 1), (21, 36, 59, 1), (22, 42, 52, 1), (23, 38, 55, 1),
    (24, 29, 71, 2), (25, 30, 67, 1), (25, 39, 53, 1), (26, 35, 56, 1),
    (27, 31, 64, 2), (27, 43, 49, 1)]

theorem checkBoardDualCert_r3 : checkBoardDualCert 3 64 dualCertR3 = true := rfl

/-- **Unconditional `D(3)` (Łuczak–Mieczkowska / Frankl `s = 2` on `Fin 10`):** `F.card ≤ 64`. -/
theorem diagHolds_3 : DiagHolds 3 := by
  intro F hU hN
  have h64 : Nat.choose (3 * 3 + 1) 3 - Nat.choose (3 * 3 - 1) 3 = 64 := by decide
  rw [h64]
  exact card_le_of_boardDualCert dualCertR3 checkBoardDualCert_r3 F hU hN

/-- **Unconditional Erdős Matching Conjecture (`s = 2`) for ALL `1 ≤ r ≤ 3` and ALL `n ≥ 3r - 1`:**
combines `diagHolds_1`, `diagHolds_2`, `diagHolds_3`, and `diagonal_implies_all_n`. -/
theorem erdos_1020_s2_r_le_3 {r n : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hn : 3 * r - 1 ≤ n)
    (F : Finset (Finset (Fin n))) (hU : IsUniform r F) (hN : NoThreeMatching F) :
    F.card ≤ max (Nat.choose (3 * r - 1) r) (Nat.choose n r - Nat.choose (n - 2) r) := by
  refine diagonal_implies_all_n (K := 3) ?_ r hr1 hr3 n hn F hU hN
  intro j hj1 hj3
  have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj_cases with rfl | rfl | rfl
  · exact diagHolds_1
  · exact diagHolds_2
  · exact diagHolds_3

end ErdosMatching5
