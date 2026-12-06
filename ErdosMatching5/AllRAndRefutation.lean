/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosMatching5.ShiftingAndReduction
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.Perm

import Mathlib.Tactic

/-!
# All-`r` Structural Theorems (`J(F) ≥ 2`, Gale–Hall, Refutation of `Conjecture H`, `Theorem K`, & `J ≥ r - 2`)

Formalizes the unconditional all-`r` structural theorems of the companion paper
(https://mathdiscoveries.org/results/erdos-matching-conjecture-s2):

1. **Gale Order (`GaleLe`), Prefix Counts (`prefixCount`), & Shifted ↔ Gale-Downset Equivalence:**
   - `galeLe_iff_prefixCount` and `isShifted_iff_gale_downward`.
2. **Lemma 2.1 — Interval Gale–Hall Packing Criterion (`gale_hall_packing_iff`):**
   - Bidirectional equivalence between existence of `s` pairwise disjoint `r`-sets inside
     `{0, …, sr - 1}` Gale-dominated by `P₁, …, Pₛ` and the prefix-count Hall inequalities
     `∑_q c_{P_q}(m) ≤ m` for `1 ≤ m < sr`, proved via Mathlib's Hall Marriage Theorem
     (`Finset.all_card_le_biUnion_card_iff_exists_injective`).
3. **Theorem 1(1) — Exact Symmetric Difference & Strict Monotonicity of Frankl's `A_l(3r + 1, r)`:**
   - `(2l + 1)(2(r - l) + 1)(|A_l| - |A_{l+1}|) = 3(r + 1) C(3l - 1, l - 1) C(3(r - l) - 1, r - l - 1)`
     and strict monotonicity `|A_1| > |A_2| > … > |A_r|`.
4. **Theorem 2 — Hybrid Hilton–Milner–Frankl Family `hybridH r j` & Refutation of `Conjecture H`:**
   - For all `r ≥ 2, 1 ≤ j ≤ r - 1`, `hybridH r j` is 2-generator shifted, `r`-uniform,
     `NoThreeMatching`, with exact invariant `jInvariant r (hybridH r j) = j` and closed-form size;
   - **Unconditional Refutation of `Conjecture H` inside `J(F) ≥ 2` for ALL `r ≥ 8`
     (`refutation_conjecture_H_ge_8`):** `(hybridH r 2).card > (franklA (3 * r + 1) r 3).card`
     (while `< (franklA (3 * r + 1) r 2).card < (starTwoFamily (3 * r + 1) r).card`), plus
     `(hybridH r 1).card > (franklA (3 * r + 1) r 2).card` for all `r ≥ 6`
     (`refutation_conjecture_H_j1_ge_6`).
5. **`Theorem K` (`J ≤ 1` Unshifted + Single-Avoider Hilton–Milner Gap `AS6` Theorem 3.1) &
   Shadow `AS6` Theorem 2.2 (`J ≥ r - 2` All-`r` Subuniverse Slice Theorem):**
   - `theorem_K_unshifted` (for ALL `r ≥ 2` and ANY unshifted `F` on `Fin (3r + 1)` with
     pairwise-intersecting `{p, q}`-avoiders, proved via Katona's circle method);
   - `theorem_K_shifted_j_le_1` (every shifted `NoThreeMatching` family with `J(F) ≤ 1` satisfies
     `F.card ≤ |A_1(3r + 1, r)|` for all `r ≥ 2`);
   - `as6_hilton_milner_gap` and `as6_single_avoider_hilton_milner` (`AS6` Theorem 3.1(2)&(4));
   - `as6_j_ge_r_sub_2` and `as6_j_ge_r_sub_2_lt_starTwo` (`AS6` Theorem 2.2:
     `2r |F| ≤ (7r - 2) C(3r - 2, r - 1)`, strictly `< |A_1(3r + 1, r)|` for ALL `r ≥ 5`).
-/

@[expose] public section

namespace ErdosMatching5

/-! ## 1. Gale Order, Prefix Counts, & Shifted ↔ Gale-Downset Equivalence -/

/-- Gale (coordinatewise) order on equicardinal subsets of `Fin n`:
`GaleLe A B` holds iff `A.card = B.card` and for every `i`, the `i`-th smallest element of `A`
is `≤` the `i`-th smallest element of `B`. -/
def GaleLe {n : ℕ} (A B : Finset (Fin n)) : Prop :=
  ∃ h : A.card = B.card,
    ∀ i : Fin A.card, A.orderEmbOfFin rfl i ≤ B.orderEmbOfFin h.symm i

/-- Prefix count `c_P(m) = |{x ∈ P | x.val < m}|` (matching `|{i ∈ [r] : p_i ≤ m}|` in 1-indexed
notation on `{1, …, n}`). -/
def prefixCount {n : ℕ} (P : Finset (Fin n)) (m : ℕ) : ℕ :=
  (P.filter (fun x => x.val < m)).card

theorem prefixCount_le_card {n : ℕ} (P : Finset (Fin n)) (m : ℕ) :
    prefixCount P m ≤ P.card :=
  Finset.card_filter_le P _

theorem prefixCount_mono {n : ℕ} (P : Finset (Fin n)) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    prefixCount P m₁ ≤ prefixCount P m₂ := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, Nat.lt_of_lt_of_le hx.2 h⟩

theorem prefixCount_eq_card_filter_orderEmb {n : ℕ} (S : Finset (Fin n)) (m : ℕ) :
    prefixCount S m =
      ((Finset.univ : Finset (Fin S.card)).filter
        (fun i => (S.orderEmbOfFin rfl i).val < m)).card := by
  let e := S.orderEmbOfFin rfl
  unfold prefixCount
  symm
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨Finset.orderEmbOfFin_mem S rfl i, hi⟩
  · intro i₁ _ i₂ _ h
    exact e.injective h
  · intro x hx
    simp only [Finset.mem_filter] at hx
    have hx_range : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hx.1
    rcases hx_range with ⟨i, rfl⟩
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hx.2⟩, rfl⟩

/-- Proof-irrelevance helper for `Finset.orderEmbOfFin` across equal index values. -/
theorem orderEmbOfFin_eq_of_val_eq {n k₁ k₂ : ℕ} (S : Finset (Fin n))
    (h₁ : S.card = k₁) (h₂ : S.card = k₂) (i₁ : Fin k₁) (i₂ : Fin k₂)
    (hi : i₁.val = i₂.val) :
    S.orderEmbOfFin h₁ i₁ = S.orderEmbOfFin h₂ i₂ := by
  subst h₁
  subst h₂
  congr 1
  exact Fin.ext hi

/-- Key rank-vs-prefix equivalence: the `i`-th smallest element of `S` is `< m` iff `S` has
at least `i + 1` elements `< m`. -/
theorem orderEmbOfFin_lt_iff_prefixCount {n : ℕ} (S : Finset (Fin n))
    (i : Fin S.card) (m : ℕ) :
    (S.orderEmbOfFin rfl i).val < m ↔ i.val + 1 ≤ prefixCount S m := by
  rw [prefixCount_eq_card_filter_orderEmb]
  constructor
  · intro hlt
    have hsub : (Finset.univ : Finset (Fin S.card)).filter (fun j => j.val < i.val + 1) ⊆
        (Finset.univ : Finset (Fin S.card)).filter (fun j => (S.orderEmbOfFin rfl j).val < m) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hji : j ≤ i := Fin.mk_le_of_le_val (by omega)
      have heji : (S.orderEmbOfFin rfl j).val ≤ (S.orderEmbOfFin rfl i).val :=
        (S.orderEmbOfFin rfl).monotone hji
      omega
    have hcard := card_filter_val_lt (n := S.card) (k := i.val + 1) (by omega)
    exact hcard ▸ Finset.card_le_card hsub
  · contrapose!
    intro hge
    have hsub : (Finset.univ : Finset (Fin S.card)).filter
        (fun j => (S.orderEmbOfFin rfl j).val < m) ⊆
        (Finset.univ : Finset (Fin S.card)).filter (fun j => j.val < i.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hnot
      have hij : i ≤ j := Fin.mk_le_of_le_val (by omega)
      have heij : (S.orderEmbOfFin rfl i).val ≤ (S.orderEmbOfFin rfl j).val :=
        (S.orderEmbOfFin rfl).monotone hij
      omega
    have hcard := card_filter_val_lt (n := S.card) (k := i.val) (Nat.le_of_lt i.isLt)
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    omega

/-- **Prefix-Count Characterization of Gale Order:**
`GaleLe A B` holds iff `A.card = B.card` and `prefixCount B m ≤ prefixCount A m` for all `m`. -/
theorem galeLe_iff_prefixCount {n : ℕ} (A B : Finset (Fin n)) :
    GaleLe A B ↔ A.card = B.card ∧ ∀ m : ℕ, prefixCount B m ≤ prefixCount A m := by
  constructor
  · rintro ⟨hcard, hle⟩
    refine ⟨hcard, fun m => ?_⟩
    by_contra hlt
    push Not at hlt
    let k := prefixCount A m
    have hkB : k < B.card := Nat.lt_of_lt_of_le hlt (prefixCount_le_card B m)
    have hkA : k < A.card := hcard ▸ hkB
    let iA : Fin A.card := ⟨k, hkA⟩
    let iB : Fin B.card := ⟨k, hkB⟩
    have hiB_eq : B.orderEmbOfFin hcard.symm iA = B.orderEmbOfFin rfl iB :=
      orderEmbOfFin_eq_of_val_eq B hcard.symm rfl iA iB rfl
    have heB_lt : (B.orderEmbOfFin rfl iB).val < m :=
      (orderEmbOfFin_lt_iff_prefixCount B iB m).2 (by change k + 1 ≤ prefixCount B m; omega)
    have heA_le : (A.orderEmbOfFin rfl iA).val ≤ (B.orderEmbOfFin rfl iB).val := by
      rw [← hiB_eq]
      exact hle iA
    have heA_lt : (A.orderEmbOfFin rfl iA).val < m := Nat.lt_of_le_of_lt heA_le heB_lt
    have hk_bad := (orderEmbOfFin_lt_iff_prefixCount A iA m).1 heA_lt
    change k + 1 ≤ k at hk_bad
    omega
  · rintro ⟨hcard, hpref⟩
    refine ⟨hcard, fun i => ?_⟩
    let iB : Fin B.card := ⟨i.val, hcard ▸ i.isLt⟩
    have hiB_eq : B.orderEmbOfFin hcard.symm i = B.orderEmbOfFin rfl iB :=
      orderEmbOfFin_eq_of_val_eq B hcard.symm rfl i iB rfl
    rw [hiB_eq]
    let m := (B.orderEmbOfFin rfl iB).val + 1
    have h1 : i.val + 1 ≤ prefixCount B m :=
      (orderEmbOfFin_lt_iff_prefixCount B iB m).1 (by change _ < _ + 1; omega)
    have h2 : i.val + 1 ≤ prefixCount A m := le_trans h1 (hpref m)
    have h3 : (A.orderEmbOfFin rfl i).val < m :=
      (orderEmbOfFin_lt_iff_prefixCount A i m).2 h2
    change (A.orderEmbOfFin rfl i).val < (B.orderEmbOfFin rfl iB).val + 1 at h3
    exact Fin.le_def.2 (Nat.le_of_lt_succ h3)

theorem galeLe_refl {n : ℕ} (A : Finset (Fin n)) : GaleLe A A :=
  ⟨rfl, fun _ => le_rfl⟩

theorem galeLe_trans {n : ℕ} {A B C : Finset (Fin n)} (hAB : GaleLe A B) (hBC : GaleLe B C) :
    GaleLe A C := by
  rw [galeLe_iff_prefixCount] at hAB hBC ⊢
  exact ⟨hAB.1.trans hBC.1, fun m => le_trans (hBC.2 m) (hAB.2 m)⟩

theorem galeLe_antisymm {n : ℕ} {A B : Finset (Fin n)} (hAB : GaleLe A B) (hBA : GaleLe B A) :
    A = B := by
  rcases hAB with ⟨hcard, h1⟩
  rcases hBA with ⟨_, h2⟩
  have heq : ∀ i : Fin A.card, A.orderEmbOfFin rfl i = B.orderEmbOfFin hcard.symm i := by
    intro i
    apply le_antisymm (h1 i)
    let iB : Fin B.card := ⟨i.val, hcard ▸ i.isLt⟩
    have hB1 : B.orderEmbOfFin hcard.symm i = B.orderEmbOfFin rfl iB :=
      orderEmbOfFin_eq_of_val_eq B hcard.symm rfl i iB rfl
    have hA1 : A.orderEmbOfFin hcard iB = A.orderEmbOfFin rfl i :=
      orderEmbOfFin_eq_of_val_eq A hcard rfl iB i rfl
    rw [hB1, ← hA1]
    exact h2 iB
  ext x
  constructor
  · intro hx
    have hxr : x ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    rcases hxr with ⟨i, rfl⟩
    rw [heq i]
    exact Finset.orderEmbOfFin_mem B hcard.symm i
  · intro hx
    have hxr : x ∈ Set.range (B.orderEmbOfFin hcard.symm) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    rcases hxr with ⟨i, rfl⟩
    rw [← heq i]
    exact Finset.orderEmbOfFin_mem A rfl i

theorem sortedList_getElem_eq_orderEmbOfFin {n : ℕ} (A : Finset (Fin n)) :
    let s := (List.finRange n).filter (· ∈ A)
    ∃ hlen : s.length = A.card,
      ∀ k (hk : k < s.length), s[k] = A.orderEmbOfFin rfl ⟨k, hlen ▸ hk⟩ := by
  intro s
  have hsub : s.Sublist (List.finRange n) := List.filter_sublist
  have hto : s.toFinset = A := by ext x; simp [s]
  have hpw : List.Pairwise (· < ·) s :=
    pairwise_of_sublist hsub (by
      rw [List.pairwise_iff_getElem]
      intro i j _ _ hij
      simp only [List.getElem_finRange]
      exact Fin.mk_lt_of_lt_val hij)
  have hnd : s.Nodup := hsub.nodup (List.nodup_finRange n)
  have hlen : s.length = A.card := by
    rw [← List.toFinset_card_of_nodup hnd, hto]
  let f : Fin A.card → Fin n := fun i => s[i.val]'(by omega)
  have hf_mem : ∀ i : Fin A.card, f i ∈ A := fun i =>
    hto ▸ List.mem_toFinset.2 (List.getElem_mem (by omega))
  have hf_mono : StrictMono f := by
    intro i j hij
    rw [List.pairwise_iff_getElem] at hpw
    exact hpw i.val j.val (by omega) (by omega) hij
  have hf_eq : f = ⇑(A.orderEmbOfFin rfl) := Finset.orderEmbOfFin_unique rfl hf_mem hf_mono
  exact ⟨hlen, fun k hk => congrFun hf_eq ⟨k, hlen ▸ hk⟩⟩

/-- **Shifted ↔ Gale-Downward Closure:**
a family `F` on `Fin n` is left-shifted (`IsShifted F`) if and only if it is downward closed
under the Gale order `GaleLe`. -/
theorem isShifted_iff_gale_downward {n : ℕ} (F : Finset (Finset (Fin n))) :
    IsShifted F ↔ ∀ A B : Finset (Fin n), B ∈ F → GaleLe A B → A ∈ F := by
  constructor
  · intro hSh A B hBF ⟨hcard, hle⟩
    let sA := (List.finRange n).filter (· ∈ A)
    let sB := (List.finRange n).filter (· ∈ B)
    rcases sortedList_getElem_eq_orderEmbOfFin A with ⟨hlenA, hgetA⟩
    rcases sortedList_getElem_eq_orderEmbOfFin B with ⟨hlenB, hgetB⟩
    have htoA : sA.toFinset = A := by ext x; simp [sA]
    have htoB : sB.toFinset = B := by ext x; simp [sB]
    have hpwA : List.Pairwise (· < ·) sA :=
      pairwise_of_sublist List.filter_sublist (by
        rw [List.pairwise_iff_getElem]
        intro i j _ _ hij; simp only [List.getElem_finRange]; exact Fin.mk_lt_of_lt_val hij)
    have hpwB : List.Pairwise (· < ·) sB :=
      pairwise_of_sublist List.filter_sublist (by
        rw [List.pairwise_iff_getElem]
        intro i j _ _ hij; simp only [List.getElem_finRange]; exact Fin.mk_lt_of_lt_val hij)
    have hlenB' : sB.length = A.card := hlenB.trans hcard.symm
    have hcoord : ∀ k (hkA : k < sA.length) (hkB : k < sB.length), sA[k] ≤ sB[k] := by
      intro k hkA hkB
      rw [hgetA k hkA, hgetB k hkB]
      have hcast : B.orderEmbOfFin hcard.symm ⟨k, hlenA ▸ hkA⟩ =
          B.orderEmbOfFin rfl ⟨k, hlenB ▸ hkB⟩ :=
        orderEmbOfFin_eq_of_val_eq B hcard.symm rfl ⟨k, hlenA ▸ hkA⟩ ⟨k, hlenB ▸ hkB⟩ rfl
      rw [← hcast]
      exact hle ⟨k, hlenA ▸ hkA⟩
    have hres := mem_of_sorted_coord_le hSh sA sB hlenA hlenB' hpwA hpwB hcoord (htoB.symm ▸ hBF)
    exact htoA ▸ hres
  · intro hdown
    rw [isShifted_iff_mem_shiftSet]
    intro B hBF i j hij hj hi
    let A := insert i (B.erase j)
    apply hdown A B hBF
    rw [galeLe_iff_prefixCount]
    have hi_er : i ∉ B.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    have hcard : A.card = B.card := by
      dsimp only [A]
      rw [Finset.card_insert_of_notMem hi_er, Finset.card_erase_of_mem hj]
      exact Nat.sub_add_cancel (Finset.card_pos.2 ⟨j, hj⟩)
    refine ⟨hcard, fun m => ?_⟩
    by_cases hmj : m ≤ j.val
    · apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hx.1⟩), hx.2⟩
      intro hxj; subst hxj; omega
    · apply Finset.card_le_card_of_injOn (fun x => if x = j then i else x)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_coe] at hx ⊢
        by_cases hxj : x = j
        · subst hxj
          simp only [↓reduceIte]
          exact ⟨Finset.mem_insert_self i _, by omega⟩
        · simp only [hxj, ↓reduceIte]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxj, hx.1⟩), hx.2⟩
      · intro x hx y hy heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
        by_cases hxj : x = j <;> by_cases hyj : y = j
        · rw [hxj, hyj]
        · simp only [hxj, hyj, ↓reduceIte] at heq
          exact absurd (heq ▸ hy.1) hi
        · simp only [hxj, hyj, ↓reduceIte] at heq
          exact absurd (heq.symm ▸ hx.1) hi
        · simpa [hxj, hyj] using heq

/-! ## 2. Lemma 2.1 — Interval Gale–Hall Packing Criterion (`gale_hall_packing_iff`) -/

/-- **Lemma 2.1 — Interval Gale–Hall Packing Criterion (`m1-report.md`):**
Let `n ≥ s * r` and `P : Fin s → Finset (Fin n)` with `(P q).card = r` for all `q`.
There exist pairwise disjoint `r`-sets `A q ⊆ {0, …, s * r - 1}` with `GaleLe (A q) (P q)`
for all `q` if and only if `∑ q, prefixCount (P q) m ≤ m` for every `1 ≤ m < s * r`. -/
theorem gale_hall_packing_iff {n s r : ℕ} (hsr : s * r ≤ n)
    (P : Fin s → Finset (Fin n)) (hP : ∀ q, (P q).card = r) :
    (∃ A : Fin s → Finset (Fin n),
      (∀ q, GaleLe (A q) (P q)) ∧
      Pairwise (fun q₁ q₂ => Disjoint (A q₁) (A q₂)) ∧
      (∀ q, ∀ x ∈ A q, x.val < s * r)) ↔
    (∀ m : ℕ, 1 ≤ m → m < s * r → (∑ q : Fin s, prefixCount (P q) m) ≤ m) := by
  constructor
  · rintro ⟨A, hG, hDisj, _⟩ m _ hmlt
    have hmn : m ≤ n := by omega
    let B : Fin s → Finset (Fin n) := fun q => (A q).filter (fun x => x.val < m)
    have hpref : ∀ q, prefixCount (P q) m ≤ (B q).card := fun q =>
      ((galeLe_iff_prefixCount (A q) (P q)).1 (hG q)).2 m
    have hB_disj : (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint B := by
      intro q₁ _ q₂ _ hne
      exact (hDisj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hB_sub : Finset.univ.biUnion B ⊆
        (Finset.univ : Finset (Fin n)).filter (fun x => x.val < m) := by
      intro x hx
      rcases Finset.mem_biUnion.1 hx with ⟨q, _, hxq⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ x, (Finset.mem_filter.1 hxq).2⟩
    calc
      ∑ q : Fin s, prefixCount (P q) m ≤ ∑ q : Fin s, (B q).card :=
        Finset.sum_le_sum (fun q _ => hpref q)
      _ = (Finset.univ.biUnion B).card := (Finset.card_biUnion hB_disj).symm
      _ ≤ ((Finset.univ : Finset (Fin n)).filter (fun x => x.val < m)).card :=
        Finset.card_le_card hB_sub
      _ = m := card_filter_val_lt hmn
  · intro hHall
    let d : Fin s × Fin r → ℕ := fun τ =>
      min (((P τ.1).orderEmbOfFin (hP τ.1) τ.2).val + 1) (s * r)
    let t : Fin s × Fin r → Finset (Fin n) := fun τ =>
      (Finset.univ : Finset (Fin n)).filter (fun x => x.val < d τ)
    have hcond : ∀ S : Finset (Fin s × Fin r), S.card ≤ (S.biUnion t).card := by
      intro S
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · simp
      · let M := (S.image d).max' (hSne.image d)
        have hM_mem : M ∈ S.image d := Finset.max'_mem _ _
        rcases Finset.mem_image.1 hM_mem with ⟨τ₀, hτ₀S, hdτ₀⟩
        have hs_pos : 0 < s := τ₀.1.pos
        have hr_pos : 0 < r := τ₀.2.pos
        have hsr_pos : 1 ≤ s * r := Nat.mul_pos hs_pos hr_pos
        have hM_ge1 : 1 ≤ M := by
          rw [← hdτ₀]; dsimp only [d]; omega
        have hM_le_sr : M ≤ s * r := by
          rw [← hdτ₀]; dsimp only [d]; omega
        have hM_le_biUnion : M ≤ (S.biUnion t).card := by
          have hsub : t τ₀ ⊆ S.biUnion t := Finset.subset_biUnion_of_mem t hτ₀S
          have ht_card : (t τ₀).card = M := by
            dsimp only [t]
            rw [hdτ₀]
            exact card_filter_val_lt (by omega)
          exact ht_card ▸ Finset.card_le_card hsub
        suffices hS_le_M : S.card ≤ M from le_trans hS_le_M hM_le_biUnion
        by_cases hM_eq : M = s * r
        · rw [hM_eq]
          calc
            S.card ≤ Fintype.card (Fin s × Fin r) := Finset.card_le_univ S
            _ = s * r := by simp [Fintype.card_prod]
        · have hM_lt : M < s * r := by omega
          let U : Finset (Fin s × Fin r) :=
            Finset.univ.biUnion (fun q : Fin s =>
              (((Finset.univ : Finset (Fin r)).filter
                (fun i => ((P q).orderEmbOfFin (hP q) i).val < M)).map
                ⟨fun i => (q, i), fun _ _ h => (Prod.mk.inj h).2⟩))
          have hS_sub_U : S ⊆ U := by
            intro τ hτ
            have hd_le : d τ ≤ M := Finset.le_max' (S.image d) (d τ) (Finset.mem_image_of_mem d hτ)
            dsimp only [d] at hd_le
            have hval_lt : ((P τ.1).orderEmbOfFin (hP τ.1) τ.2).val < M := by omega
            simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_filter]
            exact ⟨τ.1, τ.2, hval_lt, Prod.mk.eta⟩
          have hU_disj : (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint
              (fun q : Fin s =>
                (((Finset.univ : Finset (Fin r)).filter
                  (fun i => ((P q).orderEmbOfFin (hP q) i).val < M)).map
                  ⟨fun i => (q, i), fun _ _ h => (Prod.mk.inj h).2⟩)) := by
            intro q₁ _ q₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro p hp1 hp2
            rcases Finset.mem_map.1 hp1 with ⟨_, _, rfl⟩
            rcases Finset.mem_map.1 hp2 with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj heq).1.symm
          have hslice_eq : ∀ q : Fin s,
              (((Finset.univ : Finset (Fin r)).filter
                (fun i => ((P q).orderEmbOfFin (hP q) i).val < M)).map
                ⟨fun i => (q, i), fun _ _ h => (Prod.mk.inj h).2⟩).card =
              prefixCount (P q) M := by
            intro q
            rw [Finset.card_map, prefixCount_eq_card_filter_orderEmb]
            have hPq := hP q
            cases hPq
            rfl
          calc
            S.card ≤ U.card := Finset.card_le_card hS_sub_U
            _ = ∑ q : Fin s, prefixCount (P q) M := by
              rw [Finset.card_biUnion hU_disj]
              exact Finset.sum_congr rfl (fun q _ => hslice_eq q)
            _ ≤ M := hHall M hM_ge1 hM_lt
    rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hcond with ⟨f, hfinj, hft⟩
    let A : Fin s → Finset (Fin n) := fun q => Finset.univ.image (fun i : Fin r => f (q, i))
    have hA_card : ∀ q, (A q).card = r := by
      intro q
      dsimp only [A]
      rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => (Prod.mk.inj (hfinj h)).2),
        Finset.card_univ, Fintype.card_fin]
    refine ⟨A, ?_, ?_, ?_⟩
    · intro q
      have hcard_eq : (A q).card = (P q).card := by rw [hA_card q, hP q]
      refine ⟨hcard_eq, fun k => ?_⟩
      let kR : Fin r := ⟨k.val, (hA_card q) ▸ k.isLt⟩
      have hkR_val : kR.val = k.val := rfl
      have hk_lt_r : k.val < r := (hA_card q) ▸ k.isLt
      have hk_eq : (P q).orderEmbOfFin hcard_eq.symm k = (P q).orderEmbOfFin (hP q) kR :=
        orderEmbOfFin_eq_of_val_eq (P q) hcard_eq.symm (hP q) k kR rfl
      rw [hk_eq]
      let bound := ((P q).orderEmbOfFin (hP q) kR).val + 1
      let img := ((Finset.univ : Finset (Fin r)).filter (fun j => j.val < k.val + 1)).image
        (fun j => f (q, j))
      have himg_sub : img ⊆ (A q).filter (fun x => x.val < bound) := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨j, hj, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hmem_t := Finset.mem_filter.1 (hft (q, j))
        have hj_le : j ≤ kR := Fin.mk_le_of_le_val (by rw [hkR_val]; omega)
        have hmono : ((P q).orderEmbOfFin (hP q) j).val ≤ ((P q).orderEmbOfFin (hP q) kR).val :=
          ((P q).orderEmbOfFin (hP q)).monotone hj_le
        refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
        dsimp only [d] at hmem_t
        dsimp only [bound]
        omega
      have himg_card : img.card = k.val + 1 := by
        rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => (Prod.mk.inj (hfinj h)).2)]
        exact card_filter_val_lt (n := r) (k := k.val + 1) (by omega)
      have hpref_ge : k.val + 1 ≤ prefixCount (A q) bound :=
        himg_card ▸ Finset.card_le_card himg_sub
      have hemb_lt := (orderEmbOfFin_lt_iff_prefixCount (A q) k bound).2 hpref_ge
      change ((A q).orderEmbOfFin rfl k).val < ((P q).orderEmbOfFin (hP q) kR).val + 1 at hemb_lt
      exact Fin.le_def.2 (Nat.le_of_lt_succ hemb_lt)
    · intro q₁ q₂ hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.1 hx1 with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.1 hx2 with ⟨i₂, _, heq⟩
      exact hne (Prod.mk.inj (hfinj heq.symm)).1
    · intro q x hx
      rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
      have hmem_t := (Finset.mem_filter.1 (hft (q, i))).2
      dsimp only [d] at hmem_t
      omega

/-- Exact-board corollary of Lemma 2.1 on `Fin (s * r)`. -/
theorem gale_hall_packing_on_board_iff {s r : ℕ}
    (P : Fin s → Finset (Fin (s * r))) (hP : ∀ q, (P q).card = r) :
    (∃ A : Fin s → Finset (Fin (s * r)),
      (∀ q, GaleLe (A q) (P q)) ∧
      Pairwise (fun q₁ q₂ => Disjoint (A q₁) (A q₂))) ↔
    (∀ m : ℕ, 1 ≤ m → m < s * r → (∑ q : Fin s, prefixCount (P q) m) ≤ m) := by
  rw [← gale_hall_packing_iff le_rfl P hP]
  constructor
  · rintro ⟨A, hG, hD⟩
    exact ⟨A, hG, hD, fun _ x _ => x.isLt⟩
  · rintro ⟨A, hG, hD, _⟩
    exact ⟨A, hG, hD⟩

/-! ## 3. Theorem 1(1) — Symmetric Difference & Strict Monotonicity of `franklA (3 * r + 1) r l` -/

/-- Truncation-safe `C(3m - 1, m - 2)` (`= 0` when `m < 2`). -/
def franklSub2 (m : ℕ) : ℕ :=
  if 2 ≤ m then Nat.choose (3 * m - 1) (m - 2) else 0

theorem two_mul_add_one_mul_franklSub2 {m : ℕ} (hm : 1 ≤ m) :
    (2 * m + 1) * franklSub2 m = (m - 1) * Nat.choose (3 * m - 1) (m - 1) := by
  unfold franklSub2
  by_cases hm2 : 2 ≤ m
  · simp only [hm2, ↓reduceIte]
    have h1 := Nat.choose_succ_right_eq (3 * m - 1) (m - 2)
    have ha : m - 2 + 1 = m - 1 := by omega
    have hb : 3 * m - 1 - (m - 2) = 2 * m + 1 := by omega
    rw [ha, hb] at h1
    linarith
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    simp

/-- Counting `r`-subsets with prescribed intersection sizes `(k₁, k₂, k₃)` across a 3-part
partition `I₁ ⊔ I₂ ⊔ I₃ = Finset.univ`. -/
theorem card_three_way_slice {n : ℕ} (I₁ I₂ I₃ : Finset (Fin n))
    (h12 : Disjoint I₁ I₂) (h13 : Disjoint I₁ I₃) (h23 : Disjoint I₂ I₃)
    (hu : I₁ ∪ I₂ ∪ I₃ = Finset.univ) (k₁ k₂ k₃ r : ℕ) (hr : k₁ + k₂ + k₃ = r) :
    (((Finset.univ : Finset (Fin n)).powersetCard r).filter
      (fun E => (E ∩ I₁).card = k₁ ∧ (E ∩ I₂).card = k₂ ∧ (E ∩ I₃).card = k₃)).card =
      Nat.choose I₁.card k₁ * Nat.choose I₂.card k₂ * Nat.choose I₃.card k₃ := by
  let P := ((I₁.powersetCard k₁) ×ˢ (I₂.powersetCard k₂)) ×ˢ (I₃.powersetCard k₃)
  have hP_card : P.card =
      Nat.choose I₁.card k₁ * Nat.choose I₂.card k₂ * Nat.choose I₃.card k₃ := by
    simp [P, Finset.card_product, Finset.card_powersetCard]
  rw [← hP_card]
  symm
  have hinter1 : ∀ {S₁ S₂ S₃ : Finset (Fin n)},
      S₁ ⊆ I₁ → S₂ ⊆ I₂ → S₃ ⊆ I₃ → (S₁ ∪ S₂ ∪ S₃) ∩ I₁ = S₁ := by
    intro S₁ S₂ S₃ hS₁ hS₂ hS₃
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨(hx1 | hx2) | hx3, hxI1⟩
      · exact hx1
      · exact absurd hxI1 (Finset.disjoint_right.1 h12 (hS₂ hx2))
      · exact absurd hxI1 (Finset.disjoint_right.1 h13 (hS₃ hx3))
    · intro hx1
      exact ⟨Or.inl (Or.inl hx1), hS₁ hx1⟩
  have hinter2 : ∀ {S₁ S₂ S₃ : Finset (Fin n)},
      S₁ ⊆ I₁ → S₂ ⊆ I₂ → S₃ ⊆ I₃ → (S₁ ∪ S₂ ∪ S₃) ∩ I₂ = S₂ := by
    intro S₁ S₂ S₃ hS₁ hS₂ hS₃
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨(hx1 | hx2) | hx3, hxI2⟩
      · exact absurd hxI2 (Finset.disjoint_left.1 h12 (hS₁ hx1))
      · exact hx2
      · exact absurd hxI2 (Finset.disjoint_right.1 h23 (hS₃ hx3))
    · intro hx2
      exact ⟨Or.inl (Or.inr hx2), hS₂ hx2⟩
  have hinter3 : ∀ {S₁ S₂ S₃ : Finset (Fin n)},
      S₁ ⊆ I₁ → S₂ ⊆ I₂ → S₃ ⊆ I₃ → (S₁ ∪ S₂ ∪ S₃) ∩ I₃ = S₃ := by
    intro S₁ S₂ S₃ hS₁ hS₂ hS₃
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨(hx1 | hx2) | hx3, hxI3⟩
      · exact absurd hxI3 (Finset.disjoint_left.1 h13 (hS₁ hx1))
      · exact absurd hxI3 (Finset.disjoint_left.1 h23 (hS₂ hx2))
      · exact hx3
    · intro hx3
      exact ⟨Or.inr hx3, hS₃ hx3⟩
  apply Finset.card_bij (fun p _ => p.1.1 ∪ p.1.2 ∪ p.2)
  · rintro ⟨⟨S₁, S₂⟩, S₃⟩ hp
    simp only [P, Finset.mem_product, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨⟨hS₁, hc₁⟩, ⟨hS₂, hc₂⟩⟩, ⟨hS₃, hc₃⟩⟩
    have hd12 : Disjoint S₁ S₂ := h12.mono hS₁ hS₂
    have hd13 : Disjoint S₁ S₃ := h13.mono hS₁ hS₃
    have hd23 : Disjoint S₂ S₃ := h23.mono hS₂ hS₃
    have hcard_u : (S₁ ∪ S₂ ∪ S₃).card = r := by
      rw [card_union_three_disjoint hd12 hd13 hd23, hc₁, hc₂, hc₃, hr]
    simp only [Finset.mem_filter, Finset.mem_powersetCard_univ, hcard_u, true_and]
    rw [hinter1 hS₁ hS₂ hS₃, hinter2 hS₁ hS₂ hS₃, hinter3 hS₁ hS₂ hS₃]
    exact ⟨hc₁, hc₂, hc₃⟩
  · rintro ⟨⟨S₁, S₂⟩, S₃⟩ hp ⟨⟨T₁, T₂⟩, T₃⟩ hq heq
    simp only [P, Finset.mem_product, Finset.mem_powersetCard] at hp hq
    have e1 : S₁ = T₁ := by
      rw [← hinter1 hp.1.1.1 hp.1.2.1 hp.2.1, heq, hinter1 hq.1.1.1 hq.1.2.1 hq.2.1]
    have e2 : S₂ = T₂ := by
      rw [← hinter2 hp.1.1.1 hp.1.2.1 hp.2.1, heq, hinter2 hq.1.1.1 hq.1.2.1 hq.2.1]
    have e3 : S₃ = T₃ := by
      rw [← hinter3 hp.1.1.1 hp.1.2.1 hp.2.1, heq, hinter3 hq.1.1.1 hq.1.2.1 hq.2.1]
    exact Prod.ext (Prod.ext e1 e2) e3
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_powersetCard_univ] at hE
    refine ⟨((E ∩ I₁, E ∩ I₂), E ∩ I₃), ?_, ?_⟩
    · simp only [P, Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨⟨⟨Finset.inter_subset_right, hE.2.1⟩, ⟨Finset.inter_subset_right, hE.2.2.1⟩⟩,
        ⟨Finset.inter_subset_right, hE.2.2.2⟩⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      · intro hxE
        have hxu : x ∈ I₁ ∪ I₂ ∪ I₃ := hu.symm ▸ Finset.mem_univ x
        simp only [Finset.mem_union] at hxu
        rcases hxu with (h1 | h2) | h3
        · exact Or.inl (Or.inl ⟨hxE, h1⟩)
        · exact Or.inl (Or.inr ⟨hxE, h2⟩)
        · exact Or.inr ⟨hxE, h3⟩

/-- Interval cardinality `[a, b)` in `Fin n` when `b ≤ n`. -/
theorem card_filter_val_Ico {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun x => a ≤ x.val ∧ x.val < b)).card = b - a := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n)).filter (fun x => x.val < b))
    (p := fun x : Fin n => a ≤ x.val)
  have h1 : ((Finset.univ : Finset (Fin n)).filter (fun x => x.val < b)).filter
      (fun x => a ≤ x.val) =
      (Finset.univ : Finset (Fin n)).filter (fun x => a ≤ x.val ∧ x.val < b) := by
    ext x; simp [and_comm]
  have h2 : ((Finset.univ : Finset (Fin n)).filter (fun x => x.val < b)).filter
      (fun x => ¬ a ≤ x.val) =
      (Finset.univ : Finset (Fin n)).filter (fun x => x.val < a) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact ⟨fun h => h.2, fun h => ⟨ by omega, h⟩⟩
  rw [h1, h2, card_filter_val_lt (by omega), card_filter_val_lt hbn] at hpart
  omega

/-- **Theorem 1(1) (`m1-report.md`):** Strict consecutive decrease and exact symmetric difference
identity for Frankl's shifted families `franklA (3 * r + 1) r l` (`1 ≤ l ≤ r - 1`):
`(2l + 1)(2(r - l) + 1)(|A_l| - |A_{l+1}|) = 3(r + 1) C(3l - 1, l - 1) C(3(r - l) - 1, r - l - 1)`
and `|A_{l+1}(3r + 1, r)| < |A_l(3r + 1, r)|`. -/
theorem franklA_card_diff_identity {r l : ℕ} (hl : 1 ≤ l) (hlr : l + 1 ≤ r) :
    (franklA (3 * r + 1) r (l + 1)).card < (franklA (3 * r + 1) r l).card ∧
    (2 * l + 1) * (2 * (r - l) + 1) *
      ((franklA (3 * r + 1) r l).card - (franklA (3 * r + 1) r (l + 1)).card) =
      3 * (r + 1) * Nat.choose (3 * l - 1) (l - 1) *
        Nat.choose (3 * (r - l) - 1) (r - l - 1) := by
  let n := 3 * r + 1
  let q := r - l
  have hq : 1 ≤ q := by omega
  let I₁ : Finset (Fin n) := Finset.univ.filter (fun x => x.val < 3 * l - 1)
  let I₂ : Finset (Fin n) := Finset.univ.filter (fun x => 3 * l - 1 ≤ x.val ∧ x.val < 3 * l + 2)
  let I₃ : Finset (Fin n) := Finset.univ.filter (fun x => 3 * l + 2 ≤ x.val)
  have h12 : Disjoint I₁ I₂ := Finset.disjoint_left.2 fun x hx1 hx2 => by
    simp only [I₁, I₂, Finset.mem_filter] at hx1 hx2; omega
  have h13 : Disjoint I₁ I₃ := Finset.disjoint_left.2 fun x hx1 hx3 => by
    simp only [I₁, I₃, Finset.mem_filter] at hx1 hx3; omega
  have h23 : Disjoint I₂ I₃ := Finset.disjoint_left.2 fun x hx2 hx3 => by
    simp only [I₂, I₃, Finset.mem_filter] at hx2 hx3; omega
  have hu : I₁ ∪ I₂ ∪ I₃ = Finset.univ := by
    ext x
    simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hc1 : I₁.card = 3 * l - 1 := card_filter_val_lt (by omega)
  have hc2 : I₂.card = 3 := by
    rw [card_filter_val_Ico (by omega) (by omega)]; omega
  have hc3 : I₃.card = 3 * q - 1 := by
    rw [card_filter_val_ge (by omega)]; omega
  let U := (Finset.univ : Finset (Fin n)).powersetCard r
  let Al := franklA n r l
  let Al1 := franklA n r (l + 1)
  -- Helper characterizing `E.filter (< 3l - 1)` and `E.filter (< 3l + 2)` via `I₁, I₂, I₃`
  have hflt1 : ∀ E : Finset (Fin n), E.filter (fun x => x.val < 3 * l - 1) = E ∩ I₁ := by
    intro E; ext x; simp [I₁]
  have hflt2 : ∀ E : Finset (Fin n),
      (E.filter (fun x => x.val < 3 * (l + 1) - 1)).card = (E ∩ I₁).card + (E ∩ I₂).card := by
    intro E
    have h_eq : E.filter (fun x => x.val < 3 * (l + 1) - 1) = (E ∩ I₁) ∪ (E ∩ I₂) := by
      ext x
      simp only [I₁, I₂, Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_univ,
        true_and]
      constructor
      · intro ⟨hxE, hlt⟩
        by_cases hlt1 : x.val < 3 * l - 1
        · exact Or.inl ⟨hxE, hlt1⟩
        · exact Or.inr ⟨hxE, by omega, by omega⟩
      · rintro (⟨hxE, hlt1⟩ | ⟨hxE, _, hlt2⟩)
        · exact ⟨hxE, by omega⟩
        · exact ⟨hxE, by omega⟩
    rw [h_eq, Finset.card_union_of_disjoint
      (h12.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have hsum3 : ∀ E ∈ U, (E ∩ I₁).card + (E ∩ I₂).card + (E ∩ I₃).card = r := by
    intro E hE
    have hE_eq : (E ∩ I₁) ∪ (E ∩ I₂) ∪ (E ∩ I₃) = E := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      · intro hxE
        have hxu : x ∈ I₁ ∪ I₂ ∪ I₃ := hu.symm ▸ Finset.mem_univ x
        simp only [Finset.mem_union] at hxu
        rcases hxu with (h1 | h2) | h3
        · exact Or.inl (Or.inl ⟨hxE, h1⟩)
        · exact Or.inl (Or.inr ⟨hxE, h2⟩)
        · exact Or.inr ⟨hxE, h3⟩
    have hcE : E.card = r := (Finset.mem_powersetCard.1 hE).2
    rw [← hcE]
    conv_rhs => rw [← hE_eq]
    exact (card_union_three_disjoint
      (h12.mono Finset.inter_subset_right Finset.inter_subset_right)
      (h13.mono Finset.inter_subset_right Finset.inter_subset_right)
      (h23.mono Finset.inter_subset_right Finset.inter_subset_right)).symm
  -- Count `Al \ Al1`
  have hsdiff1_eq : Al \ Al1 = U.filter
      (fun E => (E ∩ I₁).card = l ∧ (E ∩ I₂).card = 0 ∧ (E ∩ I₃).card = q) := by
    ext E
    simp only [Al, Al1, franklA, Finset.mem_sdiff, Finset.mem_filter, hflt1, hflt2]
    constructor
    · rintro ⟨⟨hEU, hge⟩, hnot⟩
      have hnot' : ¬ l + 1 ≤ (E ∩ I₁).card + (E ∩ I₂).card := fun h => hnot ⟨hEU, h⟩
      have hs3 := hsum3 E hEU
      exact ⟨hEU, by omega, by omega, by omega⟩
    · rintro ⟨hEU, ha, hb, _⟩
      exact ⟨⟨hEU, by omega⟩, fun ⟨_, hge⟩ => by omega⟩
  have hsdiff1_card : (Al \ Al1).card =
      Nat.choose (3 * l - 1) l * Nat.choose (3 * q - 1) q := by
    rw [hsdiff1_eq, card_three_way_slice I₁ I₂ I₃ h12 h13 h23 hu l 0 q r (by omega),
      hc1, hc2, hc3]
    simp
  -- Count `Al1 \ Al` as disjoint union of up to 3 slices
  let S_a := U.filter
    (fun E => (E ∩ I₁).card = l - 1 ∧ (E ∩ I₂).card = 2 ∧ (E ∩ I₃).card = q - 1)
  let S_b := if 2 ≤ q then U.filter
    (fun E => (E ∩ I₁).card = l - 1 ∧ (E ∩ I₂).card = 3 ∧ (E ∩ I₃).card = q - 2) else ∅
  let S_c := if 2 ≤ l then U.filter
    (fun E => (E ∩ I₁).card = l - 2 ∧ (E ∩ I₂).card = 3 ∧ (E ∩ I₃).card = q - 1) else ∅
  have hsdiff2_eq : Al1 \ Al = S_a ∪ S_b ∪ S_c := by
    ext E
    simp only [Al, Al1, franklA, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      hflt1, hflt2]
    constructor
    · rintro ⟨⟨hEU, hge⟩, hnot⟩
      have hlt : (E ∩ I₁).card < l := by
        by_contra hge1; exact hnot ⟨hEU, by omega⟩
      have hb_le3 : (E ∩ I₂).card ≤ 3 :=
        hc2 ▸ Finset.card_le_card Finset.inter_subset_right
      have hs3 := hsum3 E hEU
      have hcases : ((E ∩ I₁).card = l - 1 ∧ (E ∩ I₂).card = 2) ∨
          ((E ∩ I₁).card = l - 1 ∧ (E ∩ I₂).card = 3) ∨
          ((E ∩ I₁).card = l - 2 ∧ (E ∩ I₂).card = 3 ∧ 2 ≤ l) := by omega
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hl2⟩
      · exact Or.inl (Or.inl (Finset.mem_filter.2 ⟨hEU, ha, hb, by omega⟩))
      · have hq2 : 2 ≤ q := by omega
        refine Or.inl (Or.inr ?_)
        dsimp only [S_b]
        simp only [hq2, ↓reduceIte, Finset.mem_filter]
        exact ⟨hEU, ha, hb, by omega⟩
      · refine Or.inr ?_
        dsimp only [S_c]
        simp only [hl2, ↓reduceIte, Finset.mem_filter]
        exact ⟨hEU, ha, hb, by omega⟩
    · intro hmem
      rcases hmem with (ha | hb) | hc
      · simp only [S_a, Finset.mem_filter] at ha
        exact ⟨⟨ha.1, by omega⟩, fun ⟨_, h⟩ => by omega⟩
      · dsimp only [S_b] at hb
        split at hb
        · simp only [Finset.mem_filter] at hb
          exact ⟨⟨hb.1, by omega⟩, fun ⟨_, h⟩ => by omega⟩
        · cases hb
      · dsimp only [S_c] at hc
        split at hc
        · rename_i hl2
          simp only [Finset.mem_filter] at hc
          exact ⟨⟨hc.1, by omega⟩, fun ⟨_, h⟩ => by omega⟩
        · cases hc
  have hd_ab : Disjoint S_a S_b := Finset.disjoint_left.2 fun E ha hb => by
    simp only [S_a, Finset.mem_filter] at ha
    dsimp only [S_b] at hb
    split at hb
    · simp only [Finset.mem_filter] at hb; omega
    · cases hb
  have hd_ac : Disjoint S_a S_c := Finset.disjoint_left.2 fun E ha hc => by
    simp only [S_a, Finset.mem_filter] at ha
    dsimp only [S_c] at hc
    split at hc
    · simp only [Finset.mem_filter] at hc; omega
    · cases hc
  have hd_bc : Disjoint S_b S_c := Finset.disjoint_left.2 fun E hb hc => by
    dsimp only [S_b] at hb
    dsimp only [S_c] at hc
    split at hb
    · split at hc
      · rename_i hq2 hl2
        simp only [Finset.mem_filter] at hb hc; omega
      · cases hc
    · cases hb
  have hSa_card : S_a.card =
      3 * Nat.choose (3 * l - 1) (l - 1) * Nat.choose (3 * q - 1) (q - 1) := by
    dsimp only [S_a]
    rw [card_three_way_slice I₁ I₂ I₃ h12 h13 h23 hu (l - 1) 2 (q - 1) r (by omega),
      hc1, hc2, hc3]
    have hc32 : Nat.choose 3 2 = 3 := by decide
    rw [hc32]
    ring
  have hSb_card : S_b.card = Nat.choose (3 * l - 1) (l - 1) * franklSub2 q := by
    dsimp only [S_b, franklSub2]
    split
    · rename_i hq2
      rw [card_three_way_slice I₁ I₂ I₃ h12 h13 h23 hu (l - 1) 3 (q - 2) r (by omega),
        hc1, hc2, hc3]
      have hc33 : Nat.choose 3 3 = 1 := by decide
      rw [hc33]
      ring
    · simp
  have hSc_card : S_c.card = franklSub2 l * Nat.choose (3 * q - 1) (q - 1) := by
    dsimp only [S_c, franklSub2]
    split
    · rename_i hl2
      rw [card_three_way_slice I₁ I₂ I₃ h12 h13 h23 hu (l - 2) 3 (q - 1) r (by omega),
        hc1, hc2, hc3]
      have hc33 : Nat.choose 3 3 = 1 := by decide
      rw [hc33]
      ring
    · simp
  have hsdiff2_card : (Al1 \ Al).card =
      3 * Nat.choose (3 * l - 1) (l - 1) * Nat.choose (3 * q - 1) (q - 1) +
      Nat.choose (3 * l - 1) (l - 1) * franklSub2 q +
      franklSub2 l * Nat.choose (3 * q - 1) (q - 1) := by
    rw [hsdiff2_eq, card_union_three_disjoint hd_ab hd_ac hd_bc, hSa_card, hSb_card, hSc_card]
  -- Algebraic simplification
  let Bl := Nat.choose (3 * l - 1) (l - 1)
  let Bq := Nat.choose (3 * q - 1) (q - 1)
  have hBl_pos : 0 < Bl := Nat.choose_pos (by omega)
  have hBq_pos : 0 < Bq := Nat.choose_pos (by omega)
  have hsdiff1_B : (Al \ Al1).card = 4 * Bl * Bq := by
    rw [hsdiff1_card, choose_three_mul_sub_one hl, choose_three_mul_sub_one hq]
    dsimp only [Bl, Bq]
    ring
  have hsub_l := two_mul_add_one_mul_franklSub2 hl
  have hsub_q := two_mul_add_one_mul_franklSub2 hq
  have hscaled_eq : (2 * l + 1) * (2 * q + 1) * (Al1 \ Al).card +
      3 * (r + 1) * Bl * Bq =
      (2 * l + 1) * (2 * q + 1) * (Al \ Al1).card := by
    rw [hsdiff1_B, hsdiff2_card]
    change (2 * l + 1) * (2 * q + 1) * (3 * Bl * Bq + Bl * franklSub2 q + franklSub2 l * Bq) +
        3 * (r + 1) * Bl * Bq =
      (2 * l + 1) * (2 * q + 1) * (4 * Bl * Bq)
    change (2 * l + 1) * franklSub2 l = (l - 1) * Bl at hsub_l
    change (2 * q + 1) * franklSub2 q = (q - 1) * Bq at hsub_q
    have hl_dec : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have hq_dec : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rcases hl_dec with ⟨l', hll'⟩
    rcases hq_dec with ⟨q', hqq'⟩
    have hr_eq : r = (l' + 1) + (q' + 1) := by omega
    rw [hll'] at hsub_l
    rw [hqq'] at hsub_q
    rw [hr_eq, hll', hqq']
    simp only [Nat.add_sub_cancel] at hsub_l hsub_q
    calc
      (2 * (l' + 1) + 1) * (2 * (q' + 1) + 1) *
          (3 * Bl * Bq + Bl * franklSub2 (q' + 1) + franklSub2 (l' + 1) * Bq) +
          3 * (l' + 1 + (q' + 1) + 1) * Bl * Bq
        = 3 * (2 * (l' + 1) + 1) * (2 * (q' + 1) + 1) * Bl * Bq +
          (2 * (l' + 1) + 1) * Bl * ((2 * (q' + 1) + 1) * franklSub2 (q' + 1)) +
          (2 * (q' + 1) + 1) * ((2 * (l' + 1) + 1) * franklSub2 (l' + 1)) * Bq +
          3 * (l' + 1 + (q' + 1) + 1) * Bl * Bq := by ring
      _ = 3 * (2 * (l' + 1) + 1) * (2 * (q' + 1) + 1) * Bl * Bq +
          (2 * (l' + 1) + 1) * Bl * (q' * Bq) +
          (2 * (q' + 1) + 1) * (l' * Bl) * Bq +
          3 * (l' + 1 + (q' + 1) + 1) * Bl * Bq := by rw [hsub_q, hsub_l]
      _ = (2 * (l' + 1) + 1) * (2 * (q' + 1) + 1) * (4 * Bl * Bq) := by ring
  have hlt_sdiff : (Al1 \ Al).card < (Al \ Al1).card := by
    have hpos_rhs : 0 < 3 * (r + 1) * Bl * Bq := by positivity
    have hlt_mul : (2 * l + 1) * (2 * q + 1) * (Al1 \ Al).card <
        (2 * l + 1) * (2 * q + 1) * (Al \ Al1).card := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hAl_split : Al.card = (Al ∩ Al1).card + (Al \ Al1).card := by
    rw [Finset.card_inter_add_card_sdiff]
  have hAl1_split : Al1.card = (Al ∩ Al1).card + (Al1 \ Al).card := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
  have hAl1_lt : Al1.card < Al.card := by omega
  have hdiff_eq : Al.card - Al1.card = (Al \ Al1).card - (Al1 \ Al).card := by omega
  refine ⟨hAl1_lt, ?_⟩
  change (2 * l + 1) * (2 * q + 1) * (Al.card - Al1.card) = 3 * (r + 1) * Bl * Bq
  rw [hdiff_eq, Nat.mul_sub_left_distrib]
  omega

/-- Strict consecutive decrease of `franklA (3 * r + 1) r l`. -/
theorem franklA_card_lt_succ {r l : ℕ} (hl : 1 ≤ l) (hlr : l + 1 ≤ r) :
    (franklA (3 * r + 1) r (l + 1)).card < (franklA (3 * r + 1) r l).card :=
  (franklA_card_diff_identity hl hlr).1

/-- Strict anti-monotonicity `|A_{l₂}| < |A_{l₁}|` for `1 ≤ l₁ < l₂ ≤ r`. -/
theorem franklA_strict_anti {r l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (hlt : l₁ < l₂) (hl₂ : l₂ ≤ r) :
    (franklA (3 * r + 1) r l₂).card < (franklA (3 * r + 1) r l₁).card := by
  induction l₂ with
  | zero => omega
  | succ k ih =>
    by_cases heq : l₁ = k
    · subst heq
      exact franklA_card_lt_succ hl₁ hl₂
    · exact lt_trans (franklA_card_lt_succ (by omega) hl₂) (ih (by omega) (by omega))

/-- Every Frankl family `A_l(3r + 1, r)` (`1 ≤ l ≤ r`) has size at most `|starTwoFamily (3r + 1) r|`. -/
theorem franklA_card_le_starTwo {r l : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r) :
    (franklA (3 * r + 1) r l).card ≤ (starTwoFamily (3 * r + 1) r).card := by
  rw [← franklA_one_eq_starTwo]
  by_cases hl1 : l = 1
  · subst hl1; exact le_rfl
  · exact le_of_lt (franklA_strict_anti le_rfl (by omega) hlr)

/-! ## 4. `[j]`-Avoider Invariant & Theorem 2 (`hybridH r j` & Refutation of `Conjecture H`) -/

/-- `HasDisjointAvoiders j F` holds iff `F` contains two disjoint edges avoiding `{0, …, j - 1}`
(matching `(B ∪ C) ∩ [j] = ∅` in 1-indexed notation). -/
def HasDisjointAvoiders {n : ℕ} (j : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∃ B ∈ F, ∃ C ∈ F, Disjoint B C ∧ (∀ x ∈ B, j ≤ x.val) ∧ (∀ x ∈ C, j ≤ x.val)

instance decidableHasDisjointAvoiders {n : ℕ} (j : ℕ) (F : Finset (Finset (Fin n))) :
    Decidable (HasDisjointAvoiders j F) :=
  inferInstanceAs (Decidable (∃ B ∈ F, ∃ C ∈ F, Disjoint B C ∧ (∀ x ∈ B, j ≤ x.val) ∧ (∀ x ∈ C, j ≤ x.val)))

theorem hasDisjointAvoiders_anti {n : ℕ} {j₁ j₂ : ℕ} (h : j₁ ≤ j₂)
    {F : Finset (Finset (Fin n))} (h2 : HasDisjointAvoiders j₂ F) :
    HasDisjointAvoiders j₁ F := by
  rcases h2 with ⟨B, hB, C, hC, hd, hb, hc⟩
  exact ⟨B, hB, C, hC, hd, fun x hx => le_trans h (hb x hx), fun x hx => le_trans h (hc x hx)⟩

/-- Exact `[j]`-avoider matching invariant `J(F) ∈ {-1, 0, …, r - 1}` (`m1-report.md` Section 1):
`-1` if `F` has no two disjoint edges, and `max {j ∈ {0, …, r - 1} | HasDisjointAvoiders j F}`
otherwise. -/
def jInvariant {n : ℕ} (r : ℕ) (F : Finset (Finset (Fin n))) : ℤ :=
  let S := (Finset.range r).filter (fun j => HasDisjointAvoiders j F)
  if hS : S.Nonempty then ((S.max' hS : ℕ) : ℤ) else -1

theorem jInvariant_eq_of_avoiders {n r j : ℕ} (hjr : j < r) {F : Finset (Finset (Fin n))}
    (hyes : HasDisjointAvoiders j F)
    (hno : j + 1 < r → ¬ HasDisjointAvoiders (j + 1) F) :
    jInvariant r F = (j : ℤ) := by
  dsimp only [jInvariant]
  have hjS : j ∈ (Finset.range r).filter (fun k => HasDisjointAvoiders k F) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hjr, hyes⟩
  split
  · rename_i hS
    congr 1
    apply le_antisymm
    · apply Finset.max'_le _ hS
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      by_contra hgt
      have hj1_le : j + 1 ≤ k := by omega
      have hj1_lt : j + 1 < r := by omega
      exact hno hj1_lt (hasDisjointAvoiders_anti hj1_le hk.2)
    · exact Finset.le_max' _ j hjS
  · rename_i hnot
    exact absurd ⟨j, hjS⟩ hnot

/-- First principal downset `⟨M^(1)⟩_↓ = {E ∈ A_j(3r + 1, r) | prefixCount E (r + 2j + 1) ≥ j + 1}`
of the Hybrid Hilton–Milner–Frankl family `H_{r, j}`. -/
def hybridM1Down (r j : ℕ) : Finset (Finset (Fin (3 * r + 1))) :=
  ((Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r).filter
    (fun E => j ≤ prefixCount E (3 * j - 1) ∧ j + 1 ≤ prefixCount E (r + 2 * j + 1))

/-- Second principal downset `⟨M^(2)⟩_↓ = {E ∈ C([3r + 1], r) | prefixCount E (r + 2j + 1) ≥ r}`
(`= C([r + 2j + 1], r)`) of `H_{r, j}`. -/
def hybridM2Down (r j : ℕ) : Finset (Finset (Fin (3 * r + 1))) :=
  ((Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r).filter
    (fun E => r ≤ prefixCount E (r + 2 * j + 1))

/-- **Hybrid Hilton–Milner–Frankl Family `H_{r, j}` (`m1-report.md` Theorem 2):**
2-generator shifted `r`-uniform family on `Fin (3r + 1)` (`r ≥ 2`, `1 ≤ j ≤ r - 1`). -/
def hybridH (r j : ℕ) : Finset (Finset (Fin (3 * r + 1))) :=
  hybridM1Down r j ∪ hybridM2Down r j

/-- Explicit first Gale generator `M^(1)` of `hybridH r j` on `Fin (3r + 1)` (0-indexed:
`{2j - 1, …, 3j - 2} ∪ {r + 2j} ∪ {2r + j + 2, …, 3r}`). -/
def hybridGen1 (r j : ℕ) : Finset (Fin (3 * r + 1)) :=
  (Finset.univ : Finset (Fin (3 * r + 1))).filter (fun x =>
    (2 * j - 1 ≤ x.val ∧ x.val < 3 * j - 1) ∨
    x.val = r + 2 * j ∨
    2 * r + j + 2 ≤ x.val)

/-- Explicit second Gale generator `M^(2)` of `hybridH r j` on `Fin (3r + 1)` (0-indexed:
`{2j + 1, …, r + 2j}`). -/
def hybridGen2 (r j : ℕ) : Finset (Fin (3 * r + 1)) :=
  (Finset.univ : Finset (Fin (3 * r + 1))).filter (fun x =>
    2 * j + 1 ≤ x.val ∧ x.val < r + 2 * j + 1)

theorem prefixCount_step_bound {n : ℕ} (E : Finset (Fin n)) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (hm₂ : m₂ ≤ n) :
    prefixCount E m₂ ≤ prefixCount E m₁ + (m₂ - m₁) := by
  have hsub : E.filter (fun x => x.val < m₂) ⊆
      E.filter (fun x => x.val < m₁) ∪
      (Finset.univ : Finset (Fin n)).filter (fun x => m₁ ≤ x.val ∧ x.val < m₂) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hx ⊢
    by_cases hlt : x.val < m₁
    · exact Or.inl ⟨hx.1, hlt⟩
    · exact Or.inr ⟨by omega, hx.2⟩
  calc
    prefixCount E m₂ ≤ (E.filter (fun x => x.val < m₁) ∪
        (Finset.univ : Finset (Fin n)).filter (fun x => m₁ ≤ x.val ∧ x.val < m₂)).card :=
      Finset.card_le_card hsub
    _ ≤ prefixCount E m₁ +
        ((Finset.univ : Finset (Fin n)).filter (fun x => m₁ ≤ x.val ∧ x.val < m₂)).card :=
      Finset.card_union_le _ _
    _ = prefixCount E m₁ + (m₂ - m₁) := by rw [card_filter_val_Ico hm hm₂]

theorem mem_hybridM2Down_iff_galeLe {r j : ℕ} (_hj : 1 ≤ j) (hjr : j + 1 ≤ r)
    (E : Finset (Fin (3 * r + 1))) :
    E ∈ hybridM2Down r j ↔ GaleLe E (hybridGen2 r j) := by
  have hgen2_card : (hybridGen2 r j).card = r := by
    unfold hybridGen2
    rw [card_filter_val_Ico (by omega) (by omega)]
    omega
  rw [galeLe_iff_prefixCount, hgen2_card]
  simp only [hybridM2Down, Finset.mem_filter, Finset.mem_powersetCard_univ]
  refine and_congr_right fun hEcard => ?_
  constructor
  · intro hpref m
    by_cases hm1 : m ≤ 2 * j + 1
    · have hz : prefixCount (hybridGen2 r j) m = 0 := by
        rw [prefixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        simp only [hybridGen2, Finset.mem_filter] at hx; omega
      omega
    · by_cases hm2 : m ≤ r + 2 * j + 1
      · have hpc2 : prefixCount (hybridGen2 r j) m = m - (2 * j + 1) := by
          have heq : (hybridGen2 r j).filter (fun x => x.val < m) =
              (Finset.univ : Finset (Fin (3 * r + 1))).filter
                (fun x => 2 * j + 1 ≤ x.val ∧ x.val < m) := by
            ext x
            simp only [hybridGen2, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, by omega⟩, h3⟩⟩
          unfold prefixCount
          rw [heq, card_filter_val_Ico (by omega) (by omega)]
        have hstep := prefixCount_step_bound E hm2 (by omega)
        omega
      · have hle_r := prefixCount_le_card (hybridGen2 r j) m
        have hmono := prefixCount_mono E (show r + 2 * j + 1 ≤ m by omega)
        omega
  · intro hall
    have hpc_full : prefixCount (hybridGen2 r j) (r + 2 * j + 1) = r := by
      have heq : (hybridGen2 r j).filter (fun x => x.val < r + 2 * j + 1) = hybridGen2 r j := by
        ext x
        simp only [hybridGen2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, h.2⟩⟩
      unfold prefixCount
      rw [heq, hgen2_card]
    have hall_K := hall (r + 2 * j + 1)
    rwa [hpc_full] at hall_K

theorem mem_hybridM1Down_iff_galeLe {r j : ℕ} (hj : 1 ≤ j) (hjr : j + 1 ≤ r)
    (E : Finset (Fin (3 * r + 1))) :
    E ∈ hybridM1Down r j ↔ GaleLe E (hybridGen1 r j) := by
  let n := 3 * r + 1
  let B₁ : Finset (Fin n) := Finset.univ.filter (fun x => 2 * j - 1 ≤ x.val ∧ x.val < 3 * j - 1)
  let B₂ : Finset (Fin n) := {⟨r + 2 * j, by omega⟩}
  let B₃ : Finset (Fin n) := Finset.univ.filter (fun x => 2 * r + j + 2 ≤ x.val)
  have hgen1_eq : hybridGen1 r j = B₁ ∪ B₂ ∪ B₃ := by
    ext x
    simp only [hybridGen1, B₁, B₂, B₃, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_singleton, Fin.ext_iff]
    tauto
  have hd12 : Disjoint B₁ B₂ := Finset.disjoint_left.2 fun x hx1 hx2 => by
    simp only [B₁, B₂, Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at hx1 hx2; omega
  have hd13 : Disjoint B₁ B₃ := Finset.disjoint_left.2 fun x hx1 hx3 => by
    simp only [B₁, B₃, Finset.mem_filter] at hx1 hx3; omega
  have hd23 : Disjoint B₂ B₃ := Finset.disjoint_left.2 fun x hx2 hx3 => by
    simp only [B₂, B₃, Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at hx2 hx3; omega
  have hgen1_card : (hybridGen1 r j).card = r := by
    rw [hgen1_eq, card_union_three_disjoint hd12 hd13 hd23,
      card_filter_val_Ico (by omega) (by omega), Finset.card_singleton,
      card_filter_val_ge (by omega)]
    omega
  have hpc_split : ∀ m : ℕ, prefixCount (hybridGen1 r j) m =
      prefixCount B₁ m + prefixCount B₂ m + prefixCount B₃ m := by
    intro m
    unfold prefixCount
    rw [hgen1_eq, Finset.filter_union, Finset.filter_union]
    exact card_union_three_disjoint
      (hd12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (hd13.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (hd23.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [galeLe_iff_prefixCount, hgen1_card]
  simp only [hybridM1Down, Finset.mem_filter, Finset.mem_powersetCard_univ]
  refine and_congr_right fun hEcard => ?_
  constructor
  · rintro ⟨hp1, hp2⟩ m
    by_cases hm1 : m ≤ 2 * j - 1
    · have hz : prefixCount (hybridGen1 r j) m = 0 := by
        rw [prefixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; simp only [hybridGen1, Finset.mem_filter] at hx; omega
      omega
    · by_cases hm2 : m ≤ 3 * j - 1
      · have hB1 : prefixCount B₁ m = m - (2 * j - 1) := by
          have heq : B₁.filter (fun x => x.val < m) =
              (Finset.univ : Finset (Fin n)).filter (fun x => 2 * j - 1 ≤ x.val ∧ x.val < m) := by
            ext x; simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          unfold prefixCount; rw [heq, card_filter_val_Ico (by omega) (by omega)]
        have hB2 : prefixCount B₂ m = 0 := by
          rw [prefixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx; simp only [B₂, Finset.mem_singleton, Fin.ext_iff] at hx; omega
        have hB3 : prefixCount B₃ m = 0 := by
          rw [prefixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx; simp only [B₃, Finset.mem_filter] at hx; omega
        have hstep := prefixCount_step_bound E hm2 (by omega)
        rw [hpc_split, hB1, hB2, hB3]
        omega
      · by_cases hm3 : m ≤ r + 2 * j
        · have hB1 : prefixCount B₁ m = j := by
            have heq : B₁.filter (fun x => x.val < m) = B₁ :=
              Finset.filter_true_of_mem fun x hx => by
                simp only [B₁, Finset.mem_filter] at hx; omega
            unfold prefixCount; rw [heq, card_filter_val_Ico (by omega) (by omega)]; omega
          have hB2 : prefixCount B₂ m = 0 := by
            rw [prefixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hx; simp only [B₂, Finset.mem_singleton, Fin.ext_iff] at hx; omega
          have hB3 : prefixCount B₃ m = 0 := by
            rw [prefixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hx; simp only [B₃, Finset.mem_filter] at hx; omega
          have hmono := prefixCount_mono E (show 3 * j - 1 ≤ m by omega)
          rw [hpc_split, hB1, hB2, hB3]; omega
        · by_cases hm4 : m ≤ 2 * r + j + 2
          · have hB1 : prefixCount B₁ m = j := by
              have heq : B₁.filter (fun x => x.val < m) = B₁ :=
                Finset.filter_true_of_mem fun x hx => by
                  simp only [B₁, Finset.mem_filter] at hx; omega
              unfold prefixCount; rw [heq, card_filter_val_Ico (by omega) (by omega)]; omega
            have hB2 : prefixCount B₂ m = 1 := by
              have heq : B₂.filter (fun x => x.val < m) = B₂ :=
                Finset.filter_true_of_mem fun x hx => by
                  simp only [B₂, Finset.mem_singleton, Fin.ext_iff] at hx; omega
              unfold prefixCount; rw [heq, Finset.card_singleton]
            have hB3 : prefixCount B₃ m = 0 := by
              rw [prefixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro x hx; simp only [B₃, Finset.mem_filter] at hx; omega
            have hmono := prefixCount_mono E (show r + 2 * j + 1 ≤ m by omega)
            rw [hpc_split, hB1, hB2, hB3]; omega
          · by_cases hm5 : m ≤ 3 * r + 1
            · have hB1 : prefixCount B₁ m = j := by
                have heq : B₁.filter (fun x => x.val < m) = B₁ :=
                  Finset.filter_true_of_mem fun x hx => by
                    simp only [B₁, Finset.mem_filter] at hx; omega
                unfold prefixCount; rw [heq, card_filter_val_Ico (by omega) (by omega)]; omega
              have hB2 : prefixCount B₂ m = 1 := by
                have heq : B₂.filter (fun x => x.val < m) = B₂ :=
                  Finset.filter_true_of_mem fun x hx => by
                    simp only [B₂, Finset.mem_singleton, Fin.ext_iff] at hx; omega
                unfold prefixCount; rw [heq, Finset.card_singleton]
              have hB3 : prefixCount B₃ m = m - (2 * r + j + 2) := by
                have heq : B₃.filter (fun x => x.val < m) =
                    (Finset.univ : Finset (Fin n)).filter
                      (fun x => 2 * r + j + 2 ≤ x.val ∧ x.val < m) := by
                  ext x; simp only [B₃, Finset.mem_filter, Finset.mem_univ, true_and]
                unfold prefixCount; rw [heq, card_filter_val_Ico (by omega) hm5]
              have hE_all : prefixCount E (3 * r + 1) = r := by
                have heq : E.filter (fun x => x.val < 3 * r + 1) = E :=
                  Finset.filter_true_of_mem fun x _ => x.isLt
                unfold prefixCount; rw [heq, hEcard]
              have hstep := prefixCount_step_bound E hm5 le_rfl
              rw [hpc_split, hB1, hB2, hB3]
              omega
            · have hE_all : prefixCount E m = r := by
                have heq : E.filter (fun x => x.val < m) = E :=
                  Finset.filter_true_of_mem fun x _ => by have := x.isLt; omega
                unfold prefixCount; rw [heq, hEcard]
              have hle := prefixCount_le_card (hybridGen1 r j) m
              omega
  · intro hall
    have h1 : prefixCount (hybridGen1 r j) (3 * j - 1) = j := by
      rw [hpc_split]
      have hB1 : prefixCount B₁ (3 * j - 1) = j := by
        have heq : B₁.filter (fun x => x.val < 3 * j - 1) = B₁ :=
          Finset.filter_true_of_mem fun x hx => by simp only [B₁, Finset.mem_filter] at hx; omega
        unfold prefixCount; rw [heq, card_filter_val_Ico (by omega) (by omega)]; omega
      have hB2 : prefixCount B₂ (3 * j - 1) = 0 := by
        rw [prefixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; simp only [B₂, Finset.mem_singleton, Fin.ext_iff] at hx; omega
      have hB3 : prefixCount B₃ (3 * j - 1) = 0 := by
        rw [prefixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; simp only [B₃, Finset.mem_filter] at hx; omega
      omega
    have h2 : prefixCount (hybridGen1 r j) (r + 2 * j + 1) = j + 1 := by
      rw [hpc_split]
      have hB1 : prefixCount B₁ (r + 2 * j + 1) = j := by
        have heq : B₁.filter (fun x => x.val < r + 2 * j + 1) = B₁ :=
          Finset.filter_true_of_mem fun x hx => by simp only [B₁, Finset.mem_filter] at hx; omega
        unfold prefixCount; rw [heq, card_filter_val_Ico (by omega) (by omega)]; omega
      have hB2 : prefixCount B₂ (r + 2 * j + 1) = 1 := by
        have heq : B₂.filter (fun x => x.val < r + 2 * j + 1) = B₂ :=
          Finset.filter_true_of_mem fun x hx => by
            simp only [B₂, Finset.mem_singleton, Fin.ext_iff] at hx; omega
        unfold prefixCount; rw [heq, Finset.card_singleton]
      have hB3 : prefixCount B₃ (r + 2 * j + 1) = 0 := by
        rw [prefixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; simp only [B₃, Finset.mem_filter] at hx; omega
      omega
    have hall1 := hall (3 * j - 1)
    have hall2 := hall (r + 2 * j + 1)
    rw [h1] at hall1
    rw [h2] at hall2
    exact ⟨hall1, hall2⟩

/-- **2-Generator Gale Characterization of `hybridH r j`:**
`E ∈ hybridH r j ↔ GaleLe E (hybridGen1 r j) ∨ GaleLe E (hybridGen2 r j)`. -/
theorem mem_hybridH_iff_galeLe {r j : ℕ} (hj : 1 ≤ j) (hjr : j + 1 ≤ r)
    (E : Finset (Fin (3 * r + 1))) :
    E ∈ hybridH r j ↔ GaleLe E (hybridGen1 r j) ∨ GaleLe E (hybridGen2 r j) := by
  simp only [hybridH, Finset.mem_union,
    mem_hybridM1Down_iff_galeLe hj hjr, mem_hybridM2Down_iff_galeLe hj hjr]

theorem hybridH_isUniform (r j : ℕ) : IsUniform r (hybridH r j) := by
  intro E hE
  simp only [hybridH, hybridM1Down, hybridM2Down, Finset.mem_union, Finset.mem_filter,
    Finset.mem_powersetCard_univ] at hE
  rcases hE with h | h <;> exact h.1

theorem hybridH_isShifted {r j : ℕ} (hj : 1 ≤ j) (hjr : j + 1 ≤ r) :
    IsShifted (hybridH r j) := by
  rw [isShifted_iff_gale_downward]
  intro A B hB hAB
  rw [mem_hybridH_iff_galeLe hj hjr] at hB ⊢
  rcases hB with h1 | h2
  · exact Or.inl (galeLe_trans hAB h1)
  · exact Or.inr (galeLe_trans hAB h2)

/-- **Theorem 2(1a) (`m1-report.md`):** `NoThreeMatching (hybridH r j)` for all `r ≥ 2, 1 ≤ j ≤ r - 1`. -/
theorem hybridH_noThreeMatching {r j : ℕ} (hj : 1 ≤ j) (hjr : j + 1 ≤ r) :
    NoThreeMatching (hybridH r j) := by
  rintro ⟨E₁, h1, E₂, h2, E₃, h3, hd12, hd13, hd23⟩
  let K := r + 2 * j + 1
  have hsum_pref : ∀ m : ℕ, m ≤ 3 * r + 1 →
      prefixCount E₁ m + prefixCount E₂ m + prefixCount E₃ m ≤ m := by
    intro m hm
    let B₁ := E₁.filter (fun x => x.val < m)
    let B₂ := E₂.filter (fun x => x.val < m)
    let B₃ := E₃.filter (fun x => x.val < m)
    have hsub : B₁ ∪ B₂ ∪ B₃ ⊆ (Finset.univ : Finset (Fin (3 * r + 1))).filter (fun x => x.val < m) := by
      intro x hx
      simp only [B₁, B₂, B₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with (h | h) | h <;> exact h.2
    have hdB12 : Disjoint B₁ B₂ := hd12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdB13 : Disjoint B₁ B₃ := hd13.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdB23 : Disjoint B₂ B₃ := hd23.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [card_union_three_disjoint hdB12 hdB13 hdB23, card_filter_val_lt hm] at hle
    exact hle
  have hm_3j := hsum_pref (3 * j - 1) (by omega)
  have hm_K := hsum_pref K (by omega)
  simp only [hybridH, hybridM1Down, hybridM2Down, Finset.mem_union, Finset.mem_filter] at h1 h2 h3
  rcases h1 with ⟨_, h1a, h1b⟩ | ⟨_, h1c⟩ <;>
  rcases h2 with ⟨_, h2a, h2b⟩ | ⟨_, h2c⟩ <;>
  rcases h3 with ⟨_, h3a, h3b⟩ | ⟨_, h3c⟩ <;>
  dsimp only [K] at hm_K <;> omega

/-- **Theorem 2(1b) (`m1-report.md`):** `jInvariant r (hybridH r j) = j` for all `r ≥ 2, 1 ≤ j ≤ r - 1`. -/
theorem hybridH_jInvariant {r j : ℕ} (hj : 1 ≤ j) (hjr : j + 1 ≤ r) :
    jInvariant r (hybridH r j) = (j : ℤ) := by
  apply jInvariant_eq_of_avoiders (by omega)
  · -- Construct explicit disjoint `[j]`-avoiders `B ∈ M1_down` and `C ∈ M2_down`:
    -- 0-indexed `B = [j, 2j) ∪ {r + 2j} ∪ [2r + j + 2, 3r + 1)` and `C = [2j, r + 2j)`.
    let n := 3 * r + 1
    let B₁ : Finset (Fin n) := Finset.univ.filter (fun x => j ≤ x.val ∧ x.val < 2 * j)
    let B₂ : Finset (Fin n) := {⟨r + 2 * j, by omega⟩}
    let B₃ : Finset (Fin n) := Finset.univ.filter (fun x => 2 * r + j + 2 ≤ x.val)
    let B : Finset (Fin n) := B₁ ∪ B₂ ∪ B₃
    let C : Finset (Fin n) := Finset.univ.filter (fun x => 2 * j ≤ x.val ∧ x.val < r + 2 * j)
    have hdB12 : Disjoint B₁ B₂ := Finset.disjoint_left.2 fun x hx1 hx2 => by
      simp only [B₁, B₂, Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at hx1 hx2; omega
    have hdB13 : Disjoint B₁ B₃ := Finset.disjoint_left.2 fun x hx1 hx3 => by
      simp only [B₁, B₃, Finset.mem_filter] at hx1 hx3; omega
    have hdB23 : Disjoint B₂ B₃ := Finset.disjoint_left.2 fun x hx2 hx3 => by
      simp only [B₂, B₃, Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at hx2 hx3; omega
    have hB_card : B.card = r := by
      dsimp only [B]
      rw [card_union_three_disjoint hdB12 hdB13 hdB23,
        card_filter_val_Ico (by omega) (by omega), Finset.card_singleton,
        card_filter_val_ge (by omega)]
      omega
    have hC_card : C.card = r := by
      dsimp only [C]
      rw [card_filter_val_Ico (by omega) (by omega)]
      omega
    have hB_in : B ∈ hybridH r j := by
      apply Finset.mem_union_left
      simp only [hybridM1Down, Finset.mem_filter, Finset.mem_powersetCard_univ, hB_card, true_and]
      have hsub1 : B₁ ⊆ B.filter (fun x => x.val < 3 * j - 1) := fun x hx => by
        have hx' := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2
          ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx), by omega⟩
      have hsub2 : B₁ ∪ B₂ ⊆ B.filter (fun x => x.val < r + 2 * j + 1) := fun x hx => by
        rcases Finset.mem_union.1 hx with hx1 | hx2
        · have hx1' := Finset.mem_filter.1 hx1
          exact Finset.mem_filter.2
            ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx1), by omega⟩
        · have hx2_eq : x.val = r + 2 * j := congrArg Fin.val (Finset.mem_singleton.1 hx2)
          exact Finset.mem_filter.2
            ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hx2), by omega⟩
      have hcB1 : B₁.card = j := by
        dsimp only [B₁]; rw [card_filter_val_Ico (by omega) (by omega)]; omega
      have hcB12 : (B₁ ∪ B₂).card = j + 1 := by
        rw [Finset.card_union_of_disjoint hdB12, hcB1, Finset.card_singleton]
      have hle1 := Finset.card_le_card hsub1
      have hle2 := Finset.card_le_card hsub2
      rw [hcB1] at hle1
      rw [hcB12] at hle2
      exact ⟨hle1, hle2⟩
    have hC_in : C ∈ hybridH r j := by
      apply Finset.mem_union_right
      simp only [hybridM2Down, Finset.mem_filter, Finset.mem_powersetCard_univ, hC_card, true_and]
      have heq : C.filter (fun x => x.val < r + 2 * j + 1) = C :=
        Finset.filter_true_of_mem fun x hx => by simp only [C, Finset.mem_filter] at hx; omega
      unfold prefixCount
      rw [heq, hC_card]
    have hdBC : Disjoint B C := Finset.disjoint_left.2 fun x hxB hxC => by
      simp only [B, B₁, B₂, B₃, C, Finset.mem_union, Finset.mem_filter,
        Finset.mem_singleton, Fin.ext_iff] at hxB hxC
      rcases hxB with (⟨_, _, _⟩ | _) | ⟨_, _⟩ <;> omega
    refine ⟨B, hB_in, C, hC_in, hdBC, ?_, ?_⟩
    · intro x hxB
      simp only [B, B₁, B₂, B₃, Finset.mem_union, Finset.mem_filter,
        Finset.mem_singleton, Fin.ext_iff] at hxB
      rcases hxB with (⟨_, _, _⟩ | _) | ⟨_, _⟩ <;> omega
    · intro x hxC
      simp only [C, Finset.mem_filter] at hxC; omega
  · -- Show no two disjoint `[j + 1]`-avoiders exist in `hybridH r j`!
    rintro _ ⟨B, hB, C, hC, hdBC, havB, havC⟩
    have hsum_ico : ∀ m : ℕ, j + 1 ≤ m → m ≤ 3 * r + 1 →
        prefixCount B m + prefixCount C m ≤ m - (j + 1) := by
      intro m hjm hm
      let P₁ := B.filter (fun x => x.val < m)
      let P₂ := C.filter (fun x => x.val < m)
      have hsub : P₁ ∪ P₂ ⊆ (Finset.univ : Finset (Fin (3 * r + 1))).filter
          (fun x => j + 1 ≤ x.val ∧ x.val < m) := by
        intro x hx
        simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with ⟨hxB, hlt⟩ | ⟨hxC, hlt⟩
        · exact ⟨havB x hxB, hlt⟩
        · exact ⟨havC x hxC, hlt⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint
        (hdBC.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        card_filter_val_Ico hjm hm] at hle
      exact hle
    have hm1 : prefixCount B (3 * j - 1) + prefixCount C (3 * j - 1) ≤ (3 * j - 1) - (j + 1) := by
      by_cases hle : j + 1 ≤ 3 * j - 1
      · exact hsum_ico (3 * j - 1) hle (by omega)
      · -- Only `j = 1`, where `3 * j - 1 = 2 = j + 1`! So `j + 1 ≤ 3 * j - 1` ALWAYS holds!
        omega
    have hm2 := hsum_ico (r + 2 * j + 1) (by omega) (by omega)
    simp only [hybridH, hybridM1Down, hybridM2Down, Finset.mem_union, Finset.mem_filter] at hB hC
    rcases hB with ⟨_, hBa, hBb⟩ | ⟨_, hBc⟩ <;>
    rcases hC with ⟨_, hCa, hCb⟩ | ⟨_, hCc⟩ <;> omega

/-- **Theorem 2(2) (`m1-report.md`):** Exact closed-form cardinality and strict upper bound
`(hybridH r j).card < (franklA (3 * r + 1) r j).card` for all `r ≥ 2, 1 ≤ j ≤ r - 1`. -/
theorem hybridH_card {r j : ℕ} (hj : 1 ≤ j) (hjr : j + 1 ≤ r) :
    (hybridH r j).card < (franklA (3 * r + 1) r j).card ∧
    (hybridH r j).card =
      (franklA (3 * r + 1) r j).card -
      Nat.choose (3 * j - 1) j * Nat.choose (2 * (r - j)) (r - j) +
      Nat.choose (3 * j - 1) (j - 1) * (r - j + 2) + franklSub2 j := by
  let n := 3 * r + 1
  let q := r - j
  let K := r + 2 * j + 1
  have hq : 1 ≤ q := by omega
  let I₁ : Finset (Fin n) := Finset.univ.filter (fun x => x.val < 3 * j - 1)
  let I₂ : Finset (Fin n) := Finset.univ.filter (fun x => 3 * j - 1 ≤ x.val ∧ x.val < K)
  let I₃ : Finset (Fin n) := Finset.univ.filter (fun x => K ≤ x.val)
  have h12 : Disjoint I₁ I₂ := Finset.disjoint_left.2 fun x hx1 hx2 => by
    simp only [I₁, I₂, Finset.mem_filter] at hx1 hx2; omega
  have h13 : Disjoint I₁ I₃ := Finset.disjoint_left.2 fun x hx1 hx3 => by
    simp only [I₁, I₃, Finset.mem_filter] at hx1 hx3; omega
  have h23 : Disjoint I₂ I₃ := Finset.disjoint_left.2 fun x hx2 hx3 => by
    simp only [I₂, I₃, Finset.mem_filter] at hx2 hx3; omega
  have hu : I₁ ∪ I₂ ∪ I₃ = Finset.univ := by
    ext x
    simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hc1 : I₁.card = 3 * j - 1 := card_filter_val_lt (by omega)
  have hc2 : I₂.card = q + 2 := by
    rw [card_filter_val_Ico (by omega) (by omega)]; omega
  have hc3 : I₃.card = 2 * q := by
    rw [card_filter_val_ge (by omega)]; omega
  let U := (Finset.univ : Finset (Fin n)).powersetCard r
  have hpc1 : ∀ E : Finset (Fin n), prefixCount E (3 * j - 1) = (E ∩ I₁).card := by
    intro E; unfold prefixCount; congr 1; ext x; simp [I₁]
  have hpcK : ∀ E : Finset (Fin n), prefixCount E K = (E ∩ I₁).card + (E ∩ I₂).card := by
    intro E
    have heq : E.filter (fun x => x.val < K) = (E ∩ I₁) ∪ (E ∩ I₂) := by
      ext x
      simp only [I₁, I₂, Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_univ,
        true_and]
      constructor
      · intro ⟨hxE, hlt⟩
        by_cases hlt1 : x.val < 3 * j - 1
        · exact Or.inl ⟨hxE, hlt1⟩
        · exact Or.inr ⟨hxE, by omega, hlt⟩
      · rintro (⟨hxE, hlt1⟩ | ⟨hxE, _, hlt2⟩) <;> exact ⟨hxE, by omega⟩
    unfold prefixCount
    rw [heq, Finset.card_union_of_disjoint
      (h12.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have hsum3 : ∀ E ∈ U, (E ∩ I₁).card + (E ∩ I₂).card + (E ∩ I₃).card = r := by
    intro E hE
    have hE_eq : (E ∩ I₁) ∪ (E ∩ I₂) ∪ (E ∩ I₃) = E := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      · intro hxE
        have hxu : x ∈ I₁ ∪ I₂ ∪ I₃ := hu.symm ▸ Finset.mem_univ x
        simp only [Finset.mem_union] at hxu
        rcases hxu with (h1 | h2) | h3
        · exact Or.inl (Or.inl ⟨hxE, h1⟩)
        · exact Or.inl (Or.inr ⟨hxE, h2⟩)
        · exact Or.inr ⟨hxE, h3⟩
    have hcE : E.card = r := (Finset.mem_powersetCard.1 hE).2
    rw [← hcE]
    conv_rhs => rw [← hE_eq]
    exact (card_union_three_disjoint
      (h12.mono Finset.inter_subset_right Finset.inter_subset_right)
      (h13.mono Finset.inter_subset_right Finset.inter_subset_right)
      (h23.mono Finset.inter_subset_right Finset.inter_subset_right)).symm
  -- 1. `M1_down ⊆ franklA n r j` and `franklA \ M1_down` has size `C(3j - 1, j) * C(2q, q)`
  have hM1_sub : hybridM1Down r j ⊆ franklA n r j := by
    intro E hE
    rcases Finset.mem_filter.1 hE with ⟨hEU, hpc_j, _⟩
    exact Finset.mem_filter.2 ⟨hEU, hpc_j⟩
  have hloss_eq : franklA n r j \ hybridM1Down r j =
      U.filter (fun E => (E ∩ I₁).card = j ∧ (E ∩ I₂).card = 0 ∧ (E ∩ I₃).card = q) := by
    ext E
    simp only [Finset.mem_sdiff]
    rw [show (E ∈ franklA n r j) ↔ E ∈ U ∧ j ≤ prefixCount E (3 * j - 1) from Finset.mem_filter,
      show (E ∈ hybridM1Down r j) ↔
        E ∈ U ∧ (j ≤ prefixCount E (3 * j - 1) ∧ j + 1 ≤ prefixCount E K) from Finset.mem_filter,
      Finset.mem_filter, hpc1 E, hpcK E]
    constructor
    · rintro ⟨⟨hEU, hj_le⟩, hnot⟩
      have hnot' : ¬ j + 1 ≤ (E ∩ I₁).card + (E ∩ I₂).card := fun h => hnot ⟨hEU, hj_le, h⟩
      have hs3 := hsum3 E hEU
      exact ⟨hEU, by omega, by omega, by omega⟩
    · rintro ⟨hEU, ha, hb, _⟩
      exact ⟨⟨hEU, by omega⟩, fun ⟨_, _, h⟩ => by omega⟩
  have hloss_card : (franklA n r j \ hybridM1Down r j).card =
      Nat.choose (3 * j - 1) j * Nat.choose (2 * q) q := by
    rw [hloss_eq, card_three_way_slice I₁ I₂ I₃ h12 h13 h23 hu j 0 q r (by omega),
      hc1, hc2, hc3]
    simp
  have hM1_card_add : (hybridM1Down r j).card +
      Nat.choose (3 * j - 1) j * Nat.choose (2 * q) q = (franklA n r j).card := by
    have := Finset.card_sdiff_add_card_eq_card hM1_sub
    omega
  -- 2. `M2_down \ M1_down` has size `C(3j - 1, j - 1) * (q + 2) + franklSub2 j`
  let G_a := U.filter (fun E => (E ∩ I₁).card = j - 1 ∧ (E ∩ I₂).card = q + 1 ∧ (E ∩ I₃).card = 0)
  let G_b := if 2 ≤ j then U.filter
    (fun E => (E ∩ I₁).card = j - 2 ∧ (E ∩ I₂).card = q + 2 ∧ (E ∩ I₃).card = 0) else ∅
  have hgain_eq : hybridM2Down r j \ hybridM1Down r j = G_a ∪ G_b := by
    ext E
    simp only [Finset.mem_sdiff, Finset.mem_union]
    rw [show (E ∈ hybridM2Down r j) ↔ E ∈ U ∧ r ≤ prefixCount E K from Finset.mem_filter,
      show (E ∈ hybridM1Down r j) ↔
        E ∈ U ∧ (j ≤ prefixCount E (3 * j - 1) ∧ j + 1 ≤ prefixCount E K) from Finset.mem_filter,
      hpc1 E, hpcK E]
    constructor
    · rintro ⟨⟨hEU, hr_le⟩, hnot⟩
      have hs3 := hsum3 E hEU
      have hc2_le : (E ∩ I₂).card ≤ q + 2 := hc2 ▸ Finset.card_le_card Finset.inter_subset_right
      have hlt_j : (E ∩ I₁).card < j := by
        by_contra hge
        exact hnot ⟨hEU, by omega, by omega⟩
      have hcases : ((E ∩ I₁).card = j - 1 ∧ (E ∩ I₂).card = q + 1 ∧ (E ∩ I₃).card = 0) ∨
          ((E ∩ I₁).card = j - 2 ∧ (E ∩ I₂).card = q + 2 ∧ (E ∩ I₃).card = 0 ∧ 2 ≤ j) := by omega
      rcases hcases with h | ⟨ha, hb, hc, hj2⟩
      · exact Or.inl (Finset.mem_filter.2 ⟨hEU, h⟩)
      · refine Or.inr ?_
        dsimp only [G_b]
        simp only [hj2, ↓reduceIte, Finset.mem_filter]
        exact ⟨hEU, ha, hb, hc⟩
    · rintro (ha | hb)
      · rcases Finset.mem_filter.1 ha with ⟨hEU, h1, h2, _⟩
        exact ⟨⟨hEU, by omega⟩, fun ⟨_, hge, _⟩ => by omega⟩
      · dsimp only [G_b] at hb
        split at hb
        · rename_i hj2
          rcases Finset.mem_filter.1 hb with ⟨hEU, h1, h2, _⟩
          exact ⟨⟨hEU, by omega⟩, fun ⟨_, hge, _⟩ => by omega⟩
        · cases hb
  have hd_gab : Disjoint G_a G_b := Finset.disjoint_left.2 fun E ha hb => by
    rcases Finset.mem_filter.1 ha with ⟨_, ha1, _, _⟩
    dsimp only [G_b] at hb
    split at hb
    · rcases Finset.mem_filter.1 hb with ⟨_, hb1, _, _⟩; omega
    · cases hb
  have hGa_card : G_a.card = Nat.choose (3 * j - 1) (j - 1) * (q + 2) := by
    dsimp only [G_a]
    rw [card_three_way_slice I₁ I₂ I₃ h12 h13 h23 hu (j - 1) (q + 1) 0 r (by omega),
      hc1, hc2, hc3]
    have hcq : Nat.choose (q + 2) (q + 1) = q + 2 := Nat.choose_succ_self_right (q + 1)
    rw [hcq]
    simp
  have hGb_card : G_b.card = franklSub2 j := by
    dsimp only [G_b, franklSub2]
    split
    · rename_i hj2
      rw [card_three_way_slice I₁ I₂ I₃ h12 h13 h23 hu (j - 2) (q + 2) 0 r (by omega),
        hc1, hc2, hc3]
      simp
    · simp
  have hgain_card : (hybridM2Down r j \ hybridM1Down r j).card =
      Nat.choose (3 * j - 1) (j - 1) * (q + 2) + franklSub2 j := by
    rw [hgain_eq, Finset.card_union_of_disjoint hd_gab, hGa_card, hGb_card]
  have hH_split : (hybridH r j).card =
      (hybridM1Down r j).card + (hybridM2Down r j \ hybridM1Down r j).card := by
    unfold hybridH
    rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  -- 3. Show `gain < loss` so `(hybridH r j).card < (franklA n r j).card`!
  have hgain_lt_loss :
      Nat.choose (3 * j - 1) (j - 1) * (q + 2) + franklSub2 j <
      Nat.choose (3 * j - 1) j * Nat.choose (2 * q) q := by
    let Bj := Nat.choose (3 * j - 1) (j - 1)
    have hBj_pos : 0 < Bj := Nat.choose_pos (by omega)
    have hloss_B : Nat.choose (3 * j - 1) j * Nat.choose (2 * q) q =
        Bj * (2 * Nat.choose (2 * q) q) := by
      rw [choose_three_mul_sub_one hj]; dsimp only [Bj]; ring
    have hsub_le : franklSub2 j < Bj := by
      have hrel := two_mul_add_one_mul_franklSub2 hj
      change (2 * j + 1) * franklSub2 j = (j - 1) * Bj at hrel
      have : (2 * j + 1) * franklSub2 j < (2 * j + 1) * Bj := by
        rw [hrel]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hBj_pos
      exact Nat.lt_of_mul_lt_mul_left this
    -- Prove `q + 3 ≤ 2 * C(2q, q)` for all `q ≥ 1` by induction on `q`!
    have hcentral_ge : ∀ m : ℕ, 1 ≤ m → m + 3 ≤ 2 * Nat.choose (2 * m) m := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; decide
        · have ihk := ih (by omega)
          let Ck := Nat.choose (2 * k) k
          let Ck1 := Nat.choose (2 * (k + 1)) (k + 1)
          have hstep1 := Nat.add_one_mul_choose_eq (2 * k + 1) k
          have hstep2 := Nat.choose_mul_succ_eq (2 * k) k
          have h2k : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
          have hsubk : 2 * k + 1 - k = k + 1 := by omega
          rw [h2k] at hstep1
          rw [hsubk] at hstep2
          change (2 * k + 1 + 1) * Nat.choose (2 * k + 1) k = Ck1 * (k + 1) at hstep1
          change Ck * (2 * k + 1) = Nat.choose (2 * k + 1) k * (k + 1) at hstep2
          have hge2 : 2 * Ck ≤ Ck1 := by
            apply Nat.le_of_mul_le_mul_right _ (show 0 < k + 1 by omega)
            have hmul : Ck1 * (k + 1) * (k + 1) =
                2 * (k + 1) * (2 * k + 1) * Ck := by
              calc
                Ck1 * (k + 1) * (k + 1) = (2 * k + 2) * (Nat.choose (2 * k + 1) k * (k + 1)) := by
                  rw [← hstep1]; ring
                _ = (2 * k + 2) * (Ck * (2 * k + 1)) := by rw [← hstep2]
                _ = 2 * (k + 1) * (2 * k + 1) * Ck := by ring
            have h2le : 2 * (k + 1) * (k + 1) ≤ 2 * (k + 1) * (2 * k + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            have h3 := Nat.mul_le_mul_right Ck h2le
            have h4 : 2 * Ck * (k + 1) * (k + 1) ≤ Ck1 * (k + 1) * (k + 1) := by
              calc
                2 * Ck * (k + 1) * (k + 1) = 2 * (k + 1) * (k + 1) * Ck := by ring
                _ ≤ 2 * (k + 1) * (2 * k + 1) * Ck := h3
                _ = Ck1 * (k + 1) * (k + 1) := hmul.symm
            exact Nat.le_of_mul_le_mul_right h4 (by omega)
          change k + 1 + 3 ≤ 2 * Ck1
          change k + 3 ≤ 2 * Ck at ihk
          omega
    have hq_ge := hcentral_ge q hq
    rw [hloss_B]
    calc
      Bj * (q + 2) + franklSub2 j < Bj * (q + 2) + Bj := Nat.add_lt_add_left hsub_le _
      _ = Bj * (q + 3) := by ring
      _ ≤ Bj * (2 * Nat.choose (2 * q) q) := Nat.mul_le_mul_left Bj hq_ge
  dsimp only [n, q] at hM1_card_add hH_split hgain_card hgain_lt_loss
  exact ⟨by omega, by omega⟩

theorem hybridH_card_lt_franklA {r j : ℕ} (hj : 1 ≤ j) (hjr : j + 1 ≤ r) :
    (hybridH r j).card < (franklA (3 * r + 1) r j).card :=
  (hybridH_card hj hjr).1

theorem hybridH_card_lt_starTwo {r j : ℕ} (hj : 1 ≤ j) (hjr : j + 1 ≤ r) :
    (hybridH r j).card < (starTwoFamily (3 * r + 1) r).card :=
  lt_of_lt_of_le (hybridH_card_lt_franklA hj hjr) (franklA_card_le_starTwo hj (by omega))

/-- Step-ratio induction (`m1-report.md` Theorem 2(3)): once the consecutive Frankl gap
`Δ(j, q) = |A_j| - |A_{j+1}|` dominates `C(3j - 1, j) * C(2q, q)` at some `q₀ ≥ 2`,
it dominates for all `q ≥ q₀`, forcing `(franklA (3 * r + 1) r (j + 1)).card < (hybridH r j).card`. -/
theorem hybridH_beats_next_franklA_step {j q : ℕ} (hj : 1 ≤ j) (hq : 2 ≤ q)
    (hle : Nat.choose (3 * j - 1) j * Nat.choose (2 * q) q ≤
      (franklA (3 * (j + q) + 1) (j + q) j).card -
        (franklA (3 * (j + q) + 1) (j + q) (j + 1)).card) :
    Nat.choose (3 * j - 1) j * Nat.choose (2 * (q + 1)) (q + 1) ≤
      (franklA (3 * (j + (q + 1)) + 1) (j + (q + 1)) j).card -
        (franklA (3 * (j + (q + 1)) + 1) (j + (q + 1)) (j + 1)).card := by
  let Δq := (franklA (3 * (j + q) + 1) (j + q) j).card -
    (franklA (3 * (j + q) + 1) (j + q) (j + 1)).card
  let Δq1 := (franklA (3 * (j + (q + 1)) + 1) (j + (q + 1)) j).card -
    (franklA (3 * (j + (q + 1)) + 1) (j + (q + 1)) (j + 1)).card
  let Lq := Nat.choose (3 * j - 1) j * Nat.choose (2 * q) q
  let Lq1 := Nat.choose (3 * j - 1) j * Nat.choose (2 * (q + 1)) (q + 1)
  -- 1. Show `Lq1 ≤ 4 * Lq` via `(q + 1) * C(2q + 2, q + 1) = 2 * (2q + 1) * C(2q, q)`
  have hL_step : Lq1 ≤ 4 * Lq := by
    have h1 := Nat.add_one_mul_choose_eq (2 * q + 1) q
    have h2 := Nat.choose_mul_succ_eq (2 * q) q
    have hsub : 2 * q + 1 - q = q + 1 := by omega
    have h2q : 2 * (q + 1) = 2 * q + 2 := by omega
    rw [hsub] at h2
    have hdouble : (q + 1) * Nat.choose (2 * (q + 1)) (q + 1) =
        2 * (2 * q + 1) * Nat.choose (2 * q) q := by
      rw [h2q]; nlinarith
    have hchoose_le : Nat.choose (2 * (q + 1)) (q + 1) ≤ 4 * Nat.choose (2 * q) q := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < q + 1 by omega)
      nlinarith
    dsimp only [Lq, Lq1]
    nlinarith
  -- 2. Show `4 * Δq ≤ Δq1` for `q ≥ 2`!
  have hΔ_step : 4 * Δq ≤ Δq1 := by
    have hid_q := (franklA_card_diff_identity (r := j + q) (l := j) hj (by omega)).2
    have hid_q1 := (franklA_card_diff_identity (r := j + (q + 1)) (l := j) hj (by omega)).2
    have hsub_q : j + q - j = q := by omega
    have hsub_q1 : j + (q + 1) - j = q + 1 := by omega
    rw [hsub_q] at hid_q
    rw [hsub_q1] at hid_q1
    change (2 * j + 1) * (2 * q + 1) * Δq = _ at hid_q
    change (2 * j + 1) * (2 * (q + 1) + 1) * Δq1 = _ at hid_q1
    -- Relate `B_{q+1} = C(3q + 2, q)` to `B_q = C(3q - 1, q - 1)`:
    -- `2 * (q + 1) * (2q + 1) * C(3q + 2, q) = 3 * (3q + 2) * (3q + 1) * C(3q - 1, q - 1)`
    let Bq := Nat.choose (3 * q - 1) (q - 1)
    let Bq1 := Nat.choose (3 * (q + 1) - 1) (q + 1 - 1)
    have hB_rel : 2 * (q + 1) * (2 * q + 1) * Bq1 = 3 * (3 * q + 2) * (3 * q + 1) * Bq := by
      have hc1 : Nat.choose (3 * q) q = 3 * Bq := by
        have h := Nat.choose_mul_right (m := 3) (n := q) (by omega)
        simpa [Bq] using h
      have hc2 := Nat.choose_mul_succ_eq (3 * q) q
      have hc3 := Nat.choose_mul_succ_eq (3 * q + 1) q
      have hs1 : 3 * q + 1 - q = 2 * q + 1 := by omega
      have hs2 : 3 * q + 1 + 1 - q = 2 * (q + 1) := by omega
      have hb1 : Bq1 = Nat.choose (3 * q + 2) q := by dsimp only [Bq1]; congr 1
      rw [hs1, hc1] at hc2
      rw [hs2, ← hb1] at hc3
      nlinarith
    let M := 2 * (q + 1) * (2 * j + 1) * (2 * q + 1) * (2 * (q + 1) + 1)
    have hM_pos : 0 < M := by positivity
    apply Nat.le_of_mul_le_mul_left _ hM_pos
    let Bj := Nat.choose (3 * j - 1) (j - 1)
    have hRHS : M * Δq1 =
        9 * (j + (q + 1) + 1) * (3 * q + 2) * (3 * q + 1) * Bj * Bq := by
      calc
        M * Δq1 = (2 * q + 1) * (2 * (q + 1)) * ((2 * j + 1) * (2 * (q + 1) + 1) * Δq1) := by
          dsimp only [M]; ring
        _ = (2 * q + 1) * (2 * (q + 1)) * (3 * (j + (q + 1) + 1) * Bj * Bq1) := by
          rw [hid_q1]
        _ = 3 * (j + (q + 1) + 1) * Bj * (2 * (q + 1) * (2 * q + 1) * Bq1) := by ring
        _ = 3 * (j + (q + 1) + 1) * Bj * (3 * (3 * q + 2) * (3 * q + 1) * Bq) := by rw [hB_rel]
        _ = 9 * (j + (q + 1) + 1) * (3 * q + 2) * (3 * q + 1) * Bj * Bq := by ring
    have hLHS : M * (4 * Δq) =
        24 * (q + 1) * (2 * (q + 1) + 1) * (j + q + 1) * Bj * Bq := by
      calc
        M * (4 * Δq) = 8 * (q + 1) * (2 * (q + 1) + 1) * ((2 * j + 1) * (2 * q + 1) * Δq) := by
          dsimp only [M]; ring
        _ = 8 * (q + 1) * (2 * (q + 1) + 1) * (3 * (j + q + 1) * Bj * Bq) := by rw [hid_q]
        _ = 24 * (q + 1) * (2 * (q + 1) + 1) * (j + q + 1) * Bj * Bq := by ring
    rw [hLHS, hRHS]
    -- Compare `24 * (q + 1) * (2q + 3)` vs `9 * (3q + 2) * (3q + 1)`:
    -- `9*(3q+2)*(3q+1) - 24*(q+1)*(2q+3) = 3 * ((q - 2) * (11 * q + 9)) ≥ 0` for `q ≥ 2`!
    have hpoly : 24 * (q + 1) * (2 * (q + 1) + 1) ≤ 9 * (3 * q + 2) * (3 * q + 1) := by
      have hq_decomp : ∃ d, q = d + 2 := ⟨q - 2, by omega⟩
      rcases hq_decomp with ⟨d, rfl⟩
      nlinarith
    have hlin : j + q + 1 ≤ j + (q + 1) + 1 := by omega
    have h1 : 24 * (q + 1) * (2 * (q + 1) + 1) * (j + q + 1) ≤
        9 * (3 * q + 2) * (3 * q + 1) * (j + (q + 1) + 1) :=
      Nat.mul_le_mul hpoly hlin
    have h2 := Nat.mul_le_mul_right (Bj * Bq) h1
    linarith
  change Lq1 ≤ Δq1
  change Lq ≤ Δq at hle
  omega

/-- General criterion for `(franklA (3 * r + 1) r (j + 1)).card < (hybridH r j).card` from
domination at a base gap `q₀ ≥ 2`. -/
theorem hybridH_gt_next_franklA_of_base {j q₀ : ℕ} (hj : 1 ≤ j) (hq₀ : 2 ≤ q₀)
    (hbase : (2 * j + 1) * (2 * q₀ + 1) *
      (Nat.choose (3 * j - 1) j * Nat.choose (2 * q₀) q₀) ≤
      3 * (j + q₀ + 1) * Nat.choose (3 * j - 1) (j - 1) *
        Nat.choose (3 * q₀ - 1) (q₀ - 1)) :
    ∀ r : ℕ, j + q₀ ≤ r →
      (franklA (3 * r + 1) r (j + 1)).card < (hybridH r j).card := by
  have hbase_Δ : Nat.choose (3 * j - 1) j * Nat.choose (2 * q₀) q₀ ≤
      (franklA (3 * (j + q₀) + 1) (j + q₀) j).card -
        (franklA (3 * (j + q₀) + 1) (j + q₀) (j + 1)).card := by
    have hid := (franklA_card_diff_identity (r := j + q₀) (l := j) hj (by omega)).2
    have hsub : j + q₀ - j = q₀ := by omega
    rw [hsub] at hid
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 * j + 1) * (2 * q₀ + 1) by positivity)
    rw [hid]
    exact hbase
  have hall_q : ∀ d : ℕ,
      Nat.choose (3 * j - 1) j * Nat.choose (2 * (q₀ + d)) (q₀ + d) ≤
        (franklA (3 * (j + (q₀ + d)) + 1) (j + (q₀ + d)) j).card -
          (franklA (3 * (j + (q₀ + d)) + 1) (j + (q₀ + d)) (j + 1)).card := by
    intro d
    induction d with
    | zero => simpa using hbase_Δ
    | succ d ih =>
      have hstep := hybridH_beats_next_franklA_step hj (show 2 ≤ q₀ + d by omega) ih
      have ha1 : q₀ + d + 1 = q₀ + (d + 1) := by omega
      rwa [ha1] at hstep
  intro r hr
  have hrd : r = j + (q₀ + (r - (j + q₀))) := by omega
  have hL_le_Δ : Nat.choose (3 * j - 1) j * Nat.choose (2 * (r - j)) (r - j) ≤
      (franklA (3 * r + 1) r j).card - (franklA (3 * r + 1) r (j + 1)).card := by
    have h := hall_q (r - (j + q₀))
    have h1 : q₀ + (r - (j + q₀)) = r - j := by omega
    rw [← hrd, h1] at h
    exact h
  have hH_eq := (hybridH_card (r := r) (j := j) hj (by omega)).2
  have hlt_A := franklA_card_lt_succ (r := r) (l := j) hj (by omega)
  have hBj_pos : 0 < Nat.choose (3 * j - 1) (j - 1) := Nat.choose_pos (by omega)
  have hgain_pos : 0 < Nat.choose (3 * j - 1) (j - 1) * (r - j + 2) + franklSub2 j := by
    have : 0 < Nat.choose (3 * j - 1) (j - 1) * (r - j + 2) :=
      Nat.mul_pos hBj_pos (by omega)
    omega
  omega

/-- **Theorem 2(3b) — Unconditional Refutation of `Conjecture H` Inside `J(F) ≥ 2` for ALL `r ≥ 8`:**
For every `r ≥ 8`, `hybridH r 2` is a left-shifted `r`-uniform `NoThreeMatching` family on
`Fin (3r + 1)` with exact invariant `jInvariant r (hybridH r 2) = 2` (`J ≥ 2`) whose cardinality
strictly exceeds `(franklA (3 * r + 1) r 3).card` (while remaining strictly below
`(franklA (3 * r + 1) r 2).card` and `(starTwoFamily (3 * r + 1) r).card`). -/
theorem refutation_conjecture_H_ge_8 {r : ℕ} (hr : 8 ≤ r) :
    IsShifted (hybridH r 2) ∧
    IsUniform r (hybridH r 2) ∧
    NoThreeMatching (hybridH r 2) ∧
    jInvariant r (hybridH r 2) = 2 ∧
    (franklA (3 * r + 1) r 3).card < (hybridH r 2).card ∧
    (hybridH r 2).card < (franklA (3 * r + 1) r 2).card ∧
    (hybridH r 2).card < (starTwoFamily (3 * r + 1) r).card := by
  have hj : 1 ≤ 2 := by decide
  have hjr : 2 + 1 ≤ r := by omega
  refine ⟨hybridH_isShifted hj hjr,
    hybridH_isUniform r 2,
    hybridH_noThreeMatching hj hjr,
    hybridH_jInvariant hj hjr,
    ?_,
    hybridH_card_lt_franklA hj hjr,
    hybridH_card_lt_starTwo hj hjr⟩
  exact hybridH_gt_next_franklA_of_base (j := 2) (q₀ := 6) (by decide) (by decide)
    (by decide) r (by omega)

/-- **Theorem 2(3a) — Unconditional Refutation of `Conjecture H` at `j = 1` for ALL `r ≥ 6`:**
For every `r ≥ 6`, `(franklA (3 * r + 1) r 2).card < (hybridH r 1).card` with
`jInvariant r (hybridH r 1) = 1`. -/
theorem refutation_conjecture_H_j1_ge_6 {r : ℕ} (hr : 6 ≤ r) :
    IsShifted (hybridH r 1) ∧
    IsUniform r (hybridH r 1) ∧
    NoThreeMatching (hybridH r 1) ∧
    jInvariant r (hybridH r 1) = 1 ∧
    (franklA (3 * r + 1) r 2).card < (hybridH r 1).card ∧
    (hybridH r 1).card < (starTwoFamily (3 * r + 1) r).card := by
  have hj : 1 ≤ 1 := le_rfl
  have hjr : 1 + 1 ≤ r := by omega
  refine ⟨hybridH_isShifted hj hjr,
    hybridH_isUniform r 1,
    hybridH_noThreeMatching hj hjr,
    hybridH_jInvariant hj hjr,
    ?_,
    hybridH_card_lt_starTwo hj hjr⟩
  exact hybridH_gt_next_franklA_of_base (j := 1) (q₀ := 5) le_rfl (by decide)
    (by decide) r (by omega)

/-! ## 5. `Theorem K` (`J ≤ 1` Unshifted), `AS6` Theorem 3.1 (Hilton–Milner Gap), & `AS6` Theorem 2.2 (`J ≥ r - 2`) -/

/-- Two-step Pascal decomposition of `(starTwoFamily (3 * r + 1) r).card`:
`C(3r + 1, r) - C(3r - 1, r) = C(3r - 1, r - 2) + 2 * C(3r - 1, r - 1)` for `r ≥ 2`. -/
theorem starTwo_card_eq_two_vertex_decomp {r : ℕ} (hr : 2 ≤ r) :
    (starTwoFamily (3 * r + 1) r).card =
      Nat.choose (3 * r - 1) (r - 2) + 2 * Nat.choose (3 * r - 1) (r - 1) := by
  rw [starTwoFamily_card (by omega)]
  have h1 : 3 * r + 1 - 2 = 3 * r - 1 := by omega
  rw [h1]
  rcases Nat.exists_eq_add_of_le hr with ⟨d, rfl⟩
  have htop : 3 * (2 + d) + 1 = (3 * d + 5 + 1) + 1 := by omega
  have hb : 2 + d = (1 + d) + 1 := by omega
  have hc : 3 * (2 + d) - 1 = 3 * d + 5 := by omega
  have he1 : 2 + d - 1 = d + 1 := by omega
  have he2 : 2 + d - 2 = d := by omega
  have h1d : 1 + d = d + 1 := by omega
  rw [htop, hc, he1, he2, hb, h1d]
  rw [Nat.choose_succ_succ (3 * d + 5 + 1) (d + 1)]
  simp only [Nat.succ_eq_add_one]
  rw [Nat.choose_succ_succ (3 * d + 5) d, Nat.choose_succ_succ (3 * d + 5) (d + 1)]
  simp only [Nat.succ_eq_add_one]
  omega

/-- Link decomposition of an arbitrary (not necessarily shifted) `r`-uniform `NoThreeMatching`
family `F` on `Fin (3r + 1)` relative to two distinct vertices `p ≠ q`, pulling `Y = univ \ {p, q}`
back to `Fin (3r - 1)`. -/
theorem two_vertex_link_decomp {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (hU : IsUniform r F) (hN : NoThreeMatching F)
    (p q : Fin (3 * r + 1)) (hpq : p ≠ q) :
    ∃ (GpM GqM F0M : Finset (Finset (Fin (3 * r - 1)))),
      GpM ⊆ (Finset.univ : Finset (Fin (3 * r - 1))).powersetCard (r - 1) ∧
      GqM ⊆ (Finset.univ : Finset (Fin (3 * r - 1))).powersetCard (r - 1) ∧
      F0M ⊆ (Finset.univ : Finset (Fin (3 * r - 1))).powersetCard r ∧
      (∀ E ∈ F0M, ∀ A ∈ GpM, ∀ B ∈ GqM,
        Disjoint E A → Disjoint E B → ¬ Disjoint A B) ∧
      F0M.card = (F.filter (fun E => p ∉ E ∧ q ∉ E)).card ∧
      ((∀ E₁ ∈ F, ∀ E₂ ∈ F, p ∉ E₁ → q ∉ E₁ → p ∉ E₂ → q ∉ E₂ → ¬ Disjoint E₁ E₂) →
        ∀ E₁ ∈ F0M, ∀ E₂ ∈ F0M, ¬ Disjoint E₁ E₂) ∧
      F.card ≤ Nat.choose (3 * r - 1) (r - 2) + GpM.card + GqM.card + F0M.card := by
  let Y : Finset (Fin (3 * r + 1)) := Finset.univ.erase p |>.erase q
  have hp_mem_er : p ∈ (Finset.univ : Finset (Fin (3 * r + 1))).erase q :=
    Finset.mem_erase.2 ⟨hpq, Finset.mem_univ p⟩
  have hY_eq : Y = ((Finset.univ : Finset (Fin (3 * r + 1))).erase q).erase p := by
    ext x; simp [Y, and_comm]
  have hY_card : Y.card = 3 * r - 1 := by
    rw [hY_eq, Finset.card_erase_of_mem hp_mem_er, Finset.card_erase_of_mem (Finset.mem_univ q),
      Finset.card_univ, Fintype.card_fin]
    omega
  let embY : Fin (3 * r - 1) ↪ Fin (3 * r + 1) := (Y.orderEmbOfFin hY_card).toEmbedding
  have hemb_memY : ∀ x : Fin (3 * r - 1), embY x ∈ Y := fun x =>
    Finset.orderEmbOfFin_mem Y hY_card x
  have hp_not_map : ∀ S : Finset (Fin (3 * r - 1)), p ∉ S.map embY := by
    intro S hpS
    rcases Finset.mem_map.1 hpS with ⟨x, _, hxe⟩
    have hxY := hemb_memY x
    simp only [Y, Finset.mem_erase] at hxY
    exact hxY.2.1 hxe
  have hq_not_map : ∀ S : Finset (Fin (3 * r - 1)), q ∉ S.map embY := by
    intro S hqS
    rcases Finset.mem_map.1 hqS with ⟨x, _, hxe⟩
    have hxY := hemb_memY x
    simp only [Y, Finset.mem_erase] at hxY
    exact hxY.1 hxe
  have hsurj_Y : ∀ T : Finset (Fin (3 * r + 1)), (∀ y ∈ T, y ≠ p ∧ y ≠ q) →
      ∃ S : Finset (Fin (3 * r - 1)), S.map embY = T ∧ S.card = T.card := by
    intro T hT
    let S : Finset (Fin (3 * r - 1)) := Finset.univ.filter (fun x => embY x ∈ T)
    have hmap : S.map embY = T := by
      ext y
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hyT
        have hyY : y ∈ Y := by
          simp only [Y, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨(hT y hyT).2, (hT y hyT).1⟩
        have hyR : y ∈ Set.range (Y.orderEmbOfFin hY_card) := by
          rw [Finset.range_orderEmbOfFin]; exact hyY
        rcases hyR with ⟨x, rfl⟩
        exact ⟨x, hyT, rfl⟩
    exact ⟨S, hmap, by rw [← hmap, Finset.card_map]⟩
  let GpM := ((Finset.univ : Finset (Fin (3 * r - 1))).powersetCard (r - 1)).filter
    (fun S => insert p (S.map embY) ∈ F)
  let GqM := ((Finset.univ : Finset (Fin (3 * r - 1))).powersetCard (r - 1)).filter
    (fun S => insert q (S.map embY) ∈ F)
  let F0M := ((Finset.univ : Finset (Fin (3 * r - 1))).powersetCard r).filter
    (fun S => S.map embY ∈ F)
  let Fpq := F.filter (fun E => p ∈ E ∧ q ∈ E)
  let Fp := F.filter (fun E => p ∈ E ∧ q ∉ E)
  let Fq := F.filter (fun E => p ∉ E ∧ q ∈ E)
  let F0 := F.filter (fun E => p ∉ E ∧ q ∉ E)
  -- Partition `F` into `Fpq, Fp, Fq, F0`
  have hF_card : F.card = Fpq.card + Fp.card + Fq.card + F0.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := F) (p := fun E => p ∈ E)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := F.filter (fun E => p ∈ E)) (p := fun E => q ∈ E)
    have h3 := Finset.card_filter_add_card_filter_not
      (s := F.filter (fun E => ¬ p ∈ E)) (p := fun E => q ∈ E)
    have e_pq : (F.filter (fun E => p ∈ E)).filter (fun E => q ∈ E) = Fpq := by
      ext E; simp [Fpq, and_assoc]
    have e_p : (F.filter (fun E => p ∈ E)).filter (fun E => ¬ q ∈ E) = Fp := by
      ext E; simp [Fp, and_assoc]
    have e_q : (F.filter (fun E => ¬ p ∈ E)).filter (fun E => q ∈ E) = Fq := by
      ext E; simp [Fq, and_assoc]
    have e_0 : (F.filter (fun E => ¬ p ∈ E)).filter (fun E => ¬ q ∈ E) = F0 := by
      ext E; simp [F0, and_assoc]
    rw [e_pq, e_p] at h2
    rw [e_q, e_0] at h3
    omega
  -- Bound `Fpq.card ≤ C(3r - 1, r - 2)` via `E ↦ (E.erase p).erase q ∈ Y.powersetCard (r - 2)`
  have hFpq_le : Fpq.card ≤ Nat.choose (3 * r - 1) (r - 2) := by
    rw [← hY_card, ← Finset.card_powersetCard (r - 2) Y]
    apply Finset.card_le_card_of_injOn (fun E => (E.erase p).erase q)
    · intro E hE
      simp only [Fpq, Finset.mem_coe, Finset.mem_filter] at hE
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [Finset.mem_erase] at hx
        simp only [Y, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨hx.1, hx.2.1⟩
      · have hq_er : q ∈ E.erase p := Finset.mem_erase.2 ⟨hpq.symm, hE.2.2⟩
        rw [Finset.card_erase_of_mem hq_er, Finset.card_erase_of_mem hE.2.1, hU E hE.1]
        omega
    · intro E₁ hE₁ E₂ hE₂ heq
      simp only [Fpq, Finset.mem_coe, Finset.mem_filter] at hE₁ hE₂
      dsimp only at heq
      have h1 : E₁ = insert p (insert q ((E₁.erase p).erase q)) := by
        rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hpq.symm, hE₁.2.2⟩),
          Finset.insert_erase hE₁.2.1]
      have h2 : E₂ = insert p (insert q ((E₂.erase p).erase q)) := by
        rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hpq.symm, hE₂.2.2⟩),
          Finset.insert_erase hE₂.2.1]
      rw [h1, h2, heq]
  -- Bijections `GpM.card = Fp.card`, `GqM.card = Fq.card`, `F0M.card = F0.card`
  have hGp_card : GpM.card = Fp.card := by
    apply Finset.card_bij (fun S _ => insert p (S.map embY))
    · intro S hS
      simp only [GpM, Fp, Finset.mem_filter] at hS ⊢
      refine ⟨hS.2, Finset.mem_insert_self p _, ?_⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨hpq.symm, hq_not_map S⟩
    · intro S₁ _ S₂ _ heq
      have hmap : S₁.map embY = S₂.map embY := by
        rw [← Finset.erase_insert (hp_not_map S₁), heq, Finset.erase_insert (hp_not_map S₂)]
      ext x
      have := Finset.ext_iff.1 hmap (embY x)
      simpa [Finset.mem_map] using this
    · intro E hE
      simp only [Fp, Finset.mem_filter] at hE
      rcases hsurj_Y (E.erase p) (fun y hy => by
        simp only [Finset.mem_erase] at hy
        exact ⟨hy.1, fun hqy => hE.2.2 (hqy ▸ hy.2)⟩) with ⟨S, hSmap, hScard⟩
      have hins : insert p (S.map embY) = E := by rw [hSmap, Finset.insert_erase hE.2.1]
      refine ⟨S, ?_, hins⟩
      simp only [GpM, Finset.mem_filter, Finset.mem_powersetCard_univ]
      rw [hScard, Finset.card_erase_of_mem hE.2.1, hU E hE.1]
      exact ⟨rfl, hins.symm ▸ hE.1⟩
  have hGq_card : GqM.card = Fq.card := by
    apply Finset.card_bij (fun S _ => insert q (S.map embY))
    · intro S hS
      simp only [GqM, Fq, Finset.mem_filter] at hS ⊢
      refine ⟨hS.2, ?_, Finset.mem_insert_self q _⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨hpq, hp_not_map S⟩
    · intro S₁ _ S₂ _ heq
      have hmap : S₁.map embY = S₂.map embY := by
        rw [← Finset.erase_insert (hq_not_map S₁), heq, Finset.erase_insert (hq_not_map S₂)]
      ext x
      have := Finset.ext_iff.1 hmap (embY x)
      simpa [Finset.mem_map] using this
    · intro E hE
      simp only [Fq, Finset.mem_filter] at hE
      rcases hsurj_Y (E.erase q) (fun y hy => by
        simp only [Finset.mem_erase] at hy
        exact ⟨fun hpy => hE.2.1 (hpy ▸ hy.2), hy.1⟩) with ⟨S, hSmap, hScard⟩
      have hins : insert q (S.map embY) = E := by rw [hSmap, Finset.insert_erase hE.2.2]
      refine ⟨S, ?_, hins⟩
      simp only [GqM, Finset.mem_filter, Finset.mem_powersetCard_univ]
      rw [hScard, Finset.card_erase_of_mem hE.2.2, hU E hE.1]
      exact ⟨rfl, hins.symm ▸ hE.1⟩
  have hF0_card : F0M.card = F0.card := by
    apply Finset.card_bij (fun S _ => S.map embY)
    · intro S hS
      simp only [F0M, F0, Finset.mem_filter] at hS ⊢
      exact ⟨hS.2, hp_not_map S, hq_not_map S⟩
    · intro S₁ _ S₂ _ heq
      ext x
      have := Finset.ext_iff.1 heq (embY x)
      simpa [Finset.mem_map] using this
    · intro E hE
      simp only [F0, Finset.mem_filter] at hE
      rcases hsurj_Y E (fun y hy => ⟨fun hpy => hE.2.1 (hpy ▸ hy),
        fun hqy => hE.2.2 (hqy ▸ hy)⟩) with ⟨S, hSmap, hScard⟩
      refine ⟨S, ?_, hSmap⟩
      simp only [F0M, Finset.mem_filter, Finset.mem_powersetCard_univ]
      rw [hScard, hU E hE.1]
      exact ⟨rfl, hSmap.symm ▸ hE.1⟩
  refine ⟨GpM, GqM, F0M, Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _, ?_, hF0_card, ?_, by omega⟩
  · intro E hE A hA B hB hdEA hdEB hdAB
    have hE_F : E.map embY ∈ F := (Finset.mem_filter.1 hE).2
    have hA_F : insert p (A.map embY) ∈ F := (Finset.mem_filter.1 hA).2
    have hB_F : insert q (B.map embY) ∈ F := (Finset.mem_filter.1 hB).2
    have hd1 : Disjoint (E.map embY) (insert p (A.map embY)) :=
      Finset.disjoint_insert_right.2 ⟨hp_not_map E, (Finset.disjoint_map embY).2 hdEA⟩
    have hd2 : Disjoint (E.map embY) (insert q (B.map embY)) :=
      Finset.disjoint_insert_right.2 ⟨hq_not_map E, (Finset.disjoint_map embY).2 hdEB⟩
    have hd3 : Disjoint (insert p (A.map embY)) (insert q (B.map embY)) := by
      rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      exact ⟨by simp [hpq, hp_not_map B], hq_not_map A,
        (Finset.disjoint_map embY).2 hdAB⟩
    exact hN ⟨_, hE_F, _, hA_F, _, hB_F, hd1, hd2, hd3⟩
  · intro hpwi E₁ hE₁ E₂ hE₂ hd
    exact hpwi (E₁.map embY) (Finset.mem_filter.1 hE₁).2
      (E₂.map embY) (Finset.mem_filter.1 hE₂).2
      (hp_not_map E₁) (hq_not_map E₁) (hp_not_map E₂) (hq_not_map E₂)
      ((Finset.disjoint_map embY).2 hd)

/-- **Shadow `AS6` Theorem 3.1(4) — Unshifted Small-Avoider Hilton–Milner Gap (`as6_hilton_milner_gap`):**
For every `r ≥ 2`, every (even unshifted) `r`-uniform `NoThreeMatching` family `F` on `Fin (3r + 1)`,
and any two distinct vertices `p ≠ q`, if `F` contains at least one `{p, q}`-avoiding edge, then
`F.card + C(2r - 1, r - 1) ≤ (starTwoFamily (3 * r + 1) r).card + |{E ∈ F | p ∉ E ∧ q ∉ E}|`. -/
theorem as6_hilton_milner_gap {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (hU : IsUniform r F) (hN : NoThreeMatching F)
    (p q : Fin (3 * r + 1)) (hpq : p ≠ q)
    (havoid : (F.filter (fun E => p ∉ E ∧ q ∉ E)).Nonempty) :
    F.card + Nat.choose (2 * r - 1) (r - 1) ≤
      (starTwoFamily (3 * r + 1) r).card + (F.filter (fun E => p ∉ E ∧ q ∉ E)).card := by
  rcases two_vertex_link_decomp hr F hU hN p q hpq with
    ⟨GpM, GqM, F0M, hGp_sub, hGq_sub, hF0_sub, hno3, hF0_card, _, hF_le⟩
  have hF0M_ne : F0M.Nonempty := Finset.card_pos.1 (by rw [hF0_card]; exact Finset.card_pos.2 havoid)
  rcases hF0M_ne with ⟨E₀, hE₀⟩
  have hE₀_card : E₀.card = r := (Finset.mem_powersetCard.1 (hF0_sub hE₀)).2
  let Z : Finset (Fin (3 * r - 1)) := Finset.univ \ E₀
  have hZ_card : Z.card = 2 * r - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E₀), Finset.card_univ, Fintype.card_fin,
      hE₀_card]
    omega
  let PZ := Z.powersetCard (r - 1)
  have hPZ_sub : PZ ⊆ (Finset.univ : Finset (Fin (3 * r - 1))).powersetCard (r - 1) :=
    Finset.powersetCard_mono (Finset.subset_univ Z)
  have hPZ_card : PZ.card = Nat.choose (2 * r - 1) (r - 1) := by
    rw [Finset.card_powersetCard, hZ_card]
  let GpZ := GpM ∩ PZ
  let GqZ := GqM ∩ PZ
  -- Double-count ordered disjoint pairs `(A, B)` in `PZ ×ˢ PZ` (`A.card = B.card = r - 1`, `Z.card = 2r - 1`)
  let Pairs := (PZ ×ˢ PZ).filter (fun ab => Disjoint ab.1 ab.2)
  have hchoose_r_sub1 : Nat.choose r (r - 1) = r := by
    have h := Nat.choose_succ_self_right (r - 1)
    have hr1 : r - 1 + 1 = r := by omega
    rwa [hr1] at h
  have hPairs_card : Pairs.card = PZ.card * r := by
    have hbij : Pairs = PZ.biUnion (fun A =>
        ((Z \ A).powersetCard (r - 1)).map ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨A, B⟩
      simp only [Pairs, PZ, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_powersetCard, Finset.subset_sdiff]
      constructor
      · rintro ⟨⟨⟨hAZ, hcA⟩, ⟨hBZ, hcB⟩⟩, hd⟩
        exact ⟨A, ⟨hAZ, hcA⟩, B, ⟨⟨hBZ, hd.symm⟩, hcB⟩, rfl⟩
      · rintro ⟨A', ⟨hAZ, hcA⟩, B', ⟨⟨hBZ, hd⟩, hcB⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hAZ, hcA⟩, ⟨hBZ, hcB⟩⟩, hd.symm⟩
    have hdisj : (PZ : Set (Finset (Fin (3 * r - 1)))).PairwiseDisjoint
        (fun A => ((Z \ A).powersetCard (r - 1)).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro A₁ _ A₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.1 hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.1 hx2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    rw [hbij, Finset.card_biUnion hdisj]
    have hconst : ∀ A ∈ PZ,
        (((Z \ A).powersetCard (r - 1)).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩).card = r := by
      intro A hA
      rcases Finset.mem_powersetCard.1 hA with ⟨hAZ, hcA⟩
      have hZA : (Z \ A).card = r := by
        rw [Finset.card_sdiff_of_subset hAZ, hZ_card, hcA]; omega
      rw [Finset.card_map, Finset.card_powersetCard, hZA, hchoose_r_sub1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  let P₁ := Pairs.filter (fun ab => ab.1 ∈ GpZ)
  let P₂ := Pairs.filter (fun ab => ab.2 ∈ GqZ)
  have hP₁_card : P₁.card = GpZ.card * r := by
    have hbij : P₁ = GpZ.biUnion (fun A =>
        ((Z \ A).powersetCard (r - 1)).map ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨A, B⟩
      simp only [P₁, Pairs, GpZ, PZ, Finset.mem_filter, Finset.mem_product, Finset.mem_inter,
        Finset.mem_biUnion, Finset.mem_map, Finset.mem_powersetCard, Finset.subset_sdiff]
      constructor
      · rintro ⟨⟨⟨⟨hAZ, hcA⟩, ⟨hBZ, hcB⟩⟩, hd⟩, hAGp, _⟩
        exact ⟨A, ⟨hAGp, hAZ, hcA⟩, B, ⟨⟨hBZ, hd.symm⟩, hcB⟩, rfl⟩
      · rintro ⟨A', ⟨hAGp, hAZ, hcA⟩, B', ⟨⟨hBZ, hd⟩, hcB⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨⟨hAZ, hcA⟩, ⟨hBZ, hcB⟩⟩, hd.symm⟩, hAGp, hAZ, hcA⟩
    have hdisj : (GpZ : Set (Finset (Fin (3 * r - 1)))).PairwiseDisjoint
        (fun A => ((Z \ A).powersetCard (r - 1)).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro A₁ _ A₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.1 hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.1 hx2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    rw [hbij, Finset.card_biUnion hdisj]
    have hconst : ∀ A ∈ GpZ,
        (((Z \ A).powersetCard (r - 1)).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩).card = r := by
      intro A hA
      rcases Finset.mem_powersetCard.1 (Finset.mem_inter.1 hA).2 with ⟨hAZ, hcA⟩
      have hZA : (Z \ A).card = r := by
        rw [Finset.card_sdiff_of_subset hAZ, hZ_card, hcA]; omega
      rw [Finset.card_map, Finset.card_powersetCard, hZA, hchoose_r_sub1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hP₂_card : P₂.card = GqZ.card * r := by
    let P₂' := Pairs.filter (fun ab => ab.1 ∈ GqZ)
    have hswap : P₂.card = P₂'.card := by
      apply Finset.card_bij (fun ab _ => (ab.2, ab.1))
      · rintro ⟨A, B⟩ hab
        simp only [P₂, P₂', Pairs, Finset.mem_filter, Finset.mem_product] at hab ⊢
        exact ⟨⟨⟨hab.1.1.2, hab.1.1.1⟩, hab.1.2.symm⟩, hab.2⟩
      · rintro ⟨A₁, B₁⟩ _ ⟨A₂, B₂⟩ _ h; cases h; rfl
      · rintro ⟨A, B⟩ hab
        refine ⟨(B, A), ?_, rfl⟩
        simp only [P₂, P₂', Pairs, Finset.mem_filter, Finset.mem_product] at hab ⊢
        exact ⟨⟨⟨hab.1.1.2, hab.1.1.1⟩, hab.1.2.symm⟩, hab.2⟩
    rw [hswap]
    have hbij : P₂' = GqZ.biUnion (fun A =>
        ((Z \ A).powersetCard (r - 1)).map ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨A, B⟩
      simp only [P₂', Pairs, GqZ, PZ, Finset.mem_filter, Finset.mem_product, Finset.mem_inter,
        Finset.mem_biUnion, Finset.mem_map, Finset.mem_powersetCard, Finset.subset_sdiff]
      constructor
      · rintro ⟨⟨⟨⟨hAZ, hcA⟩, ⟨hBZ, hcB⟩⟩, hd⟩, hAGq, _⟩
        exact ⟨A, ⟨hAGq, hAZ, hcA⟩, B, ⟨⟨hBZ, hd.symm⟩, hcB⟩, rfl⟩
      · rintro ⟨A', ⟨hAGq, hAZ, hcA⟩, B', ⟨⟨hBZ, hd⟩, hcB⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨⟨hAZ, hcA⟩, ⟨hBZ, hcB⟩⟩, hd.symm⟩, hAGq, hAZ, hcA⟩
    have hdisj : (GqZ : Set (Finset (Fin (3 * r - 1)))).PairwiseDisjoint
        (fun A => ((Z \ A).powersetCard (r - 1)).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro A₁ _ A₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.1 hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.1 hx2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    rw [hbij, Finset.card_biUnion hdisj]
    have hconst : ∀ A ∈ GqZ,
        (((Z \ A).powersetCard (r - 1)).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩).card = r := by
      intro A hA
      rcases Finset.mem_powersetCard.1 (Finset.mem_inter.1 hA).2 with ⟨hAZ, hcA⟩
      have hZA : (Z \ A).card = r := by
        rw [Finset.card_sdiff_of_subset hAZ, hZ_card, hcA]; omega
      rw [Finset.card_map, Finset.card_powersetCard, hZA, hchoose_r_sub1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hd_P12 : Disjoint P₁ P₂ := Finset.disjoint_left.2 fun ⟨A, B⟩ h1 h2 => by
    simp only [P₁, P₂, Pairs, GpZ, GqZ, PZ, Finset.mem_filter, Finset.mem_inter,
      Finset.mem_powersetCard] at h1 h2
    have hdEA : Disjoint E₀ A := Finset.disjoint_left.2 fun x hxE hxA =>
      (Finset.mem_sdiff.1 (h1.2.2.1 hxA)).2 hxE
    have hdEB : Disjoint E₀ B := Finset.disjoint_left.2 fun x hxE hxB =>
      (Finset.mem_sdiff.1 (h2.2.2.1 hxB)).2 hxE
    exact hno3 E₀ hE₀ A h1.2.1 B h2.2.1 hdEA hdEB h1.1.2
  have hP12_sub : P₁ ∪ P₂ ⊆ Pairs :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hZ_sum_le : GpZ.card + GqZ.card ≤ Nat.choose (2 * r - 1) (r - 1) := by
    have hle := Finset.card_le_card hP12_sub
    rw [Finset.card_union_of_disjoint hd_P12, hP₁_card, hP₂_card, hPairs_card, hPZ_card] at hle
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r by omega)
    linarith
  -- Bound `GpM \ PZ` and `GqM \ PZ` inside `univ.powersetCard (r - 1) \ PZ`
  let U_r1 := (Finset.univ : Finset (Fin (3 * r - 1))).powersetCard (r - 1)
  have hUr1_card : U_r1.card = Nat.choose (3 * r - 1) (r - 1) := by
    simp [U_r1, Finset.card_powersetCard]
  have hout_card : (U_r1 \ PZ).card =
      Nat.choose (3 * r - 1) (r - 1) - Nat.choose (2 * r - 1) (r - 1) := by
    rw [Finset.card_sdiff_of_subset hPZ_sub, hUr1_card, hPZ_card]
  have hGp_out : (GpM \ PZ).card ≤ (U_r1 \ PZ).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hGp_sub (Finset.Subset.refl _))
  have hGq_out : (GqM \ PZ).card ≤ (U_r1 \ PZ).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hGq_sub (Finset.Subset.refl _))
  have hGp_split : GpM.card = GpZ.card + (GpM \ PZ).card :=
    (Finset.card_inter_add_card_sdiff GpM PZ).symm
  have hGq_split : GqM.card = GqZ.card + (GqM \ PZ).card :=
    (Finset.card_inter_add_card_sdiff GqM PZ).symm
  have hPZ_le_Ur1 : Nat.choose (2 * r - 1) (r - 1) ≤ Nat.choose (3 * r - 1) (r - 1) :=
    hPZ_card ▸ hUr1_card ▸ Finset.card_le_card hPZ_sub
  rw [starTwo_card_eq_two_vertex_decomp hr, ← hF0_card]
  omega

/-- **Shadow `AS6` Theorem 3.1(2) — Unshifted Single-Avoider Hilton–Milner Bound:**
If `F` has a unique `{p, q}`-avoiding edge (`|F_0({p, q})| = 1`), then
`F.card ≤ (starTwoFamily (3 * r + 1) r).card - C(2r - 1, r - 1) + 1`. -/
theorem as6_single_avoider_hilton_milner {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (hU : IsUniform r F) (hN : NoThreeMatching F)
    (p q : Fin (3 * r + 1)) (hpq : p ≠ q)
    (h1 : (F.filter (fun E => p ∉ E ∧ q ∉ E)).card = 1) :
    F.card ≤ (starTwoFamily (3 * r + 1) r).card - Nat.choose (2 * r - 1) (r - 1) + 1 := by
  have hne : (F.filter (fun E => p ∉ E ∧ q ∉ E)).Nonempty := Finset.card_pos.1 (by omega)
  have hgap := as6_hilton_milner_gap hr F hU hN p q hpq hne
  have hstar_ge : Nat.choose (2 * r - 1) (r - 1) ≤ (starTwoFamily (3 * r + 1) r).card := by
    rw [starTwo_card_eq_two_vertex_decomp hr]
    have hmono : Nat.choose (2 * r - 1) (r - 1) ≤ Nat.choose (3 * r - 1) (r - 1) :=
      Nat.choose_le_choose (r - 1) (by omega)
    omega
  omega

/-! ### Katona Circle Helpers for `Theorem K` (`theorem_K_unshifted`) -/

/-- Presburger-friendly cyclic addition `(a + b) mod M` for `a, b < M`. -/
def cycAdd (M a b : ℕ) : ℕ :=
  if a + b < M then a + b else a + b - M

theorem cycAdd_lt {M a b : ℕ} (ha : a < M) (hb : b < M) : cycAdd M a b < M := by
  unfold cycAdd; split <;> omega

theorem cycAdd_right_cancel {M a b₁ b₂ : ℕ} (_ha : a < M) (hb₁ : b₁ < M) (hb₂ : b₂ < M)
    (h : cycAdd M a b₁ = cycAdd M a b₂) : b₁ = b₂ := by
  unfold cycAdd at h; split at h <;> split at h <;> omega

theorem cycAdd_assoc {M a b c : ℕ} (ha : a < M) (hb : b < M) (hc : c < M) :
    cycAdd M (cycAdd M a b) c = cycAdd M a (cycAdd M b c) := by
  have hab := cycAdd_lt ha hb
  have hbc := cycAdd_lt hb hc
  unfold cycAdd at hab hbc ⊢
  split <;> split <;> split <;> split <;> omega

/-- Cyclic rotation permutation `x ↦ (s + x) mod M` on `Fin M`. -/
def rotFin {M : ℕ} (s : Fin M) : Equiv.Perm (Fin M) where
  toFun x := ⟨cycAdd M s.val x.val, cycAdd_lt s.isLt x.isLt⟩
  invFun x :=
    let inv := if s.val = 0 then 0 else M - s.val
    ⟨cycAdd M inv x.val, cycAdd_lt (by dsimp only [inv]; split <;> omega) x.isLt⟩
  left_inv x := by
    ext
    dsimp only [cycAdd]
    have hs := s.isLt
    have hx := x.isLt
    split <;> split <;> split <;> omega
  right_inv x := by
    ext
    dsimp only [cycAdd]
    have hs := s.isLt
    have hx := x.isLt
    split <;> split <;> split <;> omega

/-- Cyclic arc of length `k ≤ M` starting at `j : Fin M` along `σ : Equiv.Perm (Fin M)`. -/
def cycArc {M : ℕ} (k : ℕ) (_hk : k ≤ M) (j : Fin M) (σ : Equiv.Perm (Fin M)) :
    Finset (Fin M) :=
  ((Finset.univ : Finset (Fin M)).filter (fun t => t.val < k)).map
    ((rotFin j).toEmbedding.trans σ.toEmbedding)

theorem cycArc_card {M k : ℕ} (hk : k ≤ M) (j : Fin M) (σ : Equiv.Perm (Fin M)) :
    (cycArc k hk j σ).card = k := by
  unfold cycArc
  rw [Finset.card_map, card_filter_val_lt hk]

theorem mem_cycArc_iff {M k : ℕ} (hk : k ≤ M) (j : Fin M) (σ : Equiv.Perm (Fin M)) (y : Fin M) :
    y ∈ cycArc k hk j σ ↔
      ∃ t : Fin M, t.val < k ∧ σ ⟨cycAdd M j.val t.val, cycAdd_lt j.isLt t.isLt⟩ = y := by
  simp [cycArc, rotFin]

theorem cycArc_rot {M k : ℕ} (hk : k ≤ M) (s d : Fin M) (σ : Equiv.Perm (Fin M)) :
    cycArc k hk (rotFin s d) σ = cycArc k hk d (σ * rotFin s) := by
  ext y
  rw [mem_cycArc_iff, mem_cycArc_iff]
  constructor
  · rintro ⟨t, htk, rfl⟩
    refine ⟨t, htk, ?_⟩
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, rotFin, Equiv.coe_fn_mk]
    congr 1
    exact Fin.ext (cycAdd_assoc s.isLt d.isLt t.isLt).symm
  · rintro ⟨t, htk, rfl⟩
    refine ⟨t, htk, ?_⟩
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, rotFin, Equiv.coe_fn_mk]
    congr 1
    exact Fin.ext (cycAdd_assoc s.isLt d.isLt t.isLt)

/-- Equicardinal subsets of `Fin M` have the same number of `0`-arc permutations, so
`|{σ : Equiv.Perm (Fin M) | cycArc k hk j σ ∈ H}| = H.card * c_k` for every `H ⊆ powersetCard k univ`. -/
theorem card_perm_cycArc_mem {M k : ℕ} (hM : 1 ≤ M) (hk : k ≤ M) (j : Fin M)
    (H : Finset (Finset (Fin M)))
    (hH : H ⊆ (Finset.univ : Finset (Fin M)).powersetCard k) :
    let S₀ : Finset (Fin M) := Finset.univ.filter (fun t => t.val < k)
    let z0 : Fin M := ⟨0, hM⟩
    let c := ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter
      (fun σ => cycArc k hk z0 σ = S₀)).card
    ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter
      (fun σ => cycArc k hk j σ ∈ H)).card = H.card * c := by
  intro S₀ z0 c
  have hS₀_card : S₀.card = k := card_filter_val_lt hk
  have hrot0 : rotFin z0 = Equiv.refl (Fin M) := by
    ext x
    simp only [rotFin, z0, cycAdd, Nat.zero_add, x.isLt, ↓reduceIte, Equiv.coe_fn_mk,
      Equiv.refl_apply]
  -- First reduce `j` to `z0` via `σ ↦ σ * rotFin j`
  have hj_eq : ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter
      (fun σ => cycArc k hk j σ ∈ H)).card =
      ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter
        (fun σ => cycArc k hk z0 σ ∈ H)).card := by
    apply Finset.card_bij (fun σ _ => σ * rotFin j)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have heq := cycArc_rot hk j z0 σ
      have hrz : rotFin j z0 = j := by
        ext
        simp only [rotFin, z0, cycAdd, Nat.add_zero, j.isLt, ↓reduceIte, Equiv.coe_fn_mk]
      rw [hrz] at heq
      exact heq ▸ hσ
    · intro σ₁ _ σ₂ _ heq
      exact mul_right_cancel heq
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨τ * (rotFin j)⁻¹, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heq := cycArc_rot hk j z0 (τ * (rotFin j)⁻¹)
      have hrz : rotFin j z0 = j := by
        ext
        simp only [rotFin, z0, cycAdd, Nat.add_zero, j.isLt, ↓reduceIte, Equiv.coe_fn_mk]
      have hmul : τ * (rotFin j)⁻¹ * rotFin j = τ := by group
      rw [hrz, hmul] at heq
      exact heq.symm ▸ hτ
  rw [hj_eq]
  -- Partition by `S = cycArc k hk z0 σ ∈ H`
  have hbiU : (Finset.univ : Finset (Equiv.Perm (Fin M))).filter
      (fun σ => cycArc k hk z0 σ ∈ H) =
      H.biUnion (fun S => Finset.univ.filter (fun σ => cycArc k hk z0 σ = S)) := by
    ext σ; simp
  have hdisj : (H : Set (Finset (Fin M))).PairwiseDisjoint
      (fun S => (Finset.univ : Finset (Equiv.Perm (Fin M))).filter
        (fun σ => cycArc k hk z0 σ = S)) := by
    intro S₁ _ S₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hbiU, Finset.card_biUnion hdisj]
  -- Show every fiber `{σ | cycArc k hk z0 σ = S}` (`S ∈ H`) has size `c`
  have hfiber : ∀ S ∈ H,
      ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter
        (fun σ => cycArc k hk z0 σ = S)).card = c := by
    intro S hSH
    have hS_card : S.card = k := (Finset.mem_powersetCard.1 (hH hSH)).2
    have hc_in : Fintype.card {x : Fin M // x ∈ S₀} = Fintype.card {x : Fin M // x ∈ S} := by
      simp [Fintype.card_coe, hS₀_card, hS_card]
    have hc_out : Fintype.card {x : Fin M // x ∉ S₀} = Fintype.card {x : Fin M // x ∉ S} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc_in]
    let π : Equiv.Perm (Fin M) :=
      (Equiv.sumCompl (· ∈ S₀)).symm.trans
        ((Equiv.sumCongr (Fintype.equivOfCardEq hc_in) (Fintype.equivOfCardEq hc_out)).trans
          (Equiv.sumCompl (· ∈ S)))
    have hπ_map : S₀.map π.toEmbedding = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rcases Finset.mem_map.1 hy with ⟨x, hxS₀, rfl⟩
        change π x ∈ S
        dsimp only [π, Equiv.trans_apply]
        have hsum : (Equiv.sumCompl (· ∈ S₀)).symm x = Sum.inl ⟨x, hxS₀⟩ := by
          apply (Equiv.sumCompl (· ∈ S₀)).injective
          rw [Equiv.apply_symm_apply]
          rfl
        rw [hsum]
        exact (Fintype.equivOfCardEq hc_in ⟨x, hxS₀⟩).property
      · rw [Finset.card_map, hS₀_card, hS_card]
    have harc_mul : ∀ σ : Equiv.Perm (Fin M),
        cycArc k hk z0 (π * σ) = (cycArc k hk z0 σ).map π.toEmbedding := by
      intro σ
      unfold cycArc
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul,
        Function.comp_apply]
      constructor
      · rintro ⟨t, htk, rfl⟩
        exact ⟨σ (rotFin z0 t), ⟨t, htk, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨t, htk, rfl⟩, rfl⟩
        exact ⟨t, htk, rfl⟩
    symm
    apply Finset.card_bij (fun σ _ => π * σ)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [harc_mul, hσ, hπ_map]
    · intro σ₁ _ σ₂ _ heq
      exact mul_left_cancel heq
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨π⁻¹ * τ, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Finset.map_injective π.toEmbedding
      rw [← harc_mul, show π * (π⁻¹ * τ) = τ by group, hτ, hπ_map]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- **Katona's Circle Lemma + Pairwise-Disjoint Conflict Bound (`Theorem K` Pointwise Core):**
On `Fin (3r - 1)` (`r ≥ 2`), for any `GpM, GqM ⊆ powersetCard (r - 1) univ` and pairwise-intersecting
`F0M ⊆ powersetCard r univ` with no 3-matching `(E ∈ F0M, A ∈ GpM, B ∈ GqM)`, every cyclic
permutation `σ : Equiv.Perm (Fin (3r - 1))` satisfies
`∑ j, (1_{arc_{r-1} j σ ∈ GpM} + 1_{arc_{r-1} j σ ∈ GqM} + 2 * 1_{arc_r j σ ∈ F0M}) ≤ 2 * (3r - 1)`. -/
theorem katona_circle_weight_le {r : ℕ} (hr : 2 ≤ r)
    (GpM GqM F0M : Finset (Finset (Fin (3 * r - 1))))
    (hno3 : ∀ E ∈ F0M, ∀ A ∈ GpM, ∀ B ∈ GqM,
      Disjoint E A → Disjoint E B → ¬ Disjoint A B)
    (hpwi : ∀ E₁ ∈ F0M, ∀ E₂ ∈ F0M, ¬ Disjoint E₁ E₂)
    (σ : Equiv.Perm (Fin (3 * r - 1))) :
    let M := 3 * r - 1
    let hr1 : r - 1 ≤ M := by omega
    let hr0 : r ≤ M := by omega
    (∑ j : Fin M,
      ((if cycArc (r - 1) hr1 j σ ∈ GpM then 1 else 0) +
       (if cycArc (r - 1) hr1 j σ ∈ GqM then 1 else 0) +
       2 * (if cycArc r hr0 j σ ∈ F0M then 1 else 0))) ≤ 2 * M := by
  intro M hr1 hr0
  let w (τ : Equiv.Perm (Fin M)) (j : Fin M) : ℕ :=
    (if cycArc (r - 1) hr1 j τ ∈ GpM then 1 else 0) +
    (if cycArc (r - 1) hr1 j τ ∈ GqM then 1 else 0) +
    2 * (if cycArc r hr0 j τ ∈ F0M then 1 else 0)
  let W (τ : Equiv.Perm (Fin M)) : ℕ := ∑ j : Fin M, w τ j
  have hW_rot : ∀ (τ : Equiv.Perm (Fin M)) (s : Fin M), W τ = W (τ * rotFin s) := by
    intro τ s
    dsimp only [W]
    rw [← Equiv.sum_comp (rotFin s)]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [w]
    rw [cycArc_rot hr1 s d τ, cycArc_rot hr0 s d τ]
  -- Helper: disjointness of two arcs from disjoint index intervals
  have harc_disj : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ M) (hk₂ : k₂ ≤ M) (j₁ j₂ : Fin M)
      (τ : Equiv.Perm (Fin M)),
      (∀ t₁ < k₁, ∀ t₂ < k₂, cycAdd M j₁.val t₁ ≠ cycAdd M j₂.val t₂) →
      Disjoint (cycArc k₁ hk₁ j₁ τ) (cycArc k₂ hk₂ j₂ τ) := by
    intro k₁ k₂ hk₁ hk₂ j₁ j₂ τ hne
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases (mem_cycArc_iff hk₁ j₁ τ y).1 hy1 with ⟨t₁, ht₁, rfl⟩
    rcases (mem_cycArc_iff hk₂ j₂ τ _).1 hy2 with ⟨t₂, ht₂, heq⟩
    have hinj := congrArg Fin.val (τ.injective heq)
    exact hne t₁.val ht₁ t₂.val ht₂ hinj.symm
  let I₀ (τ : Equiv.Perm (Fin M)) : Finset (Fin M) :=
    Finset.univ.filter (fun j => cycArc r hr0 j τ ∈ F0M)
  rcases (I₀ σ).eq_empty_or_nonempty with hI0_empty | ⟨u₀, hu₀⟩
  · -- Empty `I₀ σ`: every term is `≤ 1 + 1 + 0 = 2`
    calc
      W σ ≤ ∑ _j : Fin M, 2 := by
        apply Finset.sum_le_sum
        intro j _
        have hj_not : cycArc r hr0 j σ ∉ F0M := fun h => by
          have : j ∈ I₀ σ := Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩
          rw [hI0_empty] at this
          cases this
        dsimp only [w]
        simp only [hj_not, ↓reduceIte]
        by_cases h1 : cycArc (r - 1) hr1 j σ ∈ GpM <;>
        by_cases h2 : cycArc (r - 1) hr1 j σ ∈ GqM <;> simp [h1, h2]
      _ = 2 * M := by simp [Finset.sum_const, Fintype.card_fin, Nat.mul_comm]
  · -- Nonempty `I₀ σ`: rotate by `u₀` so `0 ∈ I₀ σ₁`, then if needed rotate by `min {x ≥ 2r}`
    let z0 : Fin M := ⟨0, by omega⟩
    let σ₁ := σ * rotFin u₀
    have h0_in_1 : z0 ∈ I₀ σ₁ := by
      simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu₀ ⊢
      have heq := cycArc_rot hr0 u₀ z0 σ
      have hrz : rotFin u₀ z0 = u₀ := by
        ext; simp [rotFin, z0, cycAdd, u₀.isLt]
      rw [hrz] at heq
      exact heq ▸ hu₀
    -- Every `x ∈ I₀ σ₁` satisfies `x.val < r ∨ 2 * r ≤ x.val`
    have hsplit_1 : ∀ x ∈ I₀ σ₁, x.val < r ∨ 2 * r ≤ x.val := by
      intro x hx
      by_contra hmid
      have hx_lo : r ≤ x.val := by omega
      have hx_hi : x.val < 2 * r := by omega
      have hd : Disjoint (cycArc r hr0 z0 σ₁) (cycArc r hr0 x σ₁) := by
        apply harc_disj hr0 hr0 z0 x σ₁
        intro t₁ ht₁ t₂ ht₂
        dsimp only [z0, cycAdd, M]
        have := x.isLt
        split <;> split <;> omega
      exact hpwi _ (Finset.mem_filter.1 h0_in_1).2 _ (Finset.mem_filter.1 hx).2 hd
    -- Construct `σ₂` with `W σ = W σ₂` and `∀ y ∈ I₀ σ₂, y.val < r`!
    have hex_confined : ∃ σ₂ : Equiv.Perm (Fin M), W σ = W σ₂ ∧ ∀ y ∈ I₀ σ₂, y.val < r := by
      let Shi := (I₀ σ₁).filter (fun x => 2 * r ≤ x.val)
      rcases Shi.eq_empty_or_nonempty with hShi_empty | hShi_ne
      · refine ⟨σ₁, hW_rot σ u₀, fun y hy => ?_⟩
        rcases hsplit_1 y hy with hlt | hge
        · exact hlt
        · exfalso
          have : y ∈ Shi := Finset.mem_filter.2 ⟨hy, hge⟩
          rw [hShi_empty] at this
          cases this
      · let s := Shi.min' hShi_ne
        have hs_mem : s ∈ Shi := Finset.min'_mem Shi hShi_ne
        have hs_I0 : s ∈ I₀ σ₁ := (Finset.mem_filter.1 hs_mem).1
        have hs_ge : 2 * r ≤ s.val := (Finset.mem_filter.1 hs_mem).2
        refine ⟨σ₁ * rotFin s, (hW_rot σ u₀).trans (hW_rot σ₁ s), fun y hy => ?_⟩
        let x := rotFin s y
        have hx_I0 : x ∈ I₀ σ₁ := by
          simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rw [cycArc_rot hr0 s y σ₁]
          exact hy
        have hx_val : x.val = cycAdd M s.val y.val := rfl
        rcases hsplit_1 x hx_I0 with hx_lt | hx_ge
        · -- `x.val < r`: `cycArc r s` and `cycArc r x` must intersect!
          have hnot_disj : ¬ Disjoint (cycArc r hr0 s σ₁) (cycArc r hr0 x σ₁) :=
            hpwi _ (Finset.mem_filter.1 hs_I0).2 _ (Finset.mem_filter.1 hx_I0).2
          have hex_hit : ∃ t₁ < r, ∃ t₂ < r, cycAdd M s.val t₁ = cycAdd M x.val t₂ := by
            by_contra hno
            push Not at hno
            exact hnot_disj (harc_disj hr0 hr0 s x σ₁ hno)
          rcases hex_hit with ⟨t₁, ht₁, t₂, ht₂, heq_hit⟩
          have hs_lt := s.isLt
          have hy_lt := y.isLt
          dsimp only [cycAdd, M] at heq_hit hx_val
          split at heq_hit <;> split at heq_hit <;> split at hx_val <;> omega
        · -- `2 * r ≤ x.val`: `s ≤ x`, so `s.val + y.val < M` and `y.val = x.val - s.val < r`!
          have hs_le_x : s.val ≤ x.val := Finset.min'_le Shi x (Finset.mem_filter.2 ⟨hx_I0, hx_ge⟩)
          have hs_lt := s.isLt
          have hx_lt := x.isLt
          have hy_lt := y.isLt
          dsimp only [cycAdd, M] at hx_val
          split at hx_val <;> omega
    rcases hex_confined with ⟨σ₂, hW_eq, hI0_lt⟩
    change W σ ≤ 2 * M
    rw [hW_eq]
    -- Define the `r` conflict pairs `(uPair d, vPair d)` for `d : Fin r`:
    -- `d = 0 ↦ (r, 2r - 1)`, `1 ≤ d ≤ r - 2 ↦ (d + r, d + 2r)`, `d = r - 1 ↦ (0, 2r)`.
    let g (j : Fin M) : ℕ :=
      (if cycArc (r - 1) hr1 j σ₂ ∈ GpM then 1 else 0) +
      (if cycArc (r - 1) hr1 j σ₂ ∈ GqM then 1 else 0)
    let f0 (j : Fin M) : ℕ := 2 * (if cycArc r hr0 j σ₂ ∈ F0M then 1 else 0)
    have hg_le2 : ∀ j : Fin M, g j ≤ 2 := by
      intro j; dsimp only [g]
      by_cases h1 : cycArc (r - 1) hr1 j σ₂ ∈ GpM <;>
      by_cases h2 : cycArc (r - 1) hr1 j σ₂ ∈ GqM <;> simp [h1, h2]
    let uVal (d : ℕ) : ℕ :=
      if d = 0 then r else if d = r - 1 then 0 else d + r
    let vVal (d : ℕ) : ℕ :=
      if d = 0 then 2 * r - 1 else if d = r - 1 then 2 * r else d + 2 * r
    have huVal_lt : ∀ d : Fin r, uVal d.val < M := by
      intro d; have := d.isLt; dsimp only [uVal, M]; split <;> (try split) <;> omega
    have hvVal_lt : ∀ d : Fin r, vVal d.val < M := by
      intro d; have := d.isLt; dsimp only [vVal, M]; split <;> (try split) <;> omega
    let uPair (d : Fin r) : Fin M := ⟨uVal d.val, huVal_lt d⟩
    let vPair (d : Fin r) : Fin M := ⟨vVal d.val, hvVal_lt d⟩
    have hu_cases : ∀ d : Fin r,
        (d.val = 0 ∧ (uPair d).val = r) ∨
        (d.val = r - 1 ∧ (uPair d).val = 0) ∨
        (1 ≤ d.val ∧ d.val + 1 < r ∧ (uPair d).val = d.val + r) := by
      intro d; have := d.isLt
      by_cases h0 : d.val = 0
      · left; refine ⟨h0, ?_⟩; simp only [uPair, uVal, h0, ↓reduceIte]
      · by_cases hr' : d.val = r - 1
        · right; left; refine ⟨hr', ?_⟩
          have h0' : r - 1 ≠ 0 := by omega
          simp only [uPair, uVal, hr', h0', ↓reduceIte]
        · right; right; refine ⟨by omega, by omega, ?_⟩
          simp only [uPair, uVal, h0, hr', ↓reduceIte]
    have hv_cases : ∀ d : Fin r,
        (d.val = 0 ∧ (vPair d).val = 2 * r - 1) ∨
        (d.val = r - 1 ∧ (vPair d).val = 2 * r) ∨
        (1 ≤ d.val ∧ d.val + 1 < r ∧ (vPair d).val = d.val + 2 * r) := by
      intro d; have := d.isLt
      by_cases h0 : d.val = 0
      · left; refine ⟨h0, ?_⟩; simp only [vPair, vVal, h0, ↓reduceIte]
      · by_cases hr' : d.val = r - 1
        · right; left; refine ⟨hr', ?_⟩
          have h0' : r - 1 ≠ 0 := by omega
          simp only [vPair, vVal, hr', h0', ↓reduceIte]
        · right; right; refine ⟨by omega, by omega, ?_⟩
          simp only [vPair, vVal, h0, hr', ↓reduceIte]
    -- Key conflict bound: for every `d : Fin r`, `g (uPair d) + g (vPair d) + f0 ⟨d.val, _⟩ ≤ 4`!
    have hpair_le4 : ∀ d : Fin r,
        g (uPair d) + g (vPair d) + f0 ⟨d.val, by omega⟩ ≤ 4 := by
      intro d
      let dM : Fin M := ⟨d.val, by omega⟩
      by_cases hdF0 : cycArc r hr0 dM σ₂ ∈ F0M
      · have hf0_eq : f0 ⟨d.val, by omega⟩ = 2 := by simp [f0, dM] at hdF0 ⊢; exact hdF0
        -- Show `cycArc r dM`, `cycArc (r - 1) (uPair d)`, and `cycArc (r - 1) (vPair d)` are
        -- pairwise disjoint!
        have hd_du : Disjoint (cycArc r hr0 dM σ₂) (cycArc (r - 1) hr1 (uPair d) σ₂) := by
          apply harc_disj hr0 hr1 dM (uPair d) σ₂
          intro t₁ ht₁ t₂ ht₂
          have hd_lt := d.isLt
          have hdM_val : dM.val = d.val := rfl
          rw [hdM_val]
          rcases hu_cases d with ⟨h0, hu⟩ | ⟨hr', hu⟩ | ⟨hge1, hlt, hu⟩ <;>
            (rw [hu]; dsimp only [cycAdd, M]; split <;> split <;> omega)
        have hd_dv : Disjoint (cycArc r hr0 dM σ₂) (cycArc (r - 1) hr1 (vPair d) σ₂) := by
          apply harc_disj hr0 hr1 dM (vPair d) σ₂
          intro t₁ ht₁ t₂ ht₂
          have hd_lt := d.isLt
          have hdM_val : dM.val = d.val := rfl
          rw [hdM_val]
          rcases hv_cases d with ⟨h0, hv⟩ | ⟨hr', hv⟩ | ⟨hge1, hlt, hv⟩ <;>
            (rw [hv]; dsimp only [cycAdd, M]; split <;> split <;> omega)
        have hd_uv : Disjoint (cycArc (r - 1) hr1 (uPair d) σ₂)
            (cycArc (r - 1) hr1 (vPair d) σ₂) := by
          apply harc_disj hr1 hr1 (uPair d) (vPair d) σ₂
          intro t₁ ht₁ t₂ ht₂
          rcases hu_cases d with ⟨h0, hu⟩ | ⟨hr', hu⟩ | ⟨hge1, hlt, hu⟩ <;>
            rcases hv_cases d with ⟨h0', hv⟩ | ⟨hr'', hv⟩ | ⟨hge1', hlt', hv⟩ <;>
            (rw [hu, hv]; dsimp only [cycAdd, M]; split <;> split <;> omega)
        have hnot1 : ¬ (cycArc (r - 1) hr1 (uPair d) σ₂ ∈ GpM ∧
            cycArc (r - 1) hr1 (vPair d) σ₂ ∈ GqM) :=
          fun ⟨hu, hv⟩ => hno3 _ hdF0 _ hu _ hv hd_du hd_dv hd_uv
        have hnot2 : ¬ (cycArc (r - 1) hr1 (vPair d) σ₂ ∈ GpM ∧
            cycArc (r - 1) hr1 (uPair d) σ₂ ∈ GqM) :=
          fun ⟨hv, hu⟩ => hno3 _ hdF0 _ hv _ hu hd_dv hd_du hd_uv.symm
        have hguv_le2 : g (uPair d) + g (vPair d) ≤ 2 := by
          have hA : (if cycArc (r - 1) hr1 (uPair d) σ₂ ∈ GpM then 1 else 0) +
              (if cycArc (r - 1) hr1 (vPair d) σ₂ ∈ GqM then 1 else 0) ≤ 1 := by
            split <;> split
            · exfalso; exact hnot1 ⟨‹_›, ‹_›⟩
            all_goals omega
          have hB : (if cycArc (r - 1) hr1 (uPair d) σ₂ ∈ GqM then 1 else 0) +
              (if cycArc (r - 1) hr1 (vPair d) σ₂ ∈ GpM then 1 else 0) ≤ 1 := by
            split <;> split
            · exfalso; exact hnot2 ⟨‹_›, ‹_›⟩
            all_goals omega
          dsimp only [g]
          omega
        rw [hf0_eq]
        omega
      · have hf0_eq : f0 ⟨d.val, by omega⟩ = 0 := by
          change f0 dM = 0; simp [f0, hdF0]
        have hgu := hg_le2 (uPair d)
        have hgv := hg_le2 (vPair d)
        rw [hf0_eq]
        omega
    -- Split `W σ₂ = (∑ j, g j) + (∑ j, f0 j)`:
    -- `∑ j : Fin M, g j` decomposes into `{uPair d} ⊔ {vPair d} ⊔ {1, …, r - 1}`!
    let Rem : Finset (Fin M) := Finset.univ.filter (fun j => 1 ≤ j.val ∧ j.val < r)
    let Uset : Finset (Fin M) := Finset.univ.image uPair
    let Vset : Finset (Fin M) := Finset.univ.image vPair
    have hu_inj : Function.Injective uPair := by
      intro d₁ d₂ heq
      have hval := congrArg Fin.val heq
      rcases hu_cases d₁ with ⟨h10, hu1⟩ | ⟨h1r, hu1⟩ | ⟨h1ge, h1lt, hu1⟩ <;>
        rcases hu_cases d₂ with ⟨h20, hu2⟩ | ⟨h2r, hu2⟩ | ⟨h2ge, h2lt, hu2⟩ <;>
        (rw [hu1, hu2] at hval; exact Fin.ext (by omega))
    have hv_inj : Function.Injective vPair := by
      intro d₁ d₂ heq
      have hval := congrArg Fin.val heq
      rcases hv_cases d₁ with ⟨h10, hv1⟩ | ⟨h1r, hv1⟩ | ⟨h1ge, h1lt, hv1⟩ <;>
        rcases hv_cases d₂ with ⟨h20, hv2⟩ | ⟨h2r, hv2⟩ | ⟨h2ge, h2lt, hv2⟩ <;>
        (rw [hv1, hv2] at hval; exact Fin.ext (by omega))
    have hd_UV : Disjoint Uset Vset := Finset.disjoint_left.2 fun x hxU hxV => by
      rcases Finset.mem_image.1 hxU with ⟨d₁, _, rfl⟩
      rcases Finset.mem_image.1 hxV with ⟨d₂, _, heq⟩
      have hval := congrArg Fin.val heq
      rcases hu_cases d₁ with ⟨h10, hu1⟩ | ⟨h1r, hu1⟩ | ⟨h1ge, h1lt, hu1⟩ <;>
        rcases hv_cases d₂ with ⟨h20, hv2⟩ | ⟨h2r, hv2⟩ | ⟨h2ge, h2lt, hv2⟩ <;>
        (rw [hu1, hv2] at hval; omega)
    have hd_UR : Disjoint Uset Rem := Finset.disjoint_left.2 fun x hxU hxR => by
      rcases Finset.mem_image.1 hxU with ⟨d₁, _, rfl⟩
      simp only [Rem, Finset.mem_filter] at hxR
      rcases hu_cases d₁ with ⟨h10, hu1⟩ | ⟨h1r, hu1⟩ | ⟨h1ge, h1lt, hu1⟩ <;>
        (rw [hu1] at hxR; omega)
    have hd_VR : Disjoint Vset Rem := Finset.disjoint_left.2 fun x hxV hxR => by
      rcases Finset.mem_image.1 hxV with ⟨d₁, _, rfl⟩
      simp only [Rem, Finset.mem_filter] at hxR
      rcases hv_cases d₁ with ⟨h10, hv1⟩ | ⟨h1r, hv1⟩ | ⟨h1ge, h1lt, hv1⟩ <;>
        (rw [hv1] at hxR; omega)
    have hUVR_univ : Uset ∪ Vset ∪ Rem = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [card_union_three_disjoint hd_UV hd_UR hd_VR,
        Finset.card_image_of_injective _ hu_inj,
        Finset.card_image_of_injective _ hv_inj,
        card_filter_val_Ico (by omega) (by omega),
        Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
      omega
    have hsum_g : (∑ j : Fin M, g j) =
        (∑ d : Fin r, (g (uPair d) + g (vPair d))) + ∑ j ∈ Rem, g j := by
      rw [← hUVR_univ, Finset.sum_union (Finset.disjoint_union_left.2 ⟨hd_UR, hd_VR⟩),
        Finset.sum_union hd_UV,
        Finset.sum_image (fun d₁ _ d₂ _ h => hu_inj h),
        Finset.sum_image (fun d₁ _ d₂ _ h => hv_inj h),
        ← Finset.sum_add_distrib]
    have hsum_f0 : (∑ j : Fin M, f0 j) = ∑ d : Fin r, f0 ⟨d.val, by omega⟩ := by
      let initEmb : Fin r → Fin M := fun d => ⟨d.val, by omega⟩
      let initR : Finset (Fin M) := Finset.univ.image initEmb
      have hzero_out : ∀ j ∈ (Finset.univ : Finset (Fin M)), j ∉ initR → f0 j = 0 := by
        intro j _ hj_not
        have hj_ge : r ≤ j.val := by
          by_contra hlt
          exact hj_not (Finset.mem_image.2 ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have hj_not_F0 : cycArc r hr0 j σ₂ ∉ F0M := fun h =>
          Nat.not_lt.2 hj_ge (hI0_lt j (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩))
        simp [f0, hj_not_F0]
      rw [← Finset.sum_subset (Finset.subset_univ initR) hzero_out]
      exact Finset.sum_image (f := f0) (g := initEmb)
        (fun d₁ _ d₂ _ h => Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))
    have hW_split : W σ₂ =
        (∑ d : Fin r, (g (uPair d) + g (vPair d) + f0 ⟨d.val, by omega⟩)) +
        ∑ j ∈ Rem, g j := by
      have h1 : W σ₂ = (∑ j : Fin M, g j) + (∑ j : Fin M, f0 j) := Finset.sum_add_distrib
      rw [h1, hsum_g, hsum_f0]
      have h2 : (∑ d : Fin r, (g (uPair d) + g (vPair d))) +
          (∑ d : Fin r, f0 ⟨d.val, by omega⟩) =
          ∑ d : Fin r, (g (uPair d) + g (vPair d) + f0 ⟨d.val, by omega⟩) :=
        Finset.sum_add_distrib.symm
      rw [← h2]
      ring
    have hsum1 : (∑ d : Fin r, (g (uPair d) + g (vPair d) + f0 ⟨d.val, by omega⟩)) ≤ 4 * r := by
      calc
        ∑ d : Fin r, (g (uPair d) + g (vPair d) + f0 ⟨d.val, by omega⟩)
          ≤ ∑ _d : Fin r, 4 := Finset.sum_le_sum (fun d _ => hpair_le4 d)
        _ = 4 * r := by simp [Finset.sum_const, Fintype.card_fin, Nat.mul_comm]
    have hsum2 : (∑ j ∈ Rem, g j) ≤ 2 * (r - 1) := by
      calc
        ∑ j ∈ Rem, g j ≤ ∑ _j ∈ Rem, 2 := Finset.sum_le_sum (fun j _ => hg_le2 j)
        _ = 2 * Rem.card := by simp [Finset.sum_const, Nat.mul_comm]
        _ = 2 * (r - 1) := by rw [card_filter_val_Ico (by omega) (by omega)]
    rw [hW_split]
    exact le_trans (Nat.add_le_add hsum1 hsum2) (by dsimp only [M]; omega)

/-- **`Theorem K` (`R20-2-1` / `m1-report.md` / `AS6` — Unconditional All-`r` Unshifted Bound):**
For EVERY `r ≥ 2` and EVERY (not necessarily shifted) `r`-uniform `NoThreeMatching` family `F`
on `Fin (3r + 1)`, if there exist two distinct vertices `p ≠ q` such that all `{p, q}`-avoiding
edges of `F` pairwise intersect (`ν(F_0({p, q})) ≤ 1`), then
`F.card ≤ (starTwoFamily (3 * r + 1) r).card = C(3r + 1, r) - C(3r - 1, r)`. -/
theorem theorem_K_unshifted {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (hU : IsUniform r F) (hN : NoThreeMatching F)
    (p q : Fin (3 * r + 1)) (hpq : p ≠ q)
    (hpwi : ∀ E₁ ∈ F, ∀ E₂ ∈ F, p ∉ E₁ → q ∉ E₁ → p ∉ E₂ → q ∉ E₂ → ¬ Disjoint E₁ E₂) :
    F.card ≤ (starTwoFamily (3 * r + 1) r).card := by
  rcases two_vertex_link_decomp hr F hU hN p q hpq with
    ⟨GpM, GqM, F0M, hGp_sub, hGq_sub, hF0_sub, hno3, _, hpwi_imp, hF_le⟩
  have hpwi_M := hpwi_imp hpwi
  let M := 3 * r - 1
  have hM_pos : 1 ≤ M := by omega
  have hr1 : r - 1 ≤ M := by omega
  have hr0 : r ≤ M := by omega
  let z0 : Fin M := ⟨0, hM_pos⟩
  let S_r1 : Finset (Fin M) := Finset.univ.filter (fun t => t.val < r - 1)
  let S_r0 : Finset (Fin M) := Finset.univ.filter (fun t => t.val < r)
  let c_r1 := ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter
    (fun σ => cycArc (r - 1) hr1 z0 σ = S_r1)).card
  let c_r0 := ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter
    (fun σ => cycArc r hr0 z0 σ = S_r0)).card
  let Perms : Finset (Equiv.Perm (Fin M)) := Finset.univ
  have hPerms_pos : 0 < Perms.card := Finset.card_pos.2 ⟨Equiv.refl _, Finset.mem_univ _⟩
  -- Apply `card_perm_cycArc_mem` to `H = powersetCard` to get `Perms.card = C(M, k) * c_k`!
  have htot_r1 : Perms.card = Nat.choose M (r - 1) * c_r1 := by
    have hall : Perms.filter (fun σ =>
        cycArc (r - 1) hr1 z0 σ ∈ (Finset.univ : Finset (Fin M)).powersetCard (r - 1)) = Perms :=
      Finset.filter_true_of_mem fun σ _ =>
        Finset.mem_powersetCard_univ.2 (cycArc_card hr1 z0 σ)
    have h := card_perm_cycArc_mem hM_pos hr1 z0
      ((Finset.univ : Finset (Fin M)).powersetCard (r - 1)) (Finset.Subset.refl _)
    dsimp only at h
    rw [hall, Finset.card_powersetCard, Finset.card_fin] at h
    exact h
  have htot_r0 : Perms.card = Nat.choose M r * c_r0 := by
    have hall : Perms.filter (fun σ =>
        cycArc r hr0 z0 σ ∈ (Finset.univ : Finset (Fin M)).powersetCard r) = Perms :=
      Finset.filter_true_of_mem fun σ _ =>
        Finset.mem_powersetCard_univ.2 (cycArc_card hr0 z0 σ)
    have h := card_perm_cycArc_mem hM_pos hr0 z0
      ((Finset.univ : Finset (Fin M)).powersetCard r) (Finset.Subset.refl _)
    dsimp only at h
    rw [hall, Finset.card_powersetCard, Finset.card_fin] at h
    exact h
  -- Since `C(3r - 1, r) = 2 * C(3r - 1, r - 1)`, we get `c_r1 = 2 * c_r0` and `0 < c_r0`!
  have hchoose_rel : Nat.choose M r = 2 * Nat.choose M (r - 1) :=
    choose_three_mul_sub_one (by omega)
  have hcr0_pos : 0 < c_r0 := by
    by_contra hz
    have hc0 : c_r0 = 0 := by omega
    rw [hc0, Nat.mul_zero] at htot_r0
    omega
  have hcr_rel : c_r1 = 2 * c_r0 := by
    have hB_pos : 0 < Nat.choose M (r - 1) := Nat.choose_pos hr1
    have heq : Nat.choose M (r - 1) * c_r1 = Nat.choose M (r - 1) * (2 * c_r0) := by
      calc
        Nat.choose M (r - 1) * c_r1 = Perms.card := htot_r1.symm
        _ = Nat.choose M r * c_r0 := htot_r0
        _ = 2 * Nat.choose M (r - 1) * c_r0 := by rw [hchoose_rel]
        _ = Nat.choose M (r - 1) * (2 * c_r0) := by ring
    exact Nat.eq_of_mul_eq_mul_left hB_pos heq
  -- Double-count `∑_{σ ∈ Perms} W(σ) ≤ ∑_{σ ∈ Perms} (2 * M)`!
  have hsum_Gp : ∀ j : Fin M,
      (∑ σ ∈ Perms, if cycArc (r - 1) hr1 j σ ∈ GpM then 1 else 0) = GpM.card * c_r1 := by
    intro j
    rw [Finset.sum_boole, Nat.cast_id]
    exact card_perm_cycArc_mem hM_pos hr1 j GpM hGp_sub
  have hsum_Gq : ∀ j : Fin M,
      (∑ σ ∈ Perms, if cycArc (r - 1) hr1 j σ ∈ GqM then 1 else 0) = GqM.card * c_r1 := by
    intro j
    rw [Finset.sum_boole, Nat.cast_id]
    exact card_perm_cycArc_mem hM_pos hr1 j GqM hGq_sub
  have hsum_F0 : ∀ j : Fin M,
      (∑ σ ∈ Perms, 2 * (if cycArc r hr0 j σ ∈ F0M then 1 else 0)) = 2 * (F0M.card * c_r0) := by
    intro j
    rw [← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
    congr 1
    exact card_perm_cycArc_mem hM_pos hr0 j F0M hF0_sub
  have hdouble :
      M * (GpM.card * c_r1 + GqM.card * c_r1 + 2 * (F0M.card * c_r0)) ≤
      Perms.card * (2 * M) := by
    calc
      M * (GpM.card * c_r1 + GqM.card * c_r1 + 2 * (F0M.card * c_r0))
        = ∑ j : Fin M, (GpM.card * c_r1 + GqM.card * c_r1 + 2 * (F0M.card * c_r0)) := by
          simp [Finset.sum_const, Fintype.card_fin]
      _ = ∑ j : Fin M, ∑ σ ∈ Perms,
            ((if cycArc (r - 1) hr1 j σ ∈ GpM then 1 else 0) +
             (if cycArc (r - 1) hr1 j σ ∈ GqM then 1 else 0) +
             2 * (if cycArc r hr0 j σ ∈ F0M then 1 else 0)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_Gp j, hsum_Gq j, hsum_F0 j]
      _ = ∑ σ ∈ Perms, ∑ j : Fin M,
            ((if cycArc (r - 1) hr1 j σ ∈ GpM then 1 else 0) +
             (if cycArc (r - 1) hr1 j σ ∈ GqM then 1 else 0) +
             2 * (if cycArc r hr0 j σ ∈ F0M then 1 else 0)) := Finset.sum_comm
      _ ≤ ∑ _σ ∈ Perms, (2 * M) :=
          Finset.sum_le_sum (fun σ _ => katona_circle_weight_le hr GpM GqM F0M hno3 hpwi_M σ)
      _ = Perms.card * (2 * M) := by simp [Finset.sum_const]
  -- Cancel `M * (2 * c_r0) > 0`!
  have hlink_bound : GpM.card + GqM.card + F0M.card ≤ 2 * Nat.choose M (r - 1) := by
    rw [hcr_rel, htot_r0, hchoose_rel] at hdouble
    have hpos : 0 < M * (2 * c_r0) := Nat.mul_pos hM_pos (by omega)
    apply Nat.le_of_mul_le_mul_left _ hpos
    nlinarith
  rw [starTwo_card_eq_two_vertex_decomp hr]
  dsimp only [M] at hlink_bound
  omega

/-- **`Theorem K` (`J(F) ≤ 1` Corollary):** Every `r`-uniform `NoThreeMatching` family `F` on
`Fin (3r + 1)` (`r ≥ 2`) with `jInvariant r F ≤ 1` satisfies
`F.card ≤ (starTwoFamily (3 * r + 1) r).card`. -/
theorem theorem_K_j_le_1 {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (hU : IsUniform r F) (hN : NoThreeMatching F)
    (hJ : jInvariant r F ≤ 1) :
    F.card ≤ (starTwoFamily (3 * r + 1) r).card := by
  by_cases hr2 : r = 2
  · subst hr2
    rw [starTwoFamily_card (by omega)]
    exact diagHolds_2 F hU hN
  · have h2lt : 2 < r := by omega
    have hno_avoid2 : ¬ HasDisjointAvoiders 2 F := by
      intro hav2
      dsimp only [jInvariant] at hJ
      have h2S : 2 ∈ (Finset.range r).filter (fun j => HasDisjointAvoiders j F) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 h2lt, hav2⟩
      split at hJ
      · rename_i hSne
        have hle2 : 2 ≤ ((Finset.range r).filter (fun j => HasDisjointAvoiders j F)).max' hSne :=
          Finset.le_max' _ 2 h2S
        omega
      · rename_i hnot
        exact hnot ⟨2, h2S⟩
    let p : Fin (3 * r + 1) := ⟨0, by omega⟩
    let q : Fin (3 * r + 1) := ⟨1, by omega⟩
    have hpq : p ≠ q := fun h => by
      have hval : p.val = q.val := congrArg Fin.val h
      change 0 = 1 at hval
      omega
    apply theorem_K_unshifted hr F hU hN p q hpq
    intro E₁ hE₁ E₂ hE₂ hp1 hq1 hp2 hq2 hd
    apply hno_avoid2
    refine ⟨E₁, hE₁, E₂, hE₂, hd, ?_, ?_⟩
    · intro x hx
      have hxp : x.val ≠ 0 := fun h => hp1 ((Fin.ext (show x.val = p.val from h)) ▸ hx)
      have hxq : x.val ≠ 1 := fun h => hq1 ((Fin.ext (show x.val = q.val from h)) ▸ hx)
      omega
    · intro x hx
      have hxp : x.val ≠ 0 := fun h => hp2 ((Fin.ext (show x.val = p.val from h)) ▸ hx)
      have hxq : x.val ≠ 1 := fun h => hq2 ((Fin.ext (show x.val = q.val from h)) ▸ hx)
      omega

/-- **Shadow `AS6` Theorem 2.2 — Unconditional All-`r` `J(F) ≥ r - 2` Subuniverse Slice Bound:**
For every `r ≥ 3` and every left-shifted `r`-uniform `NoThreeMatching` family `F` on `Fin (3r + 1)`
with `HasDisjointAvoiders (r - 2) F` (`J(F) ≥ r - 2`),
`2 * r * F.card ≤ (7 * r - 2) * Nat.choose (3 * r - 2) (r - 1)`. -/
theorem as6_j_ge_r_sub_2 {r : ℕ} (hr : 3 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1))))
    (hSh : IsShifted F) (hU : IsUniform r F) (hN : NoThreeMatching F)
    (hJ : HasDisjointAvoiders (r - 2) F) :
    2 * r * F.card ≤ (7 * r - 2) * Nat.choose (3 * r - 2) (r - 1) := by
  let n := 3 * r + 1
  let M := 3 * r - 2
  have hdown := (isShifted_iff_gale_downward F).1 hSh
  -- Step 1: Compress disjoint `[r - 2]`-avoiders `B, C ∈ F` onto `{r - 2, …, 3r - 3}`!
  rcases hJ with ⟨B, hBF, C, hCF, hdBC, havB, havC⟩
  have hB_card : B.card = r := hU B hBF
  have hC_card : C.card = r := hU C hCF
  let U := B ∪ C
  have hU_card : U.card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdBC, hB_card, hC_card]; omega
  let embU : Fin (2 * r) ↪o Fin n := U.orderEmbOfFin hU_card
  have hembU_ge : ∀ k : Fin (2 * r), r - 2 + k.val ≤ (embU k).val := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      have hmem : embU ⟨0, hk⟩ ∈ U := Finset.orderEmbOfFin_mem U hU_card ⟨0, hk⟩
      rcases Finset.mem_union.1 hmem with h | h
      · simpa using havB _ h
      · simpa using havC _ h
    | succ k ih =>
      have hk_lt : k < 2 * r := by omega
      have hprev : r - 2 + k ≤ (embU ⟨k, hk_lt⟩).val := ih hk_lt
      have hlt : (embU ⟨k, hk_lt⟩).val < (embU ⟨k + 1, hk⟩).val :=
        embU.strictMono (Fin.mk_lt_of_lt_val (show k < k + 1 by omega))
      change r - 2 + (k + 1) ≤ (embU ⟨k + 1, hk⟩).val
      omega
  let compEmb : Fin (2 * r) ↪ Fin n :=
    ⟨fun k => ⟨r - 2 + k.val, by have := k.isLt; omega⟩,
     fun k₁ k₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
  let KB : Finset (Fin (2 * r)) := Finset.univ.filter (fun k => embU k ∈ B)
  let KC : Finset (Fin (2 * r)) := Finset.univ.filter (fun k => embU k ∈ C)
  let B' : Finset (Fin n) := KB.map compEmb
  let C' : Finset (Fin n) := KC.map compEmb
  have hKB_map : KB.map embU.toEmbedding = B := by
    ext x
    simp only [KB, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hxB
      have hxR : x ∈ Set.range embU := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_union_left C hxB
      rcases hxR with ⟨k, rfl⟩
      exact ⟨k, hxB, rfl⟩
  have hKC_map : KC.map embU.toEmbedding = C := by
    ext x
    simp only [KC, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hxC
      have hxR : x ∈ Set.range embU := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_union_right B hxC
      rcases hxR with ⟨k, rfl⟩
      exact ⟨k, hxC, rfl⟩
  have hGale_comp : ∀ (K : Finset (Fin (2 * r))),
      GaleLe (K.map compEmb) (K.map embU.toEmbedding) := by
    intro K
    rw [galeLe_iff_prefixCount]
    refine ⟨by simp, fun m => ?_⟩
    unfold prefixCount
    rw [Finset.filter_map, Finset.card_map, Finset.filter_map, Finset.card_map]
    apply Finset.card_le_card
    intro k hk
    simp only [Finset.mem_filter, Function.comp_apply] at hk ⊢
    have hge := hembU_ge k
    have hlt : (embU k).val < m := hk.2
    refine ⟨hk.1, ?_⟩
    change r - 2 + k.val < m
    omega
  have hB'_in : B' ∈ F := hdown B' B hBF (hKB_map ▸ hGale_comp KB)
  have hC'_in : C' ∈ F := hdown C' C hCF (hKC_map ▸ hGale_comp KC)
  have hdB'C' : Disjoint B' C' := (Finset.disjoint_map compEmb).2 <|
    Finset.disjoint_left.2 fun k hkB hkC => by
      simp only [KB, KC, Finset.mem_filter] at hkB hkC
      exact Finset.disjoint_left.1 hdBC hkB.2 hkC.2
  -- Deduce `r - 1 ≤ prefixCount E M` for every `E ∈ F`!
  have hconc : ∀ E ∈ F, r - 1 ≤ prefixCount E M := by
    intro E hEF
    by_contra hlt
    have hpc_le : prefixCount E M ≤ r - 2 := by omega
    let E' : Finset (Fin n) := Finset.univ.filter
      (fun x => x.val < r - 2 ∨ (M ≤ x.val ∧ x.val < M + 2))
    have hE'_eq : E' =
        (Finset.univ.filter (fun x : Fin n => x.val < r - 2)) ∪
        (Finset.univ.filter (fun x : Fin n => M ≤ x.val ∧ x.val < M + 2)) := by
      ext x; simp [E', Finset.mem_union, Finset.mem_filter]
    have hdE' : Disjoint
        (Finset.univ.filter (fun x : Fin n => x.val < r - 2))
        (Finset.univ.filter (fun x : Fin n => M ≤ x.val ∧ x.val < M + 2)) :=
      Finset.disjoint_left.2 fun x h1 h2 => by
        simp only [Finset.mem_filter] at h1 h2; omega
    have hE'_card : E'.card = r := by
      rw [hE'_eq, Finset.card_union_of_disjoint hdE',
        card_filter_val_lt (by omega), card_filter_val_Ico (by omega) (by omega)]
      omega
    have hGale_E' : GaleLe E' E := by
      rw [galeLe_iff_prefixCount]
      refine ⟨by rw [hE'_card, hU E hEF], fun m => ?_⟩
      by_cases hm1 : m ≤ r - 2
      · have hE'_m : prefixCount E' m = m := by
          have heq : E'.filter (fun x => x.val < m) =
              (Finset.univ : Finset (Fin n)).filter (fun x => x.val < m) := by
            ext x; simp only [E', Finset.mem_filter, Finset.mem_univ, true_and]; omega
          unfold prefixCount; rw [heq, card_filter_val_lt (by omega)]
        have hE_m : prefixCount E m ≤ m := by
          calc
            prefixCount E m ≤ ((Finset.univ : Finset (Fin n)).filter (fun x => x.val < m)).card :=
              Finset.card_le_card (fun x hx => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2)
            _ = m := card_filter_val_lt (by omega)
        omega
      · by_cases hm2 : m ≤ M
        · have hE'_m : prefixCount E' m = r - 2 := by
            have heq : E'.filter (fun x => x.val < m) =
                (Finset.univ : Finset (Fin n)).filter (fun x => x.val < r - 2) := by
              ext x; simp only [E', Finset.mem_filter, Finset.mem_univ, true_and]; omega
            unfold prefixCount; rw [heq, card_filter_val_lt (by omega)]
          have hmono := prefixCount_mono E hm2
          omega
        · by_cases hm3 : m = M + 1
          · subst hm3
            have hE'_m : prefixCount E' (M + 1) = r - 1 := by
              have heq : E'.filter (fun x => x.val < M + 1) =
                  (Finset.univ.filter (fun x : Fin n => x.val < r - 2)) ∪
                  {⟨M, by omega⟩} := by
                ext x
                simp only [E', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                  Finset.mem_singleton, Fin.ext_iff]
                omega
              unfold prefixCount
              rw [heq, Finset.card_union_of_disjoint
                (Finset.disjoint_singleton_right.2 fun hx => by
                  simp only [Finset.mem_filter] at hx; omega),
                card_filter_val_lt (by omega), Finset.card_singleton]
              omega
            have hstep := prefixCount_step_bound E (show M ≤ M + 1 by omega) (by omega)
            omega
          · have hE'_m : prefixCount E' m = r := by
              have heq : E'.filter (fun x => x.val < m) = E' :=
                Finset.filter_true_of_mem fun x hx => by
                  simp only [E', Finset.mem_filter] at hx; omega
              unfold prefixCount; rw [heq, hE'_card]
            have hle_r : prefixCount E m ≤ r :=
              le_trans (prefixCount_le_card E m) (le_of_eq (hU E hEF))
            omega
    have hE'_in : E' ∈ F := hdown E' E hEF hGale_E'
    have hdE'B' : Disjoint E' B' := Finset.disjoint_left.2 fun x hxE' hxB' => by
      simp only [E', B', Finset.mem_filter, Finset.mem_map] at hxE' hxB'
      rcases hxB' with ⟨k, _, rfl⟩
      have := k.isLt
      have hck : (compEmb k).val = r - 2 + k.val := rfl
      rw [hck] at hxE'
      dsimp only [M] at hxE'
      omega
    have hdE'C' : Disjoint E' C' := Finset.disjoint_left.2 fun x hxE' hxC' => by
      simp only [E', C', Finset.mem_filter, Finset.mem_map] at hxE' hxC'
      rcases hxC' with ⟨k, _, rfl⟩
      have := k.isLt
      have hck : (compEmb k).val = r - 2 + k.val := rfl
      rw [hck] at hxE'
      dsimp only [M] at hxE'
      omega
    exact hN ⟨E', hE'_in, B', hB'_in, C', hC'_in, hdE'B', hdE'C', hdB'C'⟩
  -- Step 2: Slice `F` over `X = Fin M` (`M = 3r - 2`) and `{M, M + 1, M + 2}`!
  let embX : Fin M ↪ Fin n := ⟨fun x => ⟨x.val, by have := x.isLt; omega⟩,
    fun x₁ x₂ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
  let t₁ : Fin n := ⟨M, by omega⟩
  let t₂ : Fin n := ⟨M + 1, by omega⟩
  let t₃ : Fin n := ⟨M + 2, by omega⟩
  let F₀ : Finset (Finset (Fin M)) :=
    ((Finset.univ : Finset (Fin M)).powersetCard r).filter (fun A => A.map embX ∈ F)
  let G₁ : Finset (Finset (Fin M)) :=
    ((Finset.univ : Finset (Fin M)).powersetCard (r - 1)).filter
      (fun A => insert t₁ (A.map embX) ∈ F)
  let G₂ : Finset (Finset (Fin M)) :=
    ((Finset.univ : Finset (Fin M)).powersetCard (r - 1)).filter
      (fun A => insert t₂ (A.map embX) ∈ F)
  let G₃ : Finset (Finset (Fin M)) :=
    ((Finset.univ : Finset (Fin M)).powersetCard (r - 1)).filter
      (fun A => insert t₃ (A.map embX) ∈ F)
  have ht_not_map : ∀ (t : Fin n) (ht : M ≤ t.val) (A : Finset (Fin M)), t ∉ A.map embX := by
    intro t ht A hmem
    rcases Finset.mem_map.1 hmem with ⟨x, _, hxe⟩
    have hxlt := x.isLt
    have hval : x.val = t.val := congrArg Fin.val hxe
    omega
  -- Shiftedness gives `G₃ ⊆ G₂ ⊆ G₁`!
  have hG32 : G₃ ⊆ G₂ := by
    intro A hA
    simp only [G₃, G₂, Finset.mem_filter] at hA ⊢
    refine ⟨hA.1, ?_⟩
    have ht23 : t₂ ≠ t₃ := fun h => by
      have := congrArg Fin.val h; dsimp [t₂, t₃] at this; omega
    have hsh := (isShifted_iff_mem_shiftSet F).1 hSh
      (insert t₃ (A.map embX)) hA.2 t₂ t₃ (by dsimp [t₂, t₃]; omega)
      (Finset.mem_insert_self _ _)
      (by simp [ht23, ht_not_map t₂ (by dsimp [t₂]; omega) A])
    rwa [Finset.erase_insert (ht_not_map t₃ (by dsimp [t₃]; omega) A)] at hsh
  have hG21 : G₂ ⊆ G₁ := by
    intro A hA
    simp only [G₂, G₁, Finset.mem_filter] at hA ⊢
    refine ⟨hA.1, ?_⟩
    have ht12 : t₁ ≠ t₂ := fun h => by
      have := congrArg Fin.val h; dsimp [t₁, t₂] at this; omega
    have hsh := (isShifted_iff_mem_shiftSet F).1 hSh
      (insert t₂ (A.map embX)) hA.2 t₁ t₂ (by dsimp [t₁, t₂]; omega)
      (Finset.mem_insert_self _ _)
      (by simp [ht12, ht_not_map t₁ le_rfl A])
    rwa [Finset.erase_insert (ht_not_map t₂ (by dsimp [t₂]; omega) A)] at hsh
  -- Partition `F` into `F₀ ⊔ (t₁ ∨ G₁) ⊔ (t₂ ∨ G₂) ⊔ (t₃ ∨ G₃)` using `hconc`!
  have hF_decomp : F.card = F₀.card + G₁.card + G₂.card + G₃.card := by
    let mapXEmb : Finset (Fin M) ↪ Finset (Fin n) :=
      ⟨fun A => A.map embX, fun A₁ A₂ h => by
        ext x; simpa [Finset.mem_map] using Finset.ext_iff.1 h (embX x)⟩
    let insXEmb (t : Fin n) (ht : M ≤ t.val) : Finset (Fin M) ↪ Finset (Fin n) :=
      ⟨fun A => insert t (A.map embX), fun A₁ A₂ h => by
        dsimp only at h
        have hm : A₁.map embX = A₂.map embX := by
          rw [← Finset.erase_insert (ht_not_map t ht A₁), h,
            Finset.erase_insert (ht_not_map t ht A₂)]
        ext x; simpa [Finset.mem_map] using Finset.ext_iff.1 hm (embX x)⟩
    let S₀ := F₀.map mapXEmb
    let S₁ := G₁.map (insXEmb t₁ le_rfl)
    let S₂ := G₂.map (insXEmb t₂ (by dsimp [t₂]; omega))
    let S₃ := G₃.map (insXEmb t₃ (by dsimp [t₃]; omega))
    let U4 := S₀ ∪ S₁ ∪ S₂ ∪ S₃
    have hF_eq_U4 : F = U4 := by
      ext E
      simp only [U4, S₀, S₁, S₂, S₃, F₀, G₁, G₂, G₃, mapXEmb, insXEmb,
        Finset.mem_union, Finset.mem_map, Finset.mem_filter,
        Finset.mem_powersetCard_univ]
      constructor
      · intro hEF
        have hpc := hconc E hEF
        have hEcard := hU E hEF
        let A : Finset (Fin M) := Finset.univ.filter (fun x => embX x ∈ E)
        have hA_map : A.map embX = E.filter (fun y => y.val < M) := by
          ext y
          simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hxE, rfl⟩; exact ⟨hxE, x.isLt⟩
          · rintro ⟨hyE, hylt⟩; exact ⟨⟨y.val, hylt⟩, hyE, Fin.ext rfl⟩
        have hA_card : A.card = prefixCount E M := by
          rw [← Finset.card_map embX, hA_map]; rfl
        have htail_sub : E.filter (fun y => ¬ y.val < M) ⊆ {t₁, t₂, t₃} := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
            t₁, t₂, t₃] at hy ⊢
          have := y.isLt
          omega
        have hpartE := Finset.card_filter_add_card_filter_not (s := E) (p := fun y => y.val < M)
        change prefixCount E M + (E.filter (fun y => ¬ y.val < M)).card = E.card at hpartE
        have hcases : (E.filter (fun y => ¬ y.val < M)).card = 0 ∨
            (E.filter (fun y => ¬ y.val < M)).card = 1 := by omega
        rcases hcases with h0 | h1
        · have hempty := Finset.card_eq_zero.1 h0
          have hE_eq : A.map embX = E := by
            rw [hA_map]
            ext y
            simp only [Finset.mem_filter]
            refine ⟨fun h => h.1, fun hyE => ⟨hyE, ?_⟩⟩
            by_contra hge
            have : y ∈ E.filter (fun z => ¬ z.val < M) := Finset.mem_filter.2 ⟨hyE, hge⟩
            rw [hempty] at this; cases this
          exact Or.inl (Or.inl (Or.inl ⟨A, ⟨by omega, hE_eq.symm ▸ hEF⟩, hE_eq⟩))
        · rcases Finset.card_eq_one.1 h1 with ⟨t, ht_eq⟩
          have ht_in3 : t ∈ ({t₁, t₂, t₃} : Finset (Fin n)) :=
            htail_sub (ht_eq ▸ Finset.mem_singleton_self t)
          have hE_eq : insert t (A.map embX) = E := by
            rw [hA_map]
            ext y
            simp only [Finset.mem_insert, Finset.mem_filter]
            constructor
            · rintro (rfl | ⟨hyE, _⟩)
              · exact (Finset.mem_filter.1 (ht_eq ▸ Finset.mem_singleton_self y)).1
              · exact hyE
            · intro hyE
              by_cases hlt : y.val < M
              · exact Or.inr ⟨hyE, hlt⟩
              · have hy_s : y ∈ ({t} : Finset (Fin n)) := ht_eq ▸ Finset.mem_filter.2 ⟨hyE, hlt⟩
                exact Or.inl (Finset.mem_singleton.1 hy_s)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in3
          rcases ht_in3 with rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inr ⟨A, ⟨by omega, hE_eq.symm ▸ hEF⟩, hE_eq⟩))
          · exact Or.inl (Or.inr ⟨A, ⟨by omega, hE_eq.symm ▸ hEF⟩, hE_eq⟩)
          · exact Or.inr ⟨A, ⟨by omega, hE_eq.symm ▸ hEF⟩, hE_eq⟩
      · rintro (((⟨A, ⟨_, h⟩, rfl⟩ | ⟨A, ⟨_, h⟩, rfl⟩) | ⟨A, ⟨_, h⟩, rfl⟩) | ⟨A, ⟨_, h⟩, rfl⟩) <;>
          exact h
    -- Pairwise disjointness of the 4 mapped slices (by which of `t₁, t₂, t₃` belongs to `E`)
    have hd_all : U4.card = F₀.card + G₁.card + G₂.card + G₃.card := by
      have hd01 : Disjoint S₀ S₁ := Finset.disjoint_left.2 fun E h0 h1 => by
        rcases Finset.mem_map.1 h0 with ⟨A₀, _, rfl⟩
        rcases Finset.mem_map.1 h1 with ⟨A₁, _, heq⟩
        have heq' : insert t₁ (A₁.map embX) = A₀.map embX := heq
        exact ht_not_map t₁ le_rfl A₀ (heq' ▸ Finset.mem_insert_self _ _)
      have hd02 : Disjoint S₀ S₂ := Finset.disjoint_left.2 fun E h0 h2 => by
        rcases Finset.mem_map.1 h0 with ⟨A₀, _, rfl⟩
        rcases Finset.mem_map.1 h2 with ⟨A₂, _, heq⟩
        have heq' : insert t₂ (A₂.map embX) = A₀.map embX := heq
        exact ht_not_map t₂ (by dsimp [t₂]; omega) A₀ (heq' ▸ Finset.mem_insert_self _ _)
      have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun E h1 h2 => by
        rcases Finset.mem_map.1 h1 with ⟨A₁, _, rfl⟩
        rcases Finset.mem_map.1 h2 with ⟨A₂, _, heq⟩
        have heq' : insert t₂ (A₂.map embX) = insert t₁ (A₁.map embX) := heq
        have ht1_in : t₁ ∈ insert t₂ (A₂.map embX) := heq' ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.1 ht1_in with h12eq | hmap
        · have := congrArg Fin.val h12eq; dsimp [t₁, t₂] at this; omega
        · exact ht_not_map t₁ le_rfl A₂ hmap
      have hd_3 : Disjoint (S₀ ∪ S₁ ∪ S₂) S₃ := Finset.disjoint_left.2 fun E h012 h3 => by
        rcases Finset.mem_map.1 h3 with ⟨A₃, _, rfl⟩
        have ht3_in : t₃ ∈ insert t₃ (A₃.map embX) := Finset.mem_insert_self _ _
        simp only [Finset.mem_union] at h012
        rcases h012 with (h0 | h1) | h2
        · rcases Finset.mem_map.1 h0 with ⟨A₀, _, heq⟩
          have heq' : A₀.map embX = insert t₃ (A₃.map embX) := heq
          exact ht_not_map t₃ (by dsimp [t₃]; omega) A₀ (heq'.symm ▸ ht3_in)
        · rcases Finset.mem_map.1 h1 with ⟨A₁, _, heq⟩
          have heq' : insert t₁ (A₁.map embX) = insert t₃ (A₃.map embX) := heq
          rcases Finset.mem_insert.1 (heq'.symm ▸ ht3_in) with heq13 | hmap
          · have := congrArg Fin.val heq13; dsimp [t₁, t₃] at this; omega
          · exact ht_not_map t₃ (by dsimp [t₃]; omega) A₁ hmap
        · rcases Finset.mem_map.1 h2 with ⟨A₂, _, heq⟩
          have heq' : insert t₂ (A₂.map embX) = insert t₃ (A₃.map embX) := heq
          rcases Finset.mem_insert.1 (heq'.symm ▸ ht3_in) with heq23 | hmap
          · have := congrArg Fin.val heq23; dsimp [t₂, t₃] at this; omega
          · exact ht_not_map t₃ (by dsimp [t₃]; omega) A₂ hmap
      change (S₀ ∪ S₁ ∪ S₂ ∪ S₃).card = _
      rw [Finset.card_union_of_disjoint hd_3, card_union_three_disjoint hd01 hd02 hd12,
        Finset.card_map, Finset.card_map, Finset.card_map, Finset.card_map]
    rw [hF_eq_U4, hd_all]
  -- Step 3: Double-count ordered disjoint pairs `(B₁, B₂)` of `(r - 1)`-sets in `Fin M`!
  let UX := (Finset.univ : Finset (Fin M)).powersetCard (r - 1)
  let Pairs := (UX ×ˢ UX).filter (fun ab => Disjoint ab.1 ab.2)
  let complX (ab : Finset (Fin M) × Finset (Fin M)) : Finset (Fin M) :=
    Finset.univ \ (ab.1 ∪ ab.2)
  have hPairs_card : Pairs.card = Nat.choose M (r - 1) * Nat.choose (2 * r - 1) (r - 1) := by
    have hbij : Pairs = UX.biUnion (fun A =>
        (((Finset.univ : Finset (Fin M)) \ A).powersetCard (r - 1)).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨A, B⟩
      simp only [Pairs, UX, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_powersetCard, Finset.subset_sdiff, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨hcA, hcB⟩, hd⟩; exact ⟨A, hcA, B, ⟨hd.symm, hcB⟩, rfl⟩
      · rintro ⟨A', hcA, B', ⟨hd, hcB⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨hcA, hcB⟩, hd.symm⟩
    have hdisj : (UX : Set (Finset (Fin M))).PairwiseDisjoint (fun A =>
        (((Finset.univ : Finset (Fin M)) \ A).powersetCard (r - 1)).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro A₁ _ A₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_map.1 hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.1 hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    rw [hbij, Finset.card_biUnion hdisj]
    have hconst : ∀ A ∈ UX,
        ((((Finset.univ : Finset (Fin M)) \ A).powersetCard (r - 1)).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩).card =
        Nat.choose (2 * r - 1) (r - 1) := by
      intro A hA
      have hcA : A.card = r - 1 := (Finset.mem_powersetCard.1 hA).2
      have hsdiff : ((Finset.univ : Finset (Fin M)) \ A).card = 2 * r - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
          hcA]; omega
      rw [Finset.card_map, Finset.card_powersetCard, hsdiff]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let P₁ := Pairs.filter (fun ab => ab.1 ∈ G₁)
  let P₂ := Pairs.filter (fun ab => ab.2 ∈ G₂)
  let P₃ := Pairs.filter (fun ab => complX ab ∈ F₀)
  have hP₁_card : P₁.card = G₁.card * Nat.choose (2 * r - 1) (r - 1) := by
    have hbij : P₁ = G₁.biUnion (fun A =>
        (((Finset.univ : Finset (Fin M)) \ A).powersetCard (r - 1)).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨A, B⟩
      simp only [P₁, Pairs, UX, G₁, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_powersetCard, Finset.subset_sdiff, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨⟨hcA, hcB⟩, hd⟩, _, hAG1⟩; exact ⟨A, ⟨hcA, hAG1⟩, B, ⟨hd.symm, hcB⟩, rfl⟩
      · rintro ⟨A', ⟨hcA, hAG1⟩, B', ⟨hd, hcB⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hcA, hcB⟩, hd.symm⟩, hcA, hAG1⟩
    have hdisj : (G₁ : Set (Finset (Fin M))).PairwiseDisjoint (fun A =>
        (((Finset.univ : Finset (Fin M)) \ A).powersetCard (r - 1)).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro A₁ _ A₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_map.1 hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.1 hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    rw [hbij, Finset.card_biUnion hdisj]
    have hconst : ∀ A ∈ G₁,
        ((((Finset.univ : Finset (Fin M)) \ A).powersetCard (r - 1)).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩).card =
        Nat.choose (2 * r - 1) (r - 1) := by
      intro A hA
      have hcA : A.card = r - 1 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hA).1).2
      have hsdiff : ((Finset.univ : Finset (Fin M)) \ A).card = 2 * r - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
          hcA]; omega
      rw [Finset.card_map, Finset.card_powersetCard, hsdiff]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hP₂_card : P₂.card = G₂.card * Nat.choose (2 * r - 1) (r - 1) := by
    let P₂' := Pairs.filter (fun ab => ab.1 ∈ G₂)
    have hswap : P₂.card = P₂'.card := by
      apply Finset.card_bij (fun ab _ => (ab.2, ab.1))
      · rintro ⟨A, B⟩ hab
        simp only [P₂, P₂', Pairs, Finset.mem_filter, Finset.mem_product] at hab ⊢
        exact ⟨⟨⟨hab.1.1.2, hab.1.1.1⟩, hab.1.2.symm⟩, hab.2⟩
      · rintro ⟨A₁, B₁⟩ _ ⟨A₂, B₂⟩ _ h; cases h; rfl
      · rintro ⟨A, B⟩ hab
        refine ⟨(B, A), ?_, rfl⟩
        simp only [P₂, P₂', Pairs, Finset.mem_filter, Finset.mem_product] at hab ⊢
        exact ⟨⟨⟨hab.1.1.2, hab.1.1.1⟩, hab.1.2.symm⟩, hab.2⟩
    rw [hswap]
    have hbij : P₂' = G₂.biUnion (fun A =>
        (((Finset.univ : Finset (Fin M)) \ A).powersetCard (r - 1)).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨A, B⟩
      simp only [P₂', Pairs, UX, G₂, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_powersetCard, Finset.subset_sdiff, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨⟨hcA, hcB⟩, hd⟩, _, hAG2⟩; exact ⟨A, ⟨hcA, hAG2⟩, B, ⟨hd.symm, hcB⟩, rfl⟩
      · rintro ⟨A', ⟨hcA, hAG2⟩, B', ⟨hd, hcB⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hcA, hcB⟩, hd.symm⟩, hcA, hAG2⟩
    have hdisj : (G₂ : Set (Finset (Fin M))).PairwiseDisjoint (fun A =>
        (((Finset.univ : Finset (Fin M)) \ A).powersetCard (r - 1)).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro A₁ _ A₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_map.1 hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.1 hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    rw [hbij, Finset.card_biUnion hdisj]
    have hconst : ∀ A ∈ G₂,
        ((((Finset.univ : Finset (Fin M)) \ A).powersetCard (r - 1)).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩).card =
        Nat.choose (2 * r - 1) (r - 1) := by
      intro A hA
      have hcA : A.card = r - 1 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hA).1).2
      have hsdiff : ((Finset.univ : Finset (Fin M)) \ A).card = 2 * r - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
          hcA]; omega
      rw [Finset.card_map, Finset.card_powersetCard, hsdiff]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hP₃_card : P₃.card = F₀.card * Nat.choose (2 * r - 2) (r - 1) := by
    have hbij : P₃ = F₀.biUnion (fun E =>
        (((Finset.univ : Finset (Fin M)) \ E).powersetCard (r - 1)).map
          ⟨fun A => (A, ((Finset.univ : Finset (Fin M)) \ E) \ A),
           fun A₁ A₂ h => (Prod.mk.inj h).1⟩) := by
      ext ⟨A, B⟩
      simp only [P₃, Pairs, UX, complX, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨⟨hcA, hcB⟩, hd⟩, hCF0⟩
        let E := (Finset.univ : Finset (Fin M)) \ (A ∪ B)
        have hAE : A ⊆ (Finset.univ : Finset (Fin M)) \ E := by
          intro x hxA
          simp only [E, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_not]
          exact Or.inl hxA
        have hBE : ((Finset.univ : Finset (Fin M)) \ E) \ A = B := by
          ext x
          simp only [E, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨hnot, hxnotA⟩
            by_contra hxnotB
            exact hnot (by rintro (hA | hB); exact hxnotA hA; exact hxnotB hB)
          · intro hxB
            exact ⟨fun h => h (Or.inr hxB), Finset.disjoint_right.1 hd hxB⟩
        exact ⟨E, hCF0, A, ⟨hAE, hcA⟩, Prod.ext rfl hBE⟩
      · rintro ⟨E, hEF0, A', ⟨hA'E, hcA'⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hcE : E.card = r := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hEF0).1).2
        have hsdiffE : ((Finset.univ : Finset (Fin M)) \ E).card = 2 * r - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ, Fintype.card_fin,
            hcE]; omega
        have hcB : (((Finset.univ : Finset (Fin M)) \ E) \ A').card = r - 1 := by
          rw [Finset.card_sdiff_of_subset hA'E, hsdiffE, hcA']; omega
        have hdAB : Disjoint A' (((Finset.univ : Finset (Fin M)) \ E) \ A') :=
          Finset.disjoint_sdiff
        have hcompl_eq : (Finset.univ : Finset (Fin M)) \
            (A' ∪ (((Finset.univ : Finset (Fin M)) \ E) \ A')) = E := by
          rw [Finset.union_sdiff_of_subset hA'E]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          tauto
        exact ⟨⟨⟨hcA', hcB⟩, hdAB⟩, hcompl_eq.symm ▸ hEF0⟩
    have hdisj : (F₀ : Set (Finset (Fin M))).PairwiseDisjoint (fun E =>
        (((Finset.univ : Finset (Fin M)) \ E).powersetCard (r - 1)).map
          ⟨fun A => (A, ((Finset.univ : Finset (Fin M)) \ E) \ A),
           fun A₁ A₂ h => (Prod.mk.inj h).1⟩) := by
      intro E₁ _ E₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_map.1 hp1 with ⟨A₁, hA₁_mem, rfl⟩
      rcases Finset.mem_map.1 hp2 with ⟨A₂, hA₂_mem, heq⟩
      have hA₁ := (Finset.mem_powersetCard.1 hA₁_mem).1
      have hA₂ := (Finset.mem_powersetCard.1 hA₂_mem).1
      rcases Prod.mk.inj heq with ⟨hAeq, hBeq⟩
      rw [hAeq] at hBeq hA₂
      have hu_eq : A₁ ∪ (((Finset.univ : Finset (Fin M)) \ E₁) \ A₁) =
          A₁ ∪ (((Finset.univ : Finset (Fin M)) \ E₂) \ A₁) := by rw [← hBeq]
      rw [Finset.union_sdiff_of_subset hA₁, Finset.union_sdiff_of_subset hA₂] at hu_eq
      apply hne
      ext x
      have := Finset.ext_iff.1 hu_eq x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
      tauto
    rw [hbij, Finset.card_biUnion hdisj]
    have hconst : ∀ E ∈ F₀,
        ((((Finset.univ : Finset (Fin M)) \ E).powersetCard (r - 1)).map
          ⟨fun A => (A, ((Finset.univ : Finset (Fin M)) \ E) \ A),
           fun A₁ A₂ h => (Prod.mk.inj h).1⟩).card =
        Nat.choose (2 * r - 2) (r - 1) := by
      intro E hE
      have hcE : E.card = r := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hE).1).2
      have hsdiff : ((Finset.univ : Finset (Fin M)) \ E).card = 2 * r - 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ, Fintype.card_fin,
          hcE]; omega
      rw [Finset.card_map, Finset.card_powersetCard, hsdiff]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  -- Pointwise at most 2 of `ab.1 ∈ G₁`, `ab.2 ∈ G₂`, `complX ab ∈ F₀` can hold!
  have hP_sum_le : P₁.card + P₂.card + P₃.card ≤ 2 * Pairs.card := by
    have hsum_eq : P₁.card + P₂.card + P₃.card =
        ∑ ab ∈ Pairs, ((if ab.1 ∈ G₁ then 1 else 0) + (if ab.2 ∈ G₂ then 1 else 0) +
          (if complX ab ∈ F₀ then 1 else 0)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, P₁, P₂, P₃]
    rw [hsum_eq]
    calc
      ∑ ab ∈ Pairs, ((if ab.1 ∈ G₁ then 1 else 0) + (if ab.2 ∈ G₂ then 1 else 0) +
          (if complX ab ∈ F₀ then 1 else 0))
        ≤ ∑ _ab ∈ Pairs, 2 := by
          apply Finset.sum_le_sum
          intro ⟨A, B⟩ hab
          by_cases h1 : A ∈ G₁ <;> by_cases h2 : B ∈ G₂ <;> by_cases h3 : complX (A, B) ∈ F₀
          · exfalso
            have hdAB : Disjoint A B := (Finset.mem_filter.1 hab).2
            have hdCA : Disjoint (complX (A, B)) A :=
              Finset.disjoint_left.2 fun x hxC hxA =>
                (Finset.mem_sdiff.1 hxC).2 (Finset.mem_union_left B hxA)
            have hdCB : Disjoint (complX (A, B)) B :=
              Finset.disjoint_left.2 fun x hxC hxB =>
                (Finset.mem_sdiff.1 hxC).2 (Finset.mem_union_right A hxB)
            have hd1 : Disjoint ((complX (A, B)).map embX) (insert t₁ (A.map embX)) :=
              Finset.disjoint_insert_right.2
                ⟨ht_not_map t₁ le_rfl _, (Finset.disjoint_map embX).2 hdCA⟩
            have hd2 : Disjoint ((complX (A, B)).map embX) (insert t₂ (B.map embX)) :=
              Finset.disjoint_insert_right.2
                ⟨ht_not_map t₂ (by dsimp [t₂]; omega) _, (Finset.disjoint_map embX).2 hdCB⟩
            have hd3 : Disjoint (insert t₁ (A.map embX)) (insert t₂ (B.map embX)) := by
              rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
              have ht12 : t₁ ≠ t₂ := fun h => by
                have := congrArg Fin.val h; dsimp [t₁, t₂] at this; omega
              exact ⟨by simp [ht12, ht_not_map t₁ le_rfl B],
                ht_not_map t₂ (by dsimp [t₂]; omega) A,
                (Finset.disjoint_map embX).2 hdAB⟩
            exact hN ⟨_, (Finset.mem_filter.1 h3).2, _, (Finset.mem_filter.1 h1).2,
              _, (Finset.mem_filter.1 h2).2, hd1, hd2, hd3⟩
          all_goals simp [h1, h2, h3]
      _ = 2 * Pairs.card := by simp [Finset.sum_const, Nat.mul_comm]
  -- Step 4: Deduce `2 * r * F.card ≤ (7 * r - 2) * C(3r - 2, r - 1)` on pure `ℕ` variables!
  have hsub : F₀.card ≤ Nat.choose M r := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun A => A.map embX ∈ F)
        ((Finset.univ : Finset (Fin M)).powersetCard r))
    simpa [F₀, Finset.card_powersetCard] using h
  have hG32_le : G₃.card ≤ G₂.card := Finset.card_le_card hG32
  have hG21_le : G₂.card ≤ G₁.card := Finset.card_le_card hG21
  have hP_ineq :
      G₁.card * Nat.choose (2 * r - 1) (r - 1) +
        G₂.card * Nat.choose (2 * r - 1) (r - 1) +
        F₀.card * Nat.choose (2 * r - 2) (r - 1) ≤
      2 * (Nat.choose M (r - 1) * Nat.choose (2 * r - 1) (r - 1)) := by
    rw [← hP₁_card, ← hP₂_card, ← hP₃_card, ← hPairs_card]
    exact hP_sum_le
  have h_arith : ∀ (r0 fc c0 g1 g2 g3 bm : ℕ),
      3 ≤ r0 →
      bm = Nat.choose (3 * r0 - 2) (r0 - 1) →
      fc = c0 + g1 + g2 + g3 →
      g3 ≤ g2 →
      g2 ≤ g1 →
      c0 ≤ Nat.choose (3 * r0 - 2) r0 →
      g1 * Nat.choose (2 * r0 - 1) (r0 - 1) +
        g2 * Nat.choose (2 * r0 - 1) (r0 - 1) +
        c0 * Nat.choose (2 * r0 - 2) (r0 - 1) ≤
        2 * (bm * Nat.choose (2 * r0 - 1) (r0 - 1)) →
      2 * r0 * fc ≤ (7 * r0 - 2) * bm := by
    clear * -
    intro r0 fc c0 g1 g2 g3 bm hr0 hbm hfc hg32 hg21 hc0 hp
    let C1 := Nat.choose (2 * r0 - 1) (r0 - 1)
    let C2 := Nat.choose (2 * r0 - 2) (r0 - 1)
    have hC1_pos : 0 < C1 := Nat.choose_pos (by omega)
    have hch_rel : C2 * (2 * r0 - 1) = C1 * r0 := by
      have h := Nat.choose_mul_succ_eq (2 * r0 - 2) (r0 - 1)
      have h1 : 2 * r0 - 2 + 1 = 2 * r0 - 1 := by omega
      have h2 : 2 * r0 - 1 - (r0 - 1) = r0 := by omega
      rw [h1, h2] at h
      exact h
    have hcut1 : r0 * c0 + (2 * r0 - 1) * (g1 + g2) ≤ 2 * (2 * r0 - 1) * bm := by
      apply Nat.le_of_mul_le_mul_right _ hC1_pos
      change g1 * C1 + g2 * C1 + c0 * C2 ≤ 2 * (bm * C1) at hp
      have hp_scaled := Nat.mul_le_mul_left (2 * r0 - 1) hp
      calc
        (r0 * c0 + (2 * r0 - 1) * (g1 + g2)) * C1
          = c0 * (C1 * r0) + (2 * r0 - 1) * (g1 * C1 + g2 * C1) := by ring
        _ = c0 * (C2 * (2 * r0 - 1)) + (2 * r0 - 1) * (g1 * C1 + g2 * C1) := by rw [← hch_rel]
        _ = (2 * r0 - 1) * (g1 * C1 + g2 * C1 + c0 * C2) := by ring
        _ ≤ (2 * r0 - 1) * (2 * (bm * C1)) := hp_scaled
        _ = 2 * (2 * r0 - 1) * bm * C1 := by ring
    have hF0_le : r0 * c0 ≤ (2 * r0 - 1) * bm := by
      have hch_M : Nat.choose (3 * r0 - 2) r0 * r0 = bm * (2 * r0 - 1) := by
        have h := Nat.choose_succ_right_eq (3 * r0 - 2) (r0 - 1)
        have h1 : r0 - 1 + 1 = r0 := by omega
        have h2 : 3 * r0 - 2 - (r0 - 1) = 2 * r0 - 1 := by omega
        rw [h1, h2, ← hbm] at h
        exact h
      calc
        r0 * c0 = c0 * r0 := by ring
        _ ≤ Nat.choose (3 * r0 - 2) r0 * r0 := Nat.mul_le_mul_right r0 hc0
        _ = bm * (2 * r0 - 1) := hch_M
        _ = (2 * r0 - 1) * bm := by ring
    have h23 : 2 * (g1 + g2 + g3) ≤ 3 * (g1 + g2) := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * r0 - 1 by omega)
    rw [hfc]
    clear hbm hc0 hp hch_rel hC1_pos C1 C2
    rcases Nat.exists_eq_add_of_le hr0 with ⟨d, rfl⟩
    have hc1 : 2 * (3 + d) - 1 = 2 * d + 5 := by omega
    have hc2 : 7 * (3 + d) - 2 = 7 * d + 19 := by omega
    rw [hc1] at hF0_le hcut1 ⊢
    rw [hc2]
    calc
      (2 * d + 5) * (2 * (3 + d) * (c0 + g1 + g2 + g3))
        = (2 * d + 5) * 2 * (3 + d) * c0 +
          (3 + d) * (2 * d + 5) * (2 * (g1 + g2 + g3)) := by ring
      _ ≤ (2 * d + 5) * 2 * (3 + d) * c0 +
          (3 + d) * (2 * d + 5) * (3 * (g1 + g2)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ h23) _
      _ = (d + 1) * ((3 + d) * c0) +
          3 * (3 + d) * ((3 + d) * c0 + (2 * d + 5) * (g1 + g2)) := by ring
      _ ≤ (d + 1) * ((2 * d + 5) * bm) +
          3 * (3 + d) * (2 * (2 * d + 5) * bm) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hF0_le) (Nat.mul_le_mul_left _ hcut1)
      _ = (2 * d + 5) * ((7 * d + 19) * bm) := by ring
  exact h_arith r F.card F₀.card G₁.card G₂.card G₃.card (Nat.choose M (r - 1))
    hr rfl hF_decomp hG32_le hG21_le hsub hP_ineq

/-- **Shadow `AS6` Theorem 2.2 (Corollary) — Unconditional Proof of `D(r)` Inside `J(F) ≥ r - 2`
for ALL `r ≥ 5`:**
Every left-shifted `r`-uniform `NoThreeMatching` family `F` on `Fin (3r + 1)` (`r ≥ 5`) with
`HasDisjointAvoiders (r - 2) F` satisfies `F.card < (starTwoFamily (3 * r + 1) r).card`. -/
theorem as6_j_ge_r_sub_2_lt_starTwo {r : ℕ} (hr : 5 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1))))
    (hSh : IsShifted F) (hU : IsUniform r F) (hN : NoThreeMatching F)
    (hJ : HasDisjointAvoiders (r - 2) F) :
    F.card < (starTwoFamily (3 * r + 1) r).card := by
  have hslice := as6_j_ge_r_sub_2 (by omega) F hSh hU hN hJ
  let B := Nat.choose (3 * r - 2) (r - 1)
  let B' := Nat.choose (3 * r - 1) (r - 1)
  have hB_pos : 0 < B := Nat.choose_pos (by omega)
  -- Express `(2r + 1) * (2r * |A_1(3r + 1, r)|)` in terms of `B = C(3r - 2, r - 1)`:
  -- `2r * B' = (3r - 1) * B` and `(2r + 1) * |A_1| = (5r + 1) * B'`, giving `(5r + 1) * (3r - 1) * B`!
  have hBB' : 2 * r * B' = (3 * r - 1) * B := by
    have h := Nat.choose_mul_succ_eq (3 * r - 2) (r - 1)
    have h1 : 3 * r - 2 + 1 = 3 * r - 1 := by omega
    rw [h1] at h
    have h2 : 3 * r - 1 - (r - 1) = 2 * r := by omega
    rw [h2] at h
    dsimp only [B, B']
    linarith
  have hA1_rel : (2 * r + 1) * (starTwoFamily (3 * r + 1) r).card = (5 * r + 1) * B' := by
    rw [starTwoFamily_card (by omega)]
    have hs : 3 * r + 1 - 2 = 3 * r - 1 := by omega
    rw [hs]
    have hc1 : Nat.choose (3 * r) r = 3 * B' := by
      have h := Nat.choose_mul_right (m := 3) (n := r) (by omega)
      simpa [B'] using h
    have hc2 := Nat.choose_mul_succ_eq (3 * r) r
    have hs2 : 3 * r + 1 - r = 2 * r + 1 := by omega
    rw [hs2, hc1] at hc2
    have hc3 : Nat.choose (3 * r - 1) r = 2 * B' := choose_three_mul_sub_one (by omega)
    have hle_ch : Nat.choose (3 * r - 1) r ≤ Nat.choose (3 * r + 1) r :=
      Nat.choose_le_choose r (by omega)
    zify [hle_ch] at hc2 hc3 ⊢
    nlinarith
  have hA1_B : (2 * r + 1) * (2 * r * (starTwoFamily (3 * r + 1) r).card) =
      (5 * r + 1) * (3 * r - 1) * B := by
    calc
      (2 * r + 1) * (2 * r * (starTwoFamily (3 * r + 1) r).card)
        = 2 * r * ((2 * r + 1) * (starTwoFamily (3 * r + 1) r).card) := by ring
      _ = 2 * r * ((5 * r + 1) * B') := by rw [hA1_rel]
      _ = (5 * r + 1) * (2 * r * B') := by ring
      _ = (5 * r + 1) * ((3 * r - 1) * B) := by rw [hBB']
      _ = (5 * r + 1) * (3 * r - 1) * B := by ring
  -- Compare `(2r + 1) * (7r - 2) = 14r² + 3r - 2` vs `(5r + 1) * (3r - 1) = 15r² - 2r - 1`:
  -- difference is `r² - 5r + 1 ≥ 1` for `r ≥ 5`!
  have hpoly_lt : (2 * r + 1) * (7 * r - 2) < (5 * r + 1) * (3 * r - 1) := by
    have hrd : ∃ d, r = d + 5 := ⟨r - 5, by omega⟩
    rcases hrd with ⟨d, rfl⟩
    have h1 : 7 * (d + 5) - 2 = 7 * d + 33 := by omega
    have h2 : 3 * (d + 5) - 1 = 3 * d + 14 := by omega
    rw [h1, h2]
    nlinarith
  have hmul_lt : (2 * r + 1) * (2 * r * F.card) <
      (2 * r + 1) * (2 * r * (starTwoFamily (3 * r + 1) r).card) := by
    calc
      (2 * r + 1) * (2 * r * F.card) ≤ (2 * r + 1) * ((7 * r - 2) * B) :=
        Nat.mul_le_mul_left _ hslice
      _ = (2 * r + 1) * (7 * r - 2) * B := by ring
      _ < (5 * r + 1) * (3 * r - 1) * B := Nat.mul_lt_mul_of_pos_right hpoly_lt hB_pos
      _ = (2 * r + 1) * (2 * r * (starTwoFamily (3 * r + 1) r).card) := hA1_B.symm
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hmul_lt)

end ErdosMatching5
