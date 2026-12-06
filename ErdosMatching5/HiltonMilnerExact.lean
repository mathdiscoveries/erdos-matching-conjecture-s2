/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosMatching5.UnshiftedUniqueness
public import ErdosMatching5.AllRAndRefutation

import Mathlib.Tactic

/-!
# Exact Bollobás–Daykin–Erdős / Frankl–Kupavskii Hilton–Milner Family `H^(r)(n, 2)`

Formalizes the classical `s = 2` Hilton–Milner matching family `H^(r)(n, 2)` (Bollobás, Daykin &
Erdős 1976, pp. 25–26; Frankl & Kupavskii 2019, Eq. (9)):

1. **Exact Construction & Properties (`hiltonMilnerTwo`):**
   For distinct `p, q : Fin n` and an `r`-subset `E₀` avoiding `{p, q}`,
   `hiltonMilnerTwo n r p q E₀` consists of `{E₀}`, all `r`-sets containing `p`, and all `r`-sets
   containing `q` that intersect `E₀`.
   - Proves `r`-uniformity (`hiltonMilnerTwo_isUniform`), `NoThreeMatching`
     (`hiltonMilnerTwo_noThreeMatching`), exact `{p, q}`-avoider set `{E₀}`
     (`hiltonMilnerTwo_avoiders_eq_singleton`), and covering number `τ ≥ 3`
     (`hiltonMilnerTwo_not_covered_by_two` for all `r ≥ 2, r + 2 ≤ n`).
2. **Exact Closed-Form Cardinality (Fixing Draft 1's `n - r - 1` Formula Bug):**
   Proves unconditionally for all `1 ≤ r` and `r + 2 ≤ n`:
   `|hiltonMilnerTwo n r p q E₀| = C(n, r) - C(n - 2, r) - C(n - r - 2, r - 1) + 1`,
   matching Bollobás–Daykin–Erdős (1976) and Frankl–Kupavskii (2019, Eq. (9)) with `n - r - 2`
   (NOT `n - r - 1`), and attaining exact equality in `as6_single_avoider_hilton_milner` on the
   pivotal diagonal `n = 3r + 1` (`hiltonMilnerTwo_diag_card`).
3. **Exact Catalan Separation Over the Hybrid Family `hybridH r 1` (`hiltonMilnerTwo_diag_sub_hybridH1`):**
   Proves the exact all-`r` identity
   `r * |H^(r)(3r + 1, 2)| + r^2 = r * |hybridH r 1| + C(2r - 2, r - 1)`
   (i.e. `|H^(r)(3r + 1, 2)| - |H_{r, 1}| = C_{r - 1} - r`, the `(r - 1)`-th Catalan number
   minus `r`), proving `|hybridH r 1| < |H^(r)(3r + 1, 2)|` for EVERY `r ≥ 4`.
-/

@[expose] public section

namespace ErdosMatching5

/-- The Bollobás–Daykin–Erdős (1976) / Frankl–Kupavskii (2019, Eq. (9)) `s = 2` Hilton–Milner
matching family `H^(r)(n, 2)` centered at `{p, q}` with single `{p, q}`-avoider `E₀`. -/
def hiltonMilnerTwo (n r : ℕ) (p q : Fin n) (E₀ : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).filter
    (fun E => p ∈ E ∨ (q ∈ E ∧ ¬ Disjoint E E₀) ∨ E = E₀)

theorem mem_hiltonMilnerTwo_iff {n r : ℕ} {p q : Fin n} {E₀ E : Finset (Fin n)} :
    E ∈ hiltonMilnerTwo n r p q E₀ ↔
      E.card = r ∧ (p ∈ E ∨ (q ∈ E ∧ ¬ Disjoint E E₀) ∨ E = E₀) := by
  simp only [hiltonMilnerTwo, Finset.mem_filter, Finset.mem_powersetCard_univ]

theorem hiltonMilnerTwo_isUniform (n r : ℕ) (p q : Fin n) (E₀ : Finset (Fin n)) :
    IsUniform r (hiltonMilnerTwo n r p q E₀) := by
  intro E hE
  exact (mem_hiltonMilnerTwo_iff.1 hE).1

theorem hiltonMilnerTwo_noThreeMatching {n r : ℕ} (hr : 1 ≤ r) (p q : Fin n)
    {E₀ : Finset (Fin n)} (hE₀ : E₀.card = r) :
    NoThreeMatching (hiltonMilnerTwo n r p q E₀) := by
  have hne : E₀.Nonempty := Finset.card_pos.1 (by omega)
  have hnot_disj_self : ¬ Disjoint E₀ E₀ := fun hd =>
    Finset.disjoint_left.1 hd hne.choose_spec hne.choose_spec
  rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩
  rcases (mem_hiltonMilnerTwo_iff.1 hA).2 with hpA | ⟨hqA, hndA⟩ | rfl
  · rcases (mem_hiltonMilnerTwo_iff.1 hB).2 with hpB | ⟨hqB, hndB⟩ | rfl
    · exact Finset.disjoint_left.1 hAB hpA hpB
    · rcases (mem_hiltonMilnerTwo_iff.1 hC).2 with hpC | ⟨hqC, _⟩ | rfl
      · exact Finset.disjoint_left.1 hAC hpA hpC
      · exact Finset.disjoint_left.1 hBC hqB hqC
      · exact hndB hBC
    · rcases (mem_hiltonMilnerTwo_iff.1 hC).2 with hpC | ⟨_, hndC⟩ | rfl
      · exact Finset.disjoint_left.1 hAC hpA hpC
      · exact hndC hBC.symm
      · exact hnot_disj_self hBC
  · rcases (mem_hiltonMilnerTwo_iff.1 hB).2 with hpB | ⟨hqB, _⟩ | rfl
    · rcases (mem_hiltonMilnerTwo_iff.1 hC).2 with hpC | ⟨hqC, _⟩ | rfl
      · exact Finset.disjoint_left.1 hBC hpB hpC
      · exact Finset.disjoint_left.1 hAC hqA hqC
      · exact hndA hAC
    · exact Finset.disjoint_left.1 hAB hqA hqB
    · exact hndA hAB
  · rcases (mem_hiltonMilnerTwo_iff.1 hB).2 with hpB | ⟨_, hndB⟩ | rfl
    · rcases (mem_hiltonMilnerTwo_iff.1 hC).2 with hpC | ⟨_, hndC⟩ | rfl
      · exact Finset.disjoint_left.1 hBC hpB hpC
      · exact hndC hAC.symm
      · exact hnot_disj_self hAC
    · exact hndB hAB.symm
    · exact hnot_disj_self hAB

/-- The `{p, q}`-avoiding subfamily of `hiltonMilnerTwo n r p q E₀` is precisely `{E₀}`. -/
theorem hiltonMilnerTwo_avoiders_eq_singleton {n r : ℕ} {p q : Fin n}
    {E₀ : Finset (Fin n)} (hE₀ : E₀.card = r) (hp : p ∉ E₀) (hq : q ∉ E₀) :
    (hiltonMilnerTwo n r p q E₀).filter (fun E => p ∉ E ∧ q ∉ E) = {E₀} := by
  ext E
  simp only [Finset.mem_filter, mem_hiltonMilnerTwo_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, hpE | ⟨hqE, _⟩ | rfl⟩, hnp, hnq⟩
    · exact absurd hpE hnp
    · exact absurd hqE hnq
    · rfl
  · rintro rfl
    exact ⟨⟨hE₀, Or.inr (Or.inr rfl)⟩, hp, hq⟩

/-- **Exact Closed-Form Cardinality of `H^(r)(n, 2)` (Bollobás–Daykin–Erdős 1976, pp. 25–26;
Frankl–Kupavskii 2019, Eq. (9)):**
`|H^(r)(n, 2)| = C(n, r) - C(n - 2, r) - C(n - r - 2, r - 1) + 1`, with zero `ℕ`-subtraction trap
(`C(n - r - 2, r - 1) ≤ C(n, r) - C(n - 2, r)`). Corrects Draft 1's `n - r - 1` formula typo. -/
theorem hiltonMilnerTwo_card {n r : ℕ} (hr : 1 ≤ r)
    {p q : Fin n} (hpq : p ≠ q) {E₀ : Finset (Fin n)}
    (hE₀ : E₀.card = r) (hp : p ∉ E₀) (hq : q ∉ E₀) :
    Nat.choose (n - r - 2) (r - 1) ≤ Nat.choose n r - Nat.choose (n - 2) r ∧
    (hiltonMilnerTwo n r p q E₀).card =
      Nat.choose n r - Nat.choose (n - 2) r - Nat.choose (n - r - 2) (r - 1) + 1 := by
  let rest : Finset (Fin n) := Finset.univ \ insert p (insert q E₀)
  let bad : Finset (Finset (Fin n)) := (rest.powersetCard (r - 1)).image (insert q)
  have hforb_card : (insert p (insert q E₀)).card = r + 2 := by
    have hq_not : q ∉ E₀ := hq
    have hp_not : p ∉ insert q E₀ := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hpq, hp⟩
    rw [Finset.card_insert_of_notMem hp_not, Finset.card_insert_of_notMem hq_not, hE₀]
  have hrest_card : rest.card = n - r - 2 := by
    dsimp only [rest]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hforb_card]
    omega
  have hbad_card : bad.card = Nat.choose (n - r - 2) (r - 1) := by
    dsimp only [bad]
    rw [Finset.card_image_of_injOn, Finset.card_powersetCard, hrest_card]
    intro A hA B hB heq
    have hAq : q ∉ A := fun h => by
      have := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 hA)).1 h
      exact (Finset.mem_sdiff.1 this).2 (Finset.mem_insert_of_mem (Finset.mem_insert_self q E₀))
    have hBq : q ∉ B := fun h => by
      have := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 hB)).1 h
      exact (Finset.mem_sdiff.1 this).2 (Finset.mem_insert_of_mem (Finset.mem_insert_self q E₀))
    ext x
    by_cases hxq : x = q
    · subst hxq; exact iff_of_false hAq hBq
    · have hmem := Finset.ext_iff.1 heq x
      simp only [Finset.mem_insert, hxq, false_or] at hmem
      exact hmem
  have hbad_sub : bad ⊆ starTwoOn n r p q := by
    intro E hE
    rcases Finset.mem_image.1 hE with ⟨A, hA, rfl⟩
    rcases Finset.mem_powersetCard.1 hA with ⟨hAsub, hAcard⟩
    have hAq : q ∉ A := fun h =>
      (Finset.mem_sdiff.1 (hAsub h)).2 (Finset.mem_insert_of_mem (Finset.mem_insert_self q E₀))
    simp only [starTwoOn, Finset.mem_filter, Finset.mem_powersetCard_univ]
    refine ⟨by rw [Finset.card_insert_of_notMem hAq, hAcard]; omega, Or.inr (Finset.mem_insert_self q A)⟩
  have hE₀_not : E₀ ∉ starTwoOn n r p q \ bad := fun h => by
    have hst := (Finset.mem_sdiff.1 h).1
    simp only [starTwoOn, Finset.mem_filter] at hst
    rcases hst.2 with hpE | hqE
    · exact hp hpE
    · exact hq hqE
  have hdecomp : hiltonMilnerTwo n r p q E₀ = insert E₀ (starTwoOn n r p q \ bad) := by
    ext E
    simp only [mem_hiltonMilnerTwo_iff, Finset.mem_insert, Finset.mem_sdiff, starTwoOn,
      Finset.mem_filter, Finset.mem_powersetCard_univ]
    constructor
    · rintro ⟨hEc, hpE | ⟨hqE, hnd⟩ | rfl⟩
      · right
        refine ⟨⟨hEc, Or.inl hpE⟩, fun hbad => ?_⟩
        rcases Finset.mem_image.1 hbad with ⟨A, hA, hAE⟩
        have hAsub := (Finset.mem_powersetCard.1 hA).1
        rw [← hAE] at hpE
        rcases Finset.mem_insert.1 hpE with rfl | hpA
        · exact hpq rfl
        · exact (Finset.mem_sdiff.1 (hAsub hpA)).2 (Finset.mem_insert_self p _)
      · right
        refine ⟨⟨hEc, Or.inr hqE⟩, fun hbad => ?_⟩
        rcases Finset.mem_image.1 hbad with ⟨A, hA, hAE⟩
        have hAsub := (Finset.mem_powersetCard.1 hA).1
        apply hnd
        rw [← hAE, Finset.disjoint_left]
        intro x hx hxE₀
        rcases Finset.mem_insert.1 hx with rfl | hxA
        · exact hq hxE₀
        · exact (Finset.mem_sdiff.1 (hAsub hxA)).2
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxE₀))
      · left; rfl
    · rintro (rfl | ⟨⟨hEc, hpE | hqE⟩, hnotbad⟩)
      · exact ⟨hE₀, Or.inr (Or.inr rfl)⟩
      · exact ⟨hEc, Or.inl hpE⟩
      · by_cases hpE : p ∈ E
        · exact ⟨hEc, Or.inl hpE⟩
        · refine ⟨hEc, Or.inr (Or.inl ⟨hqE, fun hdisj => hnotbad ?_⟩)⟩
          refine Finset.mem_image.2 ⟨E.erase q, ?_, Finset.insert_erase hqE⟩
          refine Finset.mem_powersetCard.2 ⟨?_, by rw [Finset.card_erase_of_mem hqE, hEc]⟩
          intro x hx
          rcases Finset.mem_erase.1 hx with ⟨hxq, hxE⟩
          refine Finset.mem_sdiff.2 ⟨Finset.mem_univ x, ?_⟩
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun hxp => hpE (hxp ▸ hxE), hxq, fun hxE₀ => Finset.disjoint_left.1 hdisj hxE hxE₀⟩
  have hstar_card : (starTwoOn n r p q).card = Nat.choose n r - Nat.choose (n - 2) r :=
    starTwoOn_card hpq
  have hle : Nat.choose (n - r - 2) (r - 1) ≤ Nat.choose n r - Nat.choose (n - 2) r := by
    rw [← hbad_card, ← hstar_card]
    exact Finset.card_le_card hbad_sub
  refine ⟨hle, ?_⟩
  rw [hdecomp, Finset.card_insert_of_notMem hE₀_not, Finset.card_sdiff_of_subset hbad_sub,
    hstar_card, hbad_card]

/-- **Exact Attainment on the Pivotal Diagonal `n = 3r + 1`:**
`hiltonMilnerTwo (3 * r + 1) r p q E₀` attains exact equality in `as6_single_avoider_hilton_milner`:
`|H^(r)(3r + 1, 2)| + C(2r - 1, r - 1) = |A_1(3r + 1, r)| + 1`. -/
theorem hiltonMilnerTwo_diag_card {r : ℕ} (hr : 1 ≤ r)
    {p q : Fin (3 * r + 1)} (hpq : p ≠ q) {E₀ : Finset (Fin (3 * r + 1))}
    (hE₀ : E₀.card = r) (hp : p ∉ E₀) (hq : q ∉ E₀) :
    (hiltonMilnerTwo (3 * r + 1) r p q E₀).card + Nat.choose (2 * r - 1) (r - 1) =
      (starTwoFamily (3 * r + 1) r).card + 1 := by
  have hcard := hiltonMilnerTwo_card (n := 3 * r + 1) hr hpq hE₀ hp hq
  have hstar : (starTwoFamily (3 * r + 1) r).card =
      Nat.choose (3 * r + 1) r - Nat.choose (3 * r + 1 - 2) r :=
    starTwoFamily_card (by omega)
  have hsub : 3 * r + 1 - r - 2 = 2 * r - 1 := by omega
  rw [hsub] at hcard
  rw [hcard.2, hstar]
  have hle := hcard.1
  omega

/-- **Covering Number `τ(H^(r)(n, 2)) ≥ 3` (`∀ r ≥ 2, n ≥ r + 2`):**
No two vertices `{u, v}` cover every edge of `hiltonMilnerTwo n r p q E₀`. -/
theorem hiltonMilnerTwo_not_covered_by_two {n r : ℕ} (hr : 2 ≤ r) (hn : r + 2 ≤ n)
    {p q : Fin n} (hpq : p ≠ q) {E₀ : Finset (Fin n)}
    (hE₀ : E₀.card = r) (hp : p ∉ E₀) (hq : q ∉ E₀) (u v : Fin n) :
    ∃ E ∈ hiltonMilnerTwo n r p q E₀, u ∉ E ∧ v ∉ E := by
  by_cases huvE₀ : u ∉ E₀ ∧ v ∉ E₀
  · exact ⟨E₀, mem_hiltonMilnerTwo_iff.2 ⟨hE₀, Or.inr (Or.inr rfl)⟩, huvE₀.1, huvE₀.2⟩
  · by_cases hpuv : p ≠ u ∧ p ≠ v
    · -- Take an `r`-set containing `p` and missing `{u, v}`
      let rem : Finset (Fin n) := Finset.univ \ ({p, u, v} : Finset (Fin n))
      have h3 : ({p, u, v} : Finset (Fin n)).card ≤ 3 := by
        calc ({p, u, v} : Finset (Fin n)).card
            ≤ ({u, v} : Finset (Fin n)).card + 1 := Finset.card_insert_le p _
          _ ≤ (({v} : Finset (Fin n)).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le u _) 1
          _ = 3 := by simp
      have hrem : r - 1 ≤ rem.card := by
        dsimp only [rem]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      rcases Finset.exists_subset_card_eq hrem with ⟨T, hTsub, hTcard⟩
      have hpT : p ∉ T := fun h =>
        (Finset.mem_sdiff.1 (hTsub h)).2 (by simp)
      have huT : u ∉ T := fun h =>
        (Finset.mem_sdiff.1 (hTsub h)).2 (by simp)
      have hvT : v ∉ T := fun h =>
        (Finset.mem_sdiff.1 (hTsub h)).2 (by simp)
      refine ⟨insert p T, mem_hiltonMilnerTwo_iff.2 ⟨?_, Or.inl (Finset.mem_insert_self p T)⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hpT, hTcard]; omega
      · simp [hpuv.1.symm, huT]
      · simp [hpuv.2.symm, hvT]
    · -- `p ∈ {u, v}` and the other vertex `w ∈ E₀`; pick `z ∈ E₀ \ {w}` and pad `{q, z}` outside `{p, w}`
      have hex_w : ∃ w ∈ E₀, ∀ x : Fin n, (x = u ∨ x = v) → (x = p ∨ x = w) := by
        push Not at huvE₀ hpuv
        by_cases hpu : p = u
        · have hvE₀ : v ∈ E₀ := by
            by_cases huE₀ : u ∈ E₀
            · exact absurd (hpu ▸ huE₀) hp
            · exact huvE₀ huE₀
          exact ⟨v, hvE₀, fun x hx => hx.elim (fun h => Or.inl (h.trans hpu.symm)) Or.inr⟩
        · have hpv : p = v := hpuv hpu
          have huE₀ : u ∈ E₀ := by
            by_contra huNot
            exact hp (hpv ▸ huvE₀ huNot)
          exact ⟨u, huE₀, fun x hx => hx.elim Or.inr (fun h => Or.inl (h.trans hpv.symm))⟩
      rcases hex_w with ⟨w, hwE₀, huv_sub⟩
      have hz_ex : (E₀.erase w).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hwE₀, hE₀]; omega
      rcases hz_ex with ⟨z, hz_mem⟩
      rcases Finset.mem_erase.1 hz_mem with ⟨hzw, hzE₀⟩
      have hqz : q ≠ z := fun h => hq (h ▸ hzE₀)
      have hpz : p ≠ z := fun h => hp (h ▸ hzE₀)
      have hqw : q ≠ w := fun h => hq (h ▸ hwE₀)
      let forb : Finset (Fin n) := {p, q, w, z}
      have hforb : forb.card ≤ 4 := by
        dsimp only [forb]
        calc ({p, q, w, z} : Finset (Fin n)).card
            ≤ ({q, w, z} : Finset (Fin n)).card + 1 := Finset.card_insert_le p _
          _ ≤ (({w, z} : Finset (Fin n)).card + 1) + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le q _) 1
          _ ≤ ((({z} : Finset (Fin n)).card + 1) + 1) + 1 :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le w _) 1) 1
          _ = 4 := by simp
      let rem : Finset (Fin n) := Finset.univ \ forb
      have hrem : r - 2 ≤ rem.card := by
        dsimp only [rem]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      rcases Finset.exists_subset_card_eq hrem with ⟨T, hTsub, hTcard⟩
      have hnotT : ∀ x ∈ forb, x ∉ T := fun x hx h =>
        (Finset.mem_sdiff.1 (hTsub h)).2 hx
      let E := insert q (insert z T)
      have hzT : z ∉ T := hnotT z (by simp [forb])
      have hqT : q ∉ insert z T := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hqz, hnotT q (by simp [forb])⟩
      have hEcard : E.card = r := by
        dsimp only [E]
        rw [Finset.card_insert_of_notMem hqT, Finset.card_insert_of_notMem hzT, hTcard]; omega
      have hnd : ¬ Disjoint E E₀ := fun hd =>
        Finset.disjoint_left.1 hd (Finset.mem_insert_of_mem (Finset.mem_insert_self z T)) hzE₀
      have hpE : p ∉ E := by
        intro hpIn
        dsimp only [E] at hpIn
        simp only [Finset.mem_insert] at hpIn
        rcases hpIn with h1 | h2 | h3
        · exact hpq h1
        · exact hpz h2
        · exact hnotT p (by simp [forb]) h3
      have hwE : w ∉ E := by
        intro hwIn
        dsimp only [E] at hwIn
        simp only [Finset.mem_insert] at hwIn
        rcases hwIn with h1 | h2 | h3
        · exact hqw h1.symm
        · exact hzw h2.symm
        · exact hnotT w (by simp [forb]) h3
      have hnotE : ∀ x : Fin n, (x = p ∨ x = w) → x ∉ E := by
        intro x hx
        rcases hx with rfl | rfl
        · exact hpE
        · exact hwE
      exact ⟨E, mem_hiltonMilnerTwo_iff.2 ⟨hEcard, Or.inr (Or.inl ⟨Finset.mem_insert_self q _, hnd⟩)⟩,
        hnotE u (huv_sub u (Or.inl rfl)), hnotE v (huv_sub v (Or.inr rfl))⟩

/-- **Exact All-`r` Catalan Separation Between `H^(r)(3r + 1, 2)` and the Hybrid Family `hybridH r 1`:**
`r * |H^(r)(3r + 1, 2)| + r^2 = r * |hybridH r 1| + C(2r - 2, r - 1)`,
i.e., `|H^(r)(3r + 1, 2)| - |H_{r, 1}| = C_{r - 1} - r` where `C_{r - 1} = C(2r - 2, r - 1) / r`
is the `(r - 1)`-th Catalan number. -/
theorem hiltonMilnerTwo_diag_sub_hybridH1 {r : ℕ} (hr : 2 ≤ r)
    {p q : Fin (3 * r + 1)} (hpq : p ≠ q) {E₀ : Finset (Fin (3 * r + 1))}
    (hE₀ : E₀.card = r) (hp : p ∉ E₀) (hq : q ∉ E₀) :
    r * (hiltonMilnerTwo (3 * r + 1) r p q E₀).card + r * r =
      r * (hybridH r 1).card + Nat.choose (2 * r - 2) (r - 1) := by
  have hHM := hiltonMilnerTwo_diag_card (r := r) (by omega) hpq hE₀ hp hq
  have hH1 := (hybridH_card (r := r) (j := 1) (by omega) (by omega)).2
  have hA1 : franklA (3 * r + 1) r 1 = starTwoFamily (3 * r + 1) r :=
    franklA_one_eq_starTwo (3 * r + 1) r
  rw [hA1] at hH1
  have hsub2_1 : franklSub2 1 = 0 := by decide
  have hc21 : Nat.choose (3 * 1 - 1) 1 = 2 := by decide
  have hc20 : Nat.choose (3 * 1 - 1) 0 = 1 := by decide
  rw [hsub2_1, hc21, hc20, one_mul, add_zero] at hH1
  have hsub2 : 2 * (r - 1) = 2 * r - 2 := by omega
  rw [hsub2] at hH1
  have hle_star : 2 * Nat.choose (2 * r - 2) (r - 1) ≤ (starTwoFamily (3 * r + 1) r).card := by
    rw [starTwoFamily_card (by omega)]
    have hsub_n : 3 * r + 1 - 2 = 3 * r - 1 := by omega
    rw [hsub_n]
    have hpasc1 : Nat.choose (3 * r + 1) r = Nat.choose (3 * r) (r - 1) + Nat.choose (3 * r) r := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
      exact Nat.choose_succ_succ (3 * (k + 1)) k
    have hpasc2 : Nat.choose (3 * r) r =
        Nat.choose (3 * r - 1) (r - 1) + Nat.choose (3 * r - 1) r := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
      have h1 : 3 * (k + 1) = (3 * (k + 1) - 1) + 1 := by omega
      conv_lhs => rw [h1]
      exact Nat.choose_succ_succ (3 * (k + 1) - 1) k
    have hm1 : Nat.choose (2 * r - 2) (r - 1) ≤ Nat.choose (3 * r - 1) (r - 1) :=
      Nat.choose_le_choose (r - 1) (by omega)
    have hm2 : Nat.choose (2 * r - 2) (r - 1) ≤ Nat.choose (3 * r) (r - 1) :=
      Nat.choose_le_choose (r - 1) (by omega)
    omega
  -- Catalan identity: `r * C(2r - 1, r - 1) + C(2r - 2, r - 1) = 2 * r * C(2r - 2, r - 1)`
  have hcat : r * Nat.choose (2 * r - 1) (r - 1) + Nat.choose (2 * r - 2) (r - 1) =
      2 * r * Nat.choose (2 * r - 2) (r - 1) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r - 1 ≠ 0) with ⟨k, hk⟩
    have hrk : r = k + 2 := by omega
    subst hrk
    have h2r1 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
    have h2r2 : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
    have hrm1 : k + 2 - 1 = k + 1 := by omega
    rw [h2r1, h2r2, hrm1]
    have h := Nat.choose_mul_succ_eq (2 * k + 2) (k + 1)
    have hsub : 2 * k + 2 + 1 - (k + 1) = k + 2 := by omega
    rw [hsub] at h
    have h2k3 : 2 * k + 2 + 1 = 2 * k + 3 := by omega
    rw [h2k3] at h
    linarith
  have hH1_mul : r * (hybridH r 1).card + 2 * r * Nat.choose (2 * r - 2) (r - 1) =
      r * (starTwoFamily (3 * r + 1) r).card + r * (r + 1) := by
    have h1 : (hybridH r 1).card + 2 * Nat.choose (2 * r - 2) (r - 1) =
        (starTwoFamily (3 * r + 1) r).card + (r + 1) := by omega
    nlinarith
  have hHM_mul : r * (hiltonMilnerTwo (3 * r + 1) r p q E₀).card +
      r * Nat.choose (2 * r - 1) (r - 1) =
      r * (starTwoFamily (3 * r + 1) r).card + r := by
    nlinarith
  linarith

/-- **Strict Dominance `|hybridH r 1| < |H^(r)(3r + 1, 2)|` for ALL `r ≥ 4`:**
Follows immediately from `hiltonMilnerTwo_diag_sub_hybridH1` and `r^2 < C(2r - 2, r - 1)` for `r ≥ 4`. -/
theorem hiltonMilnerTwo_diag_gt_hybridH1 {r : ℕ} (hr : 4 ≤ r)
    {p q : Fin (3 * r + 1)} (hpq : p ≠ q) {E₀ : Finset (Fin (3 * r + 1))}
    (hE₀ : E₀.card = r) (hp : p ∉ E₀) (hq : q ∉ E₀) :
    (hybridH r 1).card < (hiltonMilnerTwo (3 * r + 1) r p q E₀).card := by
  have hsep := hiltonMilnerTwo_diag_sub_hybridH1 (by omega) hpq hE₀ hp hq
  have hcb : r * r < Nat.choose (2 * r - 2) (r - 1) := by
    have hstep : ∀ k : ℕ, 4 ≤ k → k * k < Nat.choose (2 * k - 2) (k - 1) := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm4 : m = 3
        · subst hm4; decide
        · have hm4' : 4 ≤ m := by omega
          have ihm := ih hm4'
          have h2m : 2 * (m + 1) - 2 = 2 * m := by omega
          have hm1 : m + 1 - 1 = m := by omega
          rw [h2m, hm1]
          -- `m * C(2m, m) + 2 * C(2m - 2, m - 1) = 4 * m * C(2m - 2, m - 1)`
          have hcentral : m * Nat.choose (2 * m) m + 2 * Nat.choose (2 * m - 2) (m - 1) =
              4 * m * Nat.choose (2 * m - 2) (m - 1) := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨t, rfl⟩
            have h1 := Nat.add_one_mul_choose_eq (2 * t + 1) t
            have h2 := Nat.choose_mul_succ_eq (2 * t) t
            have hs1 : 2 * t + 1 - t = t + 1 := by omega
            rw [hs1] at h2
            have h1' : (2 * t + 2) * Nat.choose (2 * t + 1) t =
                Nat.choose (2 * t + 2) (t + 1) * (t + 1) := by
              simpa [Nat.add_assoc] using h1
            have hstep_t : (t + 1) * Nat.choose (2 * t + 2) (t + 1) + 2 * Nat.choose (2 * t) t =
                4 * (t + 1) * Nat.choose (2 * t) t := by
              nlinarith
            have hsub1 : 2 * (t + 1) - 2 = 2 * t := by omega
            have hsub2 : t + 1 - 1 = t := by omega
            have hsub3 : 2 * (t + 1) = 2 * t + 2 := by omega
            rw [hsub1, hsub2, hsub3]
            exact hstep_t
          nlinarith
    exact hstep r hr
  nlinarith

end ErdosMatching5
