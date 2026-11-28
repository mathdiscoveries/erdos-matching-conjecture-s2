/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosMatching5.ShiftingAndReduction
public import ErdosMatching5.AllRAndRefutation

import Mathlib.Tactic

/-!
# Strict All-`r` Cover-3 Bound (`τ(F) ≤ 3`, Branch A of `J ≤ 1` Uniqueness)

Proves unconditionally for **every `r ≥ 2`** that if `F` is a left-shifted `r`-uniform
`NoThreeMatching` family on `Fin (3r + 1)` such that:
1. Every edge of `F` meets `{0, 1, 2}` (equivalently `{3, 4, …, r + 2} ∉ F`, i.e., `τ(F) ≤ 3`), and
2. `F` contains at least one `{0, 1}`-avoider (equivalently `{2, 3, …, r + 1} ∈ F`),

then **`F.card < (starTwoFamily (3 * r + 1) r).card`** strictly!

**Proof:** Partition `F` into `F_ge2 = {E ∈ F : |E ∩ {0, 1, 2}| ≥ 2}` and the three single-vertex
link traces `H₀, H₁, H₂ ⊆ powersetCard (r - 1) W` on `W = {3, …, 3r}` (`|W| = 3r - 2`).
Shiftedness gives `H₂ ⊆ H₁ ⊆ H₀`, and `NoThreeMatching` forbids any pairwise disjoint triple
`(A₀, A₁, A₂) ∈ H₀ × H₁ × H₂`. Double-counting over all ordered pairwise-disjoint triples of
`(r - 1)`-subsets of `W` (`3(r - 1) = 3r - 3 < 3r - 2`) yields
`|H₀| + |H₁| + |H₂| ≤ 2 * C(3r - 2, r - 1)` with strict inequality unless every triple has sum `2`.
Equality forces `h(B) + h(C) = 2` (where `h(X) = [X ∈ H₀] + [X ∈ H₁]`) on every disjoint pair
`(B, C)` in `U = W \ {3, …, r + 1}` (`|U| = 2r - 1`). Walking around the explicit odd `(2r - 1)`-cycle
of cyclic `(r - 1)`-arcs in `U` forces `h(D₀) = h(D₁) = 1`, hence `D₀ ∉ H₁` and `D₁ ∉ H₂`, giving
the triple `({3, …, r + 1}, D₀, D₁)` of weight `1 + 0 + 0 = 1 < 2`, a contradiction.
-/

@[expose] public section

namespace ErdosMatching5.StrictCoverThree

open ErdosMatching5

/-- Strict all-`r` bound for left-shifted `r`-uniform `NoThreeMatching` families on `Fin (3r + 1)`
covered by `{0, 1, 2}` (`{3, …, r + 2} ∉ F`) that are not contained in `starTwoFamily`
(`{2, …, r + 1} ∈ F`). -/
theorem card_lt_starTwo_of_cover_three {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1))))
    (hSh : IsShifted F) (hU : IsUniform r F) (hN : NoThreeMatching F)
    (hcover : ∀ E ∈ F, ∃ x ∈ E, x.val < 3)
    (hnonstar : ∃ E ∈ F, ∀ x ∈ E, 2 ≤ x.val) :
    F.card < (starTwoFamily (3 * r + 1) r).card := by
  let n := 3 * r + 1
  let W := 3 * r - 2
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have hv0_lt2 : v0.val < 2 := by dsimp [v0]; omega
  have hv1_lt2 : v1.val < 2 := by dsimp [v1]; omega
  have hv0_lt3 : v0.val < 3 := by dsimp [v0]; omega
  have hv1_lt3 : v1.val < 3 := by dsimp [v1]; omega
  have hv2_lt3 : v2.val < 3 := by dsimp [v2]; omega
  have hv01 : v0 ≠ v1 := fun h => by have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
  have hv02 : v0 ≠ v2 := fun h => by have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
  have hv12 : v1 ≠ v2 := fun h => by have := congrArg Fin.val h; dsimp [v1, v2] at this; omega
  let embW : Fin W ↪ Fin n :=
    ⟨fun x => ⟨x.val + 3, by have := x.isLt; omega⟩,
     fun x₁ x₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
  have hembW_val : ∀ x : Fin W, (embW x).val = x.val + 3 := fun _ => rfl
  have hembW_ge3 : ∀ x : Fin W, 3 ≤ (embW x).val := fun x => by rw [hembW_val]; omega
  have hv_not_map : ∀ (v : Fin n) (hv : v.val < 3) (A : Finset (Fin W)), v ∉ A.map embW := by
    intro v hv A hmem
    rcases Finset.mem_map.1 hmem with ⟨x, _, hxe⟩
    have := hembW_ge3 x
    have hval : (embW x).val = v.val := congrArg Fin.val hxe
    omega
  let UX : Finset (Finset (Fin W)) := (Finset.univ : Finset (Fin W)).powersetCard (r - 1)
  let H (v : Fin n) : Finset (Finset (Fin W)) := UX.filter (fun A => insert v (A.map embW) ∈ F)
  let H₀ := H v0
  let H₁ := H v1
  let H₂ := H v2
  -- Shiftedness gives `H₂ ⊆ H₁ ⊆ H₀`!
  have hH_mono : ∀ (u v : Fin n), u.val < v.val → v.val < 3 → H v ⊆ H u := by
    intro u v huv hv3 A hA
    simp only [H, Finset.mem_filter] at hA ⊢
    refine ⟨hA.1, ?_⟩
    have hne : u ≠ v := fun h => by have := congrArg Fin.val h; omega
    have hu_not : u ∉ insert v (A.map embW) := by
      simp [hne, hv_not_map u (by omega) A]
    have hsh := (isShifted_iff_mem_shiftSet F).1 hSh (insert v (A.map embW)) hA.2 u v huv
      (Finset.mem_insert_self _ _) hu_not
    rwa [Finset.erase_insert (hv_not_map v hv3 A)] at hsh
  have hH21 : H₂ ⊆ H₁ := hH_mono v1 v2 (by dsimp [v1, v2]; omega) hv2_lt3
  have hH10 : H₁ ⊆ H₀ := hH_mono v0 v1 (by dsimp [v0, v1]; omega) hv1_lt3
  -- `NoThreeMatching` forbids pairwise disjoint `(A₀, A₁, A₂) ∈ H₀ × H₁ × H₂`!
  have hno3 : ∀ A₀ ∈ H₀, ∀ A₁ ∈ H₁, ∀ A₂ ∈ H₂,
      Disjoint A₀ A₁ → Disjoint A₀ A₂ → ¬ Disjoint A₁ A₂ := by
    intro A₀ h0 A₁ h1 A₂ h2 hd01 hd02 hd12
    have hdisj_ins : ∀ {u v : Fin n} (hu : u.val < 3) (hv : v.val < 3) (hne : u ≠ v)
        {A B : Finset (Fin W)}, Disjoint A B →
        Disjoint (insert u (A.map embW)) (insert v (B.map embW)) := by
      intro u v hu hv hne A B hd
      rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      exact ⟨by simp [hne, hv_not_map u hu B], hv_not_map v hv A, (Finset.disjoint_map embW).2 hd⟩
    exact hN ⟨_, (Finset.mem_filter.1 h0).2, _, (Finset.mem_filter.1 h1).2,
      _, (Finset.mem_filter.1 h2).2,
      hdisj_ins hv0_lt3 hv1_lt3 hv01 hd01,
      hdisj_ins hv0_lt3 hv2_lt3 hv02 hd02,
      hdisj_ins hv1_lt3 hv2_lt3 hv12 hd12⟩
  -- Step 1: Partition `F` and `starTwoFamily n r` by `|E ∩ {0, 1, 2}| ≥ 2` vs `= 1`!
  let F_ge2 : Finset (Finset (Fin n)) := F.filter (fun E => 2 ≤ (E.filter (fun x => x.val < 3)).card)
  let A1 := starTwoFamily n r
  let A1_ge2 : Finset (Finset (Fin n)) := A1.filter (fun E => 2 ≤ (E.filter (fun x => x.val < 3)).card)
  have hFge2_sub : F_ge2 ⊆ A1_ge2 := by
    intro E hE
    simp only [F_ge2, A1_ge2, A1, starTwoFamily, Finset.mem_filter, Finset.mem_powersetCard_univ] at hE ⊢
    refine ⟨⟨hU E hE.1, ?_⟩, hE.2⟩
    by_contra hnone
    push Not at hnone
    have hsub2 : E.filter (fun x => x.val < 3) ⊆ {v2} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff, v2] at hx ⊢
      have := hnone x hx.1; omega
    have hle1 : (E.filter (fun x => x.val < 3)).card ≤ 1 :=
      le_trans (Finset.card_le_card hsub2) (by simp)
    omega
  let insW (v : Fin n) (hv : v.val < 3) : Finset (Fin W) ↪ Finset (Fin n) :=
    ⟨fun A => insert v (A.map embW), fun A₁ A₂ h => by
      dsimp only at h
      have hm : A₁.map embW = A₂.map embW := by
        rw [← Finset.erase_insert (hv_not_map v hv A₁), h,
          Finset.erase_insert (hv_not_map v hv A₂)]
      ext x; simpa [Finset.mem_map] using Finset.ext_iff.1 hm (embW x)⟩
  have hinsW_apply : ∀ (v : Fin n) (hv : v.val < 3) (A : Finset (Fin W)),
      insW v hv A = insert v (A.map embW) := fun _ _ _ => rfl
  have hF_card_decomp : F.card = F_ge2.card + H₀.card + H₁.card + H₂.card := by
    let S₀ := H₀.map (insW v0 hv0_lt3)
    let S₁ := H₁.map (insW v1 hv1_lt3)
    let S₂ := H₂.map (insW v2 hv2_lt3)
    have hF_eq : F = F_ge2 ∪ S₀ ∪ S₁ ∪ S₂ := by
      ext E
      simp only [F_ge2, S₀, S₁, S₂, H₀, H₁, H₂, H, UX, hinsW_apply, Finset.mem_union, Finset.mem_map,
        Finset.mem_filter, Finset.mem_powersetCard_univ]
      constructor
      · intro hEF
        by_cases h2 : 2 ≤ (E.filter (fun x => x.val < 3)).card
        · exact Or.inl (Or.inl (Or.inl ⟨hEF, h2⟩))
        · rcases hcover E hEF with ⟨v, hvE, hv3⟩
          have hpos : 1 ≤ (E.filter (fun x => x.val < 3)).card :=
            Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hvE, hv3⟩⟩
          have hcard1 : (E.filter (fun x => x.val < 3)).card = 1 := by omega
          rcases Finset.card_eq_one.1 hcard1 with ⟨w, hw_eq⟩
          have hw_mem : w ∈ E.filter (fun x => x.val < 3) := hw_eq ▸ Finset.mem_singleton_self w
          have hwE : w ∈ E := (Finset.mem_filter.1 hw_mem).1
          have hw3 : w.val < 3 := (Finset.mem_filter.1 hw_mem).2
          let A : Finset (Fin W) := Finset.univ.filter (fun x => embW x ∈ E)
          have hA_map : A.map embW = E.filter (fun y => ¬ y.val < 3) := by
            ext y
            simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            constructor
            · rintro ⟨x, hxE, rfl⟩; exact ⟨hxE, hembW_ge3 x⟩
            · rintro ⟨hyE, hy3⟩
              have hlt : y.val - 3 < W := by have := y.isLt; omega
              have heq : embW ⟨y.val - 3, hlt⟩ = y :=
                Fin.ext (by rw [hembW_val]; dsimp only; omega)
              exact ⟨⟨y.val - 3, hlt⟩, heq.symm ▸ hyE, heq⟩
          have hE_eq : insert w (A.map embW) = E := by
            rw [hA_map]
            ext y
            simp only [Finset.mem_insert, Finset.mem_filter]
            constructor
            · rintro (rfl | ⟨hyE, _⟩); exact hwE; exact hyE
            · intro hyE
              by_cases hlt : y.val < 3
              · have hyw : y ∈ ({w} : Finset (Fin n)) := hw_eq ▸ Finset.mem_filter.2 ⟨hyE, hlt⟩
                exact Or.inl (Finset.mem_singleton.1 hyw)
              · exact Or.inr ⟨hyE, hlt⟩
          have hA_card : A.card = r - 1 := by
            have hpart := Finset.card_filter_add_card_filter_not (s := E) (p := fun y => y.val < 3)
            rw [hcard1, ← hA_map, Finset.card_map, hU E hEF] at hpart
            omega
          have hw_cases : w = v0 ∨ w = v1 ∨ w = v2 := by
            have : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 := by omega
            rcases this with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))
          rcases hw_cases with rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inr ⟨A, ⟨hA_card, hE_eq.symm ▸ hEF⟩, hE_eq⟩))
          · exact Or.inl (Or.inr ⟨A, ⟨hA_card, hE_eq.symm ▸ hEF⟩, hE_eq⟩)
          · exact Or.inr ⟨A, ⟨hA_card, hE_eq.symm ▸ hEF⟩, hE_eq⟩
      · rintro (((⟨h, _⟩ | ⟨A, ⟨_, h⟩, rfl⟩) | ⟨A, ⟨_, h⟩, rfl⟩) | ⟨A, ⟨_, h⟩, rfl⟩) <;> exact h
    have hfilt_ins : ∀ (v : Fin n) (hv : v.val < 3) (A : Finset (Fin W)),
        (insert v (A.map embW)).filter (fun x => x.val < 3) = {v} := by
      intro v hv A
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨y, _, rfl⟩, hx3⟩
        · rfl
        · have := hembW_ge3 y; omega
      · rintro rfl; exact ⟨Or.inl rfl, hv⟩
    have hd_ge2 : ∀ (v : Fin n) (hv : v.val < 3) (Hv : Finset (Finset (Fin W))),
        Disjoint F_ge2 (Hv.map (insW v hv)) := by
      intro v hv Hv
      rw [Finset.disjoint_left]
      intro E h1 h2
      rcases Finset.mem_map.1 h2 with ⟨A, _, rfl⟩
      have hc2 := (Finset.mem_filter.1 h1).2
      rw [hinsW_apply v hv A, hfilt_ins v hv A, Finset.card_singleton] at hc2
      omega
    have hd_ss : ∀ {u v : Fin n} (hu : u.val < 3) (hv : v.val < 3) (hne : u ≠ v)
        (Hu Hv : Finset (Finset (Fin W))),
        Disjoint (Hu.map (insW u hu)) (Hv.map (insW v hv)) := by
      intro u v hu hv hne Hu Hv
      rw [Finset.disjoint_left]
      intro E h1 h2
      rcases Finset.mem_map.1 h1 with ⟨A, _, rfl⟩
      rcases Finset.mem_map.1 h2 with ⟨B, _, heq⟩
      have hfu := hfilt_ins u hu A
      have hfv := hfilt_ins v hv B
      rw [hinsW_apply v hv B, hinsW_apply u hu A] at heq
      rw [heq] at hfv
      have hsing : ({u} : Finset (Fin n)) = {v} := hfu.symm.trans hfv
      exact hne (Finset.singleton_injective hsing)
    rw [hF_eq,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_left.2 ⟨hd_ge2 v2 hv2_lt3 H₂,
          hd_ss hv0_lt3 hv2_lt3 hv02 H₀ H₂⟩,
          hd_ss hv1_lt3 hv2_lt3 hv12 H₁ H₂⟩),
      card_union_three_disjoint (hd_ge2 v0 hv0_lt3 H₀) (hd_ge2 v1 hv1_lt3 H₁)
        (hd_ss hv0_lt3 hv1_lt3 hv01 H₀ H₁),
      Finset.card_map, Finset.card_map, Finset.card_map]
  have hA1_card_decomp : A1.card = A1_ge2.card + 2 * Nat.choose W (r - 1) := by
    let T₀ := UX.map (insW v0 hv0_lt3)
    let T₁ := UX.map (insW v1 hv1_lt3)
    have hA1_eq : A1 = A1_ge2 ∪ T₀ ∪ T₁ := by
      ext E
      simp only [A1_ge2, T₀, T₁, UX, hinsW_apply, Finset.mem_union, Finset.mem_map,
        Finset.mem_filter, Finset.mem_powersetCard_univ]
      constructor
      · intro hEA1
        by_cases h2 : 2 ≤ (E.filter (fun x => x.val < 3)).card
        · exact Or.inl (Or.inl ⟨hEA1, h2⟩)
        · have hEA1' := hEA1
          simp only [A1, starTwoFamily, Finset.mem_filter, Finset.mem_powersetCard_univ] at hEA1'
          rcases hEA1' with ⟨hEc, ⟨v, hvE, hv2⟩⟩
          have hpos : 1 ≤ (E.filter (fun x => x.val < 3)).card :=
            Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hvE, by omega⟩⟩
          have hcard1 : (E.filter (fun x => x.val < 3)).card = 1 := by omega
          have hsing : E.filter (fun x => x.val < 3) = {v} := by
            rcases Finset.card_eq_one.1 hcard1 with ⟨w, hw⟩
            have hvw : v ∈ ({w} : Finset (Fin n)) := hw ▸ Finset.mem_filter.2 ⟨hvE, by omega⟩
            rw [← Finset.mem_singleton.1 hvw] at hw
            exact hw
          let A : Finset (Fin W) := Finset.univ.filter (fun x => embW x ∈ E)
          have hA_map : A.map embW = E.filter (fun y => ¬ y.val < 3) := by
            ext y
            simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            constructor
            · rintro ⟨x, hxE, rfl⟩; exact ⟨hxE, hembW_ge3 x⟩
            · rintro ⟨hyE, hy3⟩
              have hlt : y.val - 3 < W := by have := y.isLt; omega
              have heq : embW ⟨y.val - 3, hlt⟩ = y :=
                Fin.ext (by rw [hembW_val]; dsimp only; omega)
              exact ⟨⟨y.val - 3, hlt⟩, heq.symm ▸ hyE, heq⟩
          have hE_eq : insert v (A.map embW) = E := by
            rw [hA_map]
            ext y
            simp only [Finset.mem_insert, Finset.mem_filter]
            constructor
            · rintro (rfl | ⟨hyE, _⟩); exact hvE; exact hyE
            · intro hyE
              by_cases hlt : y.val < 3
              · have hyv : y ∈ ({v} : Finset (Fin n)) := hsing ▸ Finset.mem_filter.2 ⟨hyE, hlt⟩
                exact Or.inl (Finset.mem_singleton.1 hyv)
              · exact Or.inr ⟨hyE, hlt⟩
          have hA_card : A.card = r - 1 := by
            have hpart := Finset.card_filter_add_card_filter_not (s := E) (p := fun y => y.val < 3)
            rw [hcard1, ← hA_map, Finset.card_map, hEc] at hpart
            omega
          have hv01_cases : v = v0 ∨ v = v1 := by
            have : v.val = 0 ∨ v.val = 1 := by omega
            rcases this with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases hv01_cases with rfl | rfl
          · exact Or.inl (Or.inr ⟨A, hA_card, hE_eq⟩)
          · exact Or.inr ⟨A, hA_card, hE_eq⟩
      · rintro ((⟨h, _⟩ | ⟨A, hAc, rfl⟩) | ⟨A, hAc, rfl⟩)
        · exact h
        · simp only [A1, starTwoFamily, Finset.mem_filter, Finset.mem_powersetCard_univ]
          refine ⟨?_, v0, Finset.mem_insert_self _ _, hv0_lt2⟩
          rw [Finset.card_insert_of_notMem (hv_not_map v0 hv0_lt3 A), Finset.card_map, hAc]; omega
        · simp only [A1, starTwoFamily, Finset.mem_filter, Finset.mem_powersetCard_univ]
          refine ⟨?_, v1, Finset.mem_insert_self _ _, hv1_lt2⟩
          rw [Finset.card_insert_of_notMem (hv_not_map v1 hv1_lt3 A), Finset.card_map, hAc]; omega
    have hfilt_ins : ∀ (v : Fin n) (hv : v.val < 3) (A : Finset (Fin W)),
        (insert v (A.map embW)).filter (fun x => x.val < 3) = {v} := by
      intro v hv A
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨y, _, rfl⟩, hx3⟩
        · rfl
        · have := hembW_ge3 y; omega
      · rintro rfl; exact ⟨Or.inl rfl, hv⟩
    have hd_ge2 : ∀ (v : Fin n) (hv : v.val < 3), Disjoint A1_ge2 (UX.map (insW v hv)) := by
      intro v hv
      rw [Finset.disjoint_left]
      intro E h1 h2
      rcases Finset.mem_map.1 h2 with ⟨A, _, rfl⟩
      have hc2 := (Finset.mem_filter.1 h1).2
      rw [hinsW_apply v hv A, hfilt_ins v hv A, Finset.card_singleton] at hc2
      omega
    have hd_01 : Disjoint T₀ T₁ := by
      rw [Finset.disjoint_left]
      intro E h1 h2
      rcases Finset.mem_map.1 h1 with ⟨A, _, rfl⟩
      rcases Finset.mem_map.1 h2 with ⟨B, _, heq⟩
      have h0 := hfilt_ins v0 hv0_lt3 A
      have h1' := hfilt_ins v1 hv1_lt3 B
      rw [hinsW_apply v1 hv1_lt3 B, hinsW_apply v0 hv0_lt3 A] at heq
      rw [heq] at h1'
      have hsing : ({v0} : Finset (Fin n)) = {v1} := h0.symm.trans h1'
      exact hv01 (Finset.singleton_injective hsing)
    rw [hA1_eq, card_union_three_disjoint (hd_ge2 v0 hv0_lt3) (hd_ge2 v1 hv1_lt3) hd_01,
      Finset.card_map, Finset.card_map]
    have hUX_card : UX.card = Nat.choose W (r - 1) := by
      simp [UX, Finset.card_powersetCard]
    omega
  -- Step 2: Double-count over all ordered pairwise-disjoint triples `(A₀, A₁, A₂)` in `UX`!
  let Triples := ((UX ×ˢ UX) ×ˢ UX).filter
    (fun t => Disjoint t.1.1 t.1.2 ∧ Disjoint t.1.1 t.2 ∧ Disjoint t.1.2 t.2)
  let c : ℕ := Nat.choose (2 * r - 1) (r - 1) * Nat.choose r (r - 1)
  have hc_pos : 0 < c := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  -- Count triples with fixed first slot `A ∈ S` (`S ⊆ UX`) = `S.card * c`!
  have hslot_count : ∀ (S : Finset (Finset (Fin W))), S ⊆ UX →
      (Triples.filter (fun t => t.1.1 ∈ S)).card = S.card * c := by
    intro S hS
    let pairsCompl (A : Finset (Fin W)) :=
      (((Finset.univ : Finset (Fin W)) \ A).powersetCard (r - 1)).biUnion (fun B =>
        ((((Finset.univ : Finset (Fin W)) \ A) \ B).powersetCard (r - 1)).map
          ⟨fun C => ((A, B), C), fun _ _ h => (Prod.mk.inj h).2⟩)
    have hbij : Triples.filter (fun t => t.1.1 ∈ S) = S.biUnion pairsCompl := by
      ext ⟨⟨A, B⟩, C⟩
      simp only [Triples, pairsCompl, UX, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_powersetCard, Finset.subset_sdiff, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨⟨⟨_, hcB⟩, hcC⟩, hdAB, hdAC, hdBC⟩, hAS⟩
        exact ⟨A, hAS, B, ⟨hdAB.symm, hcB⟩, C, ⟨⟨hdAC.symm, hdBC.symm⟩, hcC⟩, rfl⟩
      · rintro ⟨A', hA'S, B', ⟨hdBA, hcB⟩, C', ⟨⟨hdCA, hdCB⟩, hcC⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨hAB, rfl⟩
        rcases Prod.mk.inj hAB with ⟨rfl, rfl⟩
        have hcA : A'.card = r - 1 := (Finset.mem_powersetCard.1 (hS hA'S)).2
        exact ⟨⟨⟨⟨hcA, hcB⟩, hcC⟩, hdBA.symm, hdCA.symm, hdCB.symm⟩, hA'S⟩
    have hdisj_S : (S : Set (Finset (Fin W))).PairwiseDisjoint pairsCompl := by
      intro A₁ _ A₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [pairsCompl, Finset.mem_biUnion, Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, _, _, rfl⟩
      rcases hp2 with ⟨_, _, _, _, heq⟩
      exact hne (Prod.mk.inj (Prod.mk.inj heq).1).1.symm
    rw [hbij, Finset.card_biUnion hdisj_S]
    have hconst : ∀ A ∈ S, (pairsCompl A).card = c := by
      intro A hA
      have hcA : A.card = r - 1 := (Finset.mem_powersetCard.1 (hS hA)).2
      have hsA : ((Finset.univ : Finset (Fin W)) \ A).card = 2 * r - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hcA]
        dsimp only [W]; omega
      have hdisj_B : ((((Finset.univ : Finset (Fin W)) \ A).powersetCard (r - 1)) :
          Set (Finset (Fin W))).PairwiseDisjoint (fun B =>
            ((((Finset.univ : Finset (Fin W)) \ A) \ B).powersetCard (r - 1)).map
              ⟨fun C => ((A, B), C), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        intro B₁ _ B₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_map.1 hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.1 hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj (Prod.mk.inj heq).1).2.symm
      rw [Finset.card_biUnion hdisj_B]
      have hconst_B : ∀ B ∈ ((Finset.univ : Finset (Fin W)) \ A).powersetCard (r - 1),
          (((((Finset.univ : Finset (Fin W)) \ A) \ B).powersetCard (r - 1)).map
            ⟨fun C => ((A, B), C), fun _ _ h => (Prod.mk.inj h).2⟩).card =
          Nat.choose r (r - 1) := by
        intro B hB
        rcases Finset.mem_powersetCard.1 hB with ⟨hBsub, hcB⟩
        have hsB : (((Finset.univ : Finset (Fin W)) \ A) \ B).card = r := by
          rw [Finset.card_sdiff_of_subset hBsub, hsA, hcB]; omega
        rw [Finset.card_map, Finset.card_powersetCard, hsB]
      rw [Finset.sum_congr rfl hconst_B, Finset.sum_const, smul_eq_mul,
        Finset.card_powersetCard, hsA]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hTriples_card : Triples.card = Nat.choose W (r - 1) * c := by
    have hall : Triples.filter (fun t => t.1.1 ∈ UX) = Triples :=
      Finset.filter_true_of_mem fun t ht => (Finset.mem_product.1 (Finset.mem_product.1
        (Finset.mem_filter.1 ht).1).1).1
    have h := hslot_count UX (Finset.Subset.refl UX)
    rw [hall] at h
    have hUX : UX.card = Nat.choose W (r - 1) := by simp [UX, Finset.card_powersetCard]
    rw [hUX] at h
    exact h
  have hslot0 : (Triples.filter (fun t => t.1.1 ∈ H₀)).card = H₀.card * c :=
    hslot_count H₀ (Finset.filter_subset _ _)
  have hslot1 : (Triples.filter (fun t => t.1.2 ∈ H₁)).card = H₁.card * c := by
    have hswap : (Triples.filter (fun t => t.1.2 ∈ H₁)).card =
        (Triples.filter (fun t => t.1.1 ∈ H₁)).card := by
      apply Finset.card_bij (fun t _ => ((t.1.2, t.1.1), t.2))
      · rintro ⟨⟨A, B⟩, C⟩ ht
        simp only [Triples, Finset.mem_filter, Finset.mem_product] at ht ⊢
        exact ⟨⟨⟨⟨ht.1.1.1.2, ht.1.1.1.1⟩, ht.1.1.2⟩, ht.1.2.1.symm, ht.1.2.2.2, ht.1.2.2.1⟩, ht.2⟩
      · rintro ⟨⟨A₁, B₁⟩, C₁⟩ _ ⟨⟨A₂, B₂⟩, C₂⟩ _ h; cases h; rfl
      · rintro ⟨⟨A, B⟩, C⟩ ht
        refine ⟨((B, A), C), ?_, rfl⟩
        simp only [Triples, Finset.mem_filter, Finset.mem_product] at ht ⊢
        exact ⟨⟨⟨⟨ht.1.1.1.2, ht.1.1.1.1⟩, ht.1.1.2⟩, ht.1.2.1.symm, ht.1.2.2.2, ht.1.2.2.1⟩, ht.2⟩
    rw [hswap]
    exact hslot_count H₁ (Finset.filter_subset _ _)
  have hslot2 : (Triples.filter (fun t => t.2 ∈ H₂)).card = H₂.card * c := by
    have hswap : (Triples.filter (fun t => t.2 ∈ H₂)).card =
        (Triples.filter (fun t => t.1.1 ∈ H₂)).card := by
      apply Finset.card_bij (fun t _ => ((t.2, t.1.2), t.1.1))
      · rintro ⟨⟨A, B⟩, C⟩ ht
        simp only [Triples, Finset.mem_filter, Finset.mem_product] at ht ⊢
        exact ⟨⟨⟨⟨ht.1.1.2, ht.1.1.1.2⟩, ht.1.1.1.1⟩, ht.1.2.2.2.symm, ht.1.2.2.1.symm, ht.1.2.1.symm⟩, ht.2⟩
      · rintro ⟨⟨A₁, B₁⟩, C₁⟩ _ ⟨⟨A₂, B₂⟩, C₂⟩ _ h; cases h; rfl
      · rintro ⟨⟨A, B⟩, C⟩ ht
        refine ⟨((C, B), A), ?_, rfl⟩
        simp only [Triples, Finset.mem_filter, Finset.mem_product] at ht ⊢
        exact ⟨⟨⟨⟨ht.1.1.2, ht.1.1.1.2⟩, ht.1.1.1.1⟩, ht.1.2.2.2.symm, ht.1.2.2.1.symm, ht.1.2.1.symm⟩, ht.2⟩
    rw [hswap]
    exact hslot_count H₂ (Finset.filter_subset _ _)
  -- Weight of each triple is `≤ 2`!
  let wt (t : (Finset (Fin W) × Finset (Fin W)) × Finset (Fin W)) : ℕ :=
    (if t.1.1 ∈ H₀ then 1 else 0) + (if t.1.2 ∈ H₁ then 1 else 0) + (if t.2 ∈ H₂ then 1 else 0)
  have hwt_le2 : ∀ t ∈ Triples, wt t ≤ 2 := by
    rintro ⟨⟨A₀, A₁⟩, A₂⟩ ht
    simp only [Triples, Finset.mem_filter] at ht
    by_cases h0 : A₀ ∈ H₀ <;> by_cases h1 : A₁ ∈ H₁ <;> by_cases h2 : A₂ ∈ H₂
    · exfalso; exact hno3 A₀ h0 A₁ h1 A₂ h2 ht.2.1 ht.2.2.1 ht.2.2.2
    all_goals dsimp only [wt]; simp [h0, h1, h2]
  -- Step 3: Prove there EXISTS a triple with `wt t < 2` using the explicit odd `(2r - 1)`-cycle!
  have hex_lt2 : ∃ t ∈ Triples, wt t < 2 := by
    by_contra hnone
    push Not at hnone
    have hall_eq2 : ∀ t ∈ Triples, wt t = 2 := fun t ht =>
      le_antisymm (hwt_le2 t ht) (hnone t ht)
    -- Exhibit `A* = {0, …, r - 2} ∈ H₂` from `hnonstar` and shiftedness!
    rcases hnonstar with ⟨E, hEF, hEav⟩
    let Astar : Finset (Fin W) := Finset.univ.filter (fun x => x.val < r - 1)
    have hAstar_card : Astar.card = r - 1 := card_filter_val_lt (by dsimp [W]; omega)
    have hAstar_in_H2 : Astar ∈ H₂ := by
      simp only [H₂, H, UX, Finset.mem_filter, Finset.mem_powersetCard_univ]
      refine ⟨hAstar_card, ?_⟩
      have hdown := (isShifted_iff_gale_downward F).1 hSh
      apply hdown (insert v2 (Astar.map embW)) E hEF
      rw [galeLe_iff_prefixCount]
      refine ⟨?_, fun m => ?_⟩
      · rw [Finset.card_insert_of_notMem (hv_not_map v2 hv2_lt3 Astar),
          Finset.card_map, hAstar_card, hU E hEF]; omega
      · -- `insert v2 (Astar.map embW) = {2, 3, …, r + 1}` has maximum possible prefix count among `{0,1}`-avoiders!
        have heq_int : insert v2 (Astar.map embW) =
            (Finset.univ : Finset (Fin n)).filter (fun y => 2 ≤ y.val ∧ y.val < r + 2) := by
          ext y
          simp only [Astar, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Fin.ext_iff]
          constructor
          · rintro (hy2 | ⟨x, hxlt, hxy⟩)
            · dsimp [v2] at hy2; omega
            · rw [hembW_val] at hxy; omega
          · rintro ⟨hy1, hy2⟩
            by_cases h2 : y.val = 2
            · exact Or.inl (by dsimp [v2]; omega)
            · right
              refine ⟨⟨y.val - 3, by dsimp [W]; omega⟩, by dsimp only; omega, ?_⟩
              rw [hembW_val]; dsimp only; omega
        rw [heq_int]
        unfold prefixCount
        by_cases hm2 : m ≤ 2
        · have hempty : E.filter (fun x => x.val < m) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hx; have := hEav x hx; omega
          rw [hempty, Finset.card_empty]; exact Nat.zero_le _
        · by_cases hmr : m ≤ r + 2
          · have hsubE : E.filter (fun x => x.val < m) ⊆
                (Finset.univ : Finset (Fin n)).filter (fun y => 2 ≤ y.val ∧ y.val < m) := by
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact ⟨hEav x hx.1, hx.2⟩
            have heq_f : ((Finset.univ : Finset (Fin n)).filter (fun y => 2 ≤ y.val ∧ y.val < r + 2)).filter
                (fun y => y.val < m) =
                (Finset.univ : Finset (Fin n)).filter (fun y => 2 ≤ y.val ∧ y.val < m) := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rw [heq_f]; exact Finset.card_le_card hsubE
          · have heq_f : ((Finset.univ : Finset (Fin n)).filter (fun y => 2 ≤ y.val ∧ y.val < r + 2)).filter
                (fun y => y.val < m) =
                (Finset.univ : Finset (Fin n)).filter (fun y => 2 ≤ y.val ∧ y.val < r + 2) := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rw [heq_f, card_filter_val_Ico (by omega) (by omega)]
            calc
              (E.filter (fun x => x.val < m)).card ≤ E.card := Finset.card_filter_le _ _
              _ = r := hU E hEF
              _ = r + 2 - 2 := by omega
    -- Explicit odd `(2r - 1)`-cycle `D k` inside `U = {r - 1, …, 3r - 3}`!
    let M := 2 * r - 1
    have hmod_dvd : ∀ x y : ℕ, x ≤ y → x % M = y % M → M ∣ y - x := by
      intro x y hxy hmod
      refine ⟨y / M - x / M, ?_⟩
      have hx := Nat.div_add_mod x M
      have hy := Nat.div_add_mod y M
      have hq : x / M ≤ y / M := Nat.div_le_div_right hxy
      rw [Nat.mul_sub_left_distrib]
      omega
    let D (k : ℕ) : Finset (Fin W) :=
      (Finset.univ : Finset (Fin (r - 1))).image (fun j =>
        ⟨(r - 1) + ((k * (r - 1) + j.val) % M), by
          have hmod : (k * (r - 1) + j.val) % M < M := Nat.mod_lt _ (by dsimp [M]; omega)
          dsimp [W, M] at hmod ⊢; omega⟩)
    have hD_card : ∀ k, (D k).card = r - 1 := by
      intro k
      rw [Finset.card_image_of_injective]
      · simp
      · intro j₁ j₂ heq
        have hv : (k * (r - 1) + j₁.val) % M = (k * (r - 1) + j₂.val) % M := by
          have h := congrArg Fin.val heq; dsimp only at h; omega
        have h1 := j₁.isLt; have h2 := j₂.isLt
        have hmod : ∀ a b, a < r - 1 → b < r - 1 →
            (k * (r - 1) + a) % M = (k * (r - 1) + b) % M → a = b := by
          intro a b ha hb hmod
          by_contra hne
          wlog hab : a < b generalizing a b
          · exact this b a hb ha hmod.symm (Ne.symm hne) (by omega)
          have hdvd : M ∣ (k * (r - 1) + b) - (k * (r - 1) + a) :=
            hmod_dvd _ _ (by omega) hmod
          have hsub : (k * (r - 1) + b) - (k * (r - 1) + a) = b - a := by omega
          rw [hsub] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd
          dsimp [M] at hle; omega
        exact Fin.ext (hmod j₁.val j₂.val h1 h2 hv)
    have hD_mem_UX : ∀ k, D k ∈ UX := fun k => Finset.mem_powersetCard_univ.2 (hD_card k)
    have hAstar_disj_D : ∀ k, Disjoint Astar (D k) := by
      intro k
      rw [Finset.disjoint_left]
      intro x hxA hxD
      simp only [Astar, D, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hxA hxD
      rcases hxD with ⟨j, rfl⟩
      dsimp only at hxA; omega
    have hD_step_disj : ∀ k, Disjoint (D k) (D (k + 1)) := by
      intro k
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [D, Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with ⟨j₁, rfl⟩
      rcases hx2 with ⟨j₂, heq⟩
      have hv : (k * (r - 1) + j₁.val) % M = ((k + 1) * (r - 1) + j₂.val) % M := by
        have h := congrArg Fin.val heq; dsimp only at h; omega
      have h1 := j₁.isLt; have h2 := j₂.isLt
      have hge : k * (r - 1) + j₁.val < (k + 1) * (r - 1) + j₂.val := by
        have : (k + 1) * (r - 1) = k * (r - 1) + (r - 1) := by ring
        omega
      have hdvd : M ∣ ((k + 1) * (r - 1) + j₂.val) - (k * (r - 1) + j₁.val) :=
        hmod_dvd _ _ (by omega) hv
      have hdiff_pos : 0 < ((k + 1) * (r - 1) + j₂.val) - (k * (r - 1) + j₁.val) := by omega
      have hdiff_lt : ((k + 1) * (r - 1) + j₂.val) - (k * (r - 1) + j₁.val) < M := by
        have : (k + 1) * (r - 1) = k * (r - 1) + (r - 1) := by ring
        dsimp [M]; omega
      have hle := Nat.le_of_dvd hdiff_pos hdvd
      omega
    have hD_period : D M = D 0 := by
      ext x
      simp only [D, Finset.mem_image, Finset.mem_univ, true_and, Nat.zero_mul, Nat.zero_add]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨j, Fin.ext ?_⟩
        dsimp only
        rw [Nat.mul_add_mod_self_left]
      · rintro ⟨j, rfl⟩
        refine ⟨j, Fin.ext ?_⟩
        dsimp only
        rw [Nat.mul_add_mod_self_left]
    -- Alternating sum around the odd cycle `D 0, D 1, …, D M = D 0`!
    let h (X : Finset (Fin W)) : ℕ := (if X ∈ H₀ then 1 else 0) + (if X ∈ H₁ then 1 else 0)
    have hh_step : ∀ k, h (D k) + h (D (k + 1)) = 2 := by
      intro k
      have ht1 : ((D k, D (k + 1)), Astar) ∈ Triples := by
        simp only [Triples, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hD_mem_UX k, hD_mem_UX (k + 1)⟩, Finset.mem_powersetCard_univ.2 hAstar_card⟩,
          hD_step_disj k, (hAstar_disj_D k).symm, (hAstar_disj_D (k + 1)).symm⟩
      have ht2 : ((D (k + 1), D k), Astar) ∈ Triples := by
        simp only [Triples, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hD_mem_UX (k + 1), hD_mem_UX k⟩, Finset.mem_powersetCard_univ.2 hAstar_card⟩,
          (hD_step_disj k).symm, (hAstar_disj_D (k + 1)).symm, (hAstar_disj_D k).symm⟩
      have hw1 := hall_eq2 _ ht1
      have hw2 := hall_eq2 _ ht2
      dsimp only [wt, h] at hw1 hw2 ⊢
      simp only [hAstar_in_H2, ↓reduceIte] at hw1 hw2
      omega
    have hh_alt : ∀ k, h (D k) = if k % 2 = 0 then h (D 0) else 2 - h (D 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := hh_step k
        have hle2 : h (D 0) ≤ 2 := by dsimp [h]; split <;> split <;> omega
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          simp only [hk, ↓reduceIte] at ih; simp only [hk1, ↓reduceIte]; omega
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp only [hk, ↓reduceIte] at ih; simp only [hk1, ↓reduceIte]; omega
    have hM_odd : M % 2 ≠ 0 := by change (2 * r - 1) % 2 ≠ 0; omega
    have hD0_eq : h (D 0) = 2 - h (D 0) := by
      have h1 := hh_alt M
      rw [hD_period] at h1
      simp only [hM_odd, ↓reduceIte] at h1
      exact h1
    have hD0_one : h (D 0) = 1 := by omega
    have hD1_one : h (D 1) = 1 := by
      have h01 := hh_step 0
      simp only [Nat.zero_add] at h01
      omega
    have hD0_not_H1 : D 0 ∉ H₁ := by
      intro hin
      have hin0 : D 0 ∈ H₀ := hH10 hin
      dsimp only [h] at hD0_one; simp [hin, hin0] at hD0_one
    have hD1_not_H2 : D 1 ∉ H₂ := by
      intro hin
      have hin1 : D 1 ∈ H₁ := hH21 hin
      have hin0 : D 1 ∈ H₀ := hH10 hin1
      dsimp only [h] at hD1_one; simp [hin1, hin0] at hD1_one
    -- Contradiction on triple `(Astar, D 0, D 1)`!
    have ht_bad : ((Astar, D 0), D 1) ∈ Triples := by
      simp only [Triples, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨Finset.mem_powersetCard_univ.2 hAstar_card, hD_mem_UX 0⟩, hD_mem_UX 1⟩,
        hAstar_disj_D 0, hAstar_disj_D 1, hD_step_disj 0⟩
    have hw_bad := hall_eq2 _ ht_bad
    have hAstar_in_H0 : Astar ∈ H₀ := hH10 (hH21 hAstar_in_H2)
    dsimp only [wt] at hw_bad
    simp [hAstar_in_H0, hD0_not_H1, hD1_not_H2] at hw_bad
  -- Step 4: Conclude `(H₀.card + H₁.card + H₂.card) * c < 2 * C(W, r - 1) * c`!
  have hsum_eq : (H₀.card + H₁.card + H₂.card) * c = ∑ t ∈ Triples, wt t := by
    have h1 : (H₀.card + H₁.card + H₂.card) * c =
        (Triples.filter (fun t => t.1.1 ∈ H₀)).card +
        (Triples.filter (fun t => t.1.2 ∈ H₁)).card +
        (Triples.filter (fun t => t.2 ∈ H₂)).card := by
      rw [hslot0, hslot1, hslot2]; ring
    rw [h1]
    simp only [wt, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
  have hsum_lt : ∑ t ∈ Triples, wt t < ∑ _t ∈ Triples, 2 :=
    Finset.sum_lt_sum hwt_le2 hex_lt2
  have hsum_rhs : ∑ _t ∈ Triples, 2 = (2 * Nat.choose W (r - 1)) * c := by
    rw [Finset.sum_const, smul_eq_mul, hTriples_card]; ring
  rw [← hsum_eq, hsum_rhs] at hsum_lt
  have hH_lt : H₀.card + H₁.card + H₂.card < 2 * Nat.choose W (r - 1) :=
    Nat.lt_of_mul_lt_mul_right hsum_lt
  have hge2_le : F_ge2.card ≤ A1_ge2.card := Finset.card_le_card hFge2_sub
  change F.card < A1.card
  rw [hF_card_decomp, hA1_card_decomp]
  omega

end ErdosMatching5.StrictCoverThree
