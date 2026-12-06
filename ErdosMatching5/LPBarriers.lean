/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosMatching5.AllRAndRefutation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Tactic

/-!
# Pure-Kernel All-`r` Fractional LP Barrier Theorems (`LP_KR` & `J(F) ≥ 2` Cone-LP)

Upgrades Draft 1 Section 4.3 into unconditional pure-kernel Lean 4 theorems:

1. **Raney Forced-Zero Family `raneyZeroFamily r` & Exact Raney Cycle Lemma (`raneyZeroFamily_card`):**
   - `raneyZeroFamily r` consists of all `r`-subsets `E` of `Fin (3r + 1)` satisfying
     `3 * prefixCount E m ≤ m` for all `m ≤ 3r + 1` (equivalently `e_i ≥ 3i + 2` in 0-indexed
     sorted order, whose principal Gale downset already contains a 3-matching via
     `gale_hall_packing_iff`).
   - Proves the exact Fuss–Catalan identity `(r + 1) * (raneyZeroFamily r).card = C(3r + 1, r)`
     via Raney's (1960) cyclic-shift lemma on `Fin (3r + 2)` (showing every `r`-subset has
     exactly 2 strictly-positive cyclic rotations).
2. **Half-Integral Raney–Star LP Barrier (`m1-report.md` Theorem 4A, ALL `r ≥ 4`):**
   - Defines `raneyStarWeight r E ∈ {0, 1/2, 1}` (`1` if `0 ∈ E`, `0` if `E ∈ raneyZeroFamily r`,
     `1/2` otherwise).
   - Proves unconditional feasibility for `LP_KR` for all `r ≥ 2`: `[0, 1]` bounds, Gale
     antitonicity, Raney forced zeros, all 3-matching cuts, and all `3r + 1` Kleitman
     `(3r)`-subuniverse clique cuts.
   - Proves the exact total weight `r(2r + 1) / ((r + 1)(3r + 1)) * C(3r + 1, r)` and exact
     surplus `(r^2 - 3r - 1) / (3(r + 1)(3r + 1)) * C(3r + 1, r) > 0` for **every `r ≥ 4`**,
     explaining why plain Kleitman + Raney LP duals close at `r = 2, 3` yet fail permanently
     from `r = 4` onward.
3. **Universal Parity-Free Linear-Ramp Cone-LP Barrier (`AS6` Theorem 3.2, ALL `r ≥ 7`):**
   - Defines `linearRampWeight r E = ((prefixCount E (2r + 2) - 2) / (r - 2))` outside
     `raneyZeroFamily r ∪ {prefixCount ≤ 2}`, `0` inside.
   - Proves universal `J(F) ≥ 2` cone feasibility for **all `r ≥ 3`**: `[0, 1]` bounds,
     `y E = 1` on EVERY `E ⊆ {0, …, 2r + 1}` (hence `y B = y C = 1` simultaneously for EVERY
     2-partition `B ⊔ C = {2, …, 2r + 1}`), Gale antitonicity, Raney forced zeros, all
     3-matching cuts, and all `3r + 1` Kleitman subuniverse cuts.
   - Proves the exact analytic overshoot for all `r ≥ 8` AND sharp `r = 7` overshoot, establishing
     `∑ linearRampWeight r E > |A_1(3r + 1, r)|` for **every `r ≥ 7`** with zero parity gaps.
-/

@[expose] public section

namespace ErdosMatching5

/-! ## 1. Raney Forced-Zero Family & Exact Raney Cycle Lemma -/

/-- The Raney forced-zero family `Z_r ⊆ C(Fin (3r + 1), r)`: sets satisfying
`3 * prefixCount E m ≤ m` for every `m ≤ 3r + 1` (equivalently `e_i ≥ 3i + 2` in 0-indexed
sorted order). -/
def raneyZeroFamily (r : ℕ) : Finset (Finset (Fin (3 * r + 1))) :=
  ((Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r).filter
    (fun E => ∀ m : Fin (3 * r + 2), 3 * prefixCount E m.val ≤ m.val)

theorem mem_raneyZeroFamily_iff {r : ℕ} (E : Finset (Fin (3 * r + 1))) :
    E ∈ raneyZeroFamily r ↔ E.card = r ∧ ∀ m : ℕ, m ≤ 3 * r + 1 → 3 * prefixCount E m ≤ m := by
  simp only [raneyZeroFamily, Finset.mem_filter, Finset.mem_powersetCard_univ]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h m hm
    exact h ⟨m, by omega⟩
  · intro h m
    exact h m.val (by omega)

/-- Characterization of `raneyZeroFamily r` in sorted coordinates (`e_i ≥ 3i + 2` in 0-indexed
`Fin (3r + 1)`, i.e. `e_k ≥ 3k` in 1-indexed `[3r + 1]`). -/
theorem mem_raneyZeroFamily_iff_orderEmb {r : ℕ} (E : Finset (Fin (3 * r + 1))) :
    E ∈ raneyZeroFamily r ↔
      ∃ h : E.card = r, ∀ i : Fin r, 3 * i.val + 2 ≤ (E.orderEmbOfFin h i).val := by
  rw [mem_raneyZeroFamily_iff]
  constructor
  · rintro ⟨hcard, hpref⟩
    refine ⟨hcard, fun i => ?_⟩
    by_contra hlt
    push Not at hlt
    have hlt' : (E.orderEmbOfFin rfl ⟨i.val, by omega⟩).val < 3 * i.val + 2 := by
      have heq := orderEmbOfFin_eq_of_val_eq E rfl hcard ⟨i.val, by omega⟩ i rfl
      rw [heq]; exact hlt
    have h1 := (orderEmbOfFin_lt_iff_prefixCount E ⟨i.val, by omega⟩ (3 * i.val + 2)).1 hlt'
    change i.val + 1 ≤ prefixCount E (3 * i.val + 2) at h1
    have h2 := hpref (3 * i.val + 2) (by omega)
    omega
  · rintro ⟨hcard, hord⟩
    refine ⟨hcard, fun m hm => ?_⟩
    by_cases h0 : prefixCount E m = 0
    · omega
    · let c := prefixCount E m
      have hc_le : c ≤ r := hcard ▸ prefixCount_le_card E m
      have hc_pos : 1 ≤ c := by omega
      let i : Fin r := ⟨c - 1, by omega⟩
      let iE : Fin E.card := ⟨c - 1, by omega⟩
      have h1 : (E.orderEmbOfFin rfl iE).val < m :=
        (orderEmbOfFin_lt_iff_prefixCount E iE m).2 (by change c - 1 + 1 ≤ c; omega)
      have heq := orderEmbOfFin_eq_of_val_eq E rfl hcard iE i rfl
      rw [heq] at h1
      have h2 := hord i
      change 3 * (c - 1) + 2 ≤ (E.orderEmbOfFin hcard i).val at h2
      omega

/-- `raneyZeroFamily r` is an upper set under the Gale order. -/
theorem raneyZeroFamily_gale_upward {r : ℕ} {D E : Finset (Fin (3 * r + 1))}
    (hD : D ∈ raneyZeroFamily r) (hDE : GaleLe D E) :
    E ∈ raneyZeroFamily r := by
  rw [mem_raneyZeroFamily_iff] at hD ⊢
  rw [galeLe_iff_prefixCount] at hDE
  refine ⟨hDE.1.symm.trans hD.1, fun m hm => ?_⟩
  have := hD.2 m hm
  have := hDE.2 m
  omega

/-- No Raney forced-zero set contains vertex `0`. -/
theorem raneyZeroFamily_not_mem_zero {r : ℕ} {E : Finset (Fin (3 * r + 1))}
    (hE : E ∈ raneyZeroFamily r) :
    (⟨0, by omega⟩ : Fin (3 * r + 1)) ∉ E := by
  intro h0
  have h1 := ((mem_raneyZeroFamily_iff E).1 hE).2 1 (by omega)
  have hpos : 1 ≤ prefixCount E 1 := by
    unfold prefixCount
    exact Finset.card_pos.2 ⟨⟨0, by omega⟩, Finset.mem_filter.2 ⟨h0, by change 0 < 1; omega⟩⟩
  omega

/-- Every Raney forced-zero set is excluded from every left-shifted `r`-uniform `NoThreeMatching`
family on `Fin (3r + 1)` (proved directly via `gale_hall_packing_iff`). -/
theorem raneyZeroFamily_not_mem_of_shifted {r : ℕ}
    {F : Finset (Finset (Fin (3 * r + 1)))}
    (hSh : IsShifted F) (hN : NoThreeMatching F)
    {E : Finset (Fin (3 * r + 1))} (hE : E ∈ raneyZeroFamily r) :
    E ∉ F := by
  intro hEF
  rcases (mem_raneyZeroFamily_iff E).1 hE with ⟨hEcard, hpref⟩
  have hpack := (gale_hall_packing_iff (n := 3 * r + 1) (s := 3) (r := r) (by omega)
    (fun _ => E) (fun _ => hEcard)).2 (by
      intro m _ hm
      have h1 := hpref m (by omega)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact h1)
  rcases hpack with ⟨A, hAgale, hAdisj, _⟩
  have hmem : ∀ q : Fin 3, A q ∈ F := fun q =>
    (isShifted_iff_gale_downward F).1 hSh (A q) E hEF (hAgale q)
  exact hN ⟨A 0, hmem 0, A 1, hmem 1, A 2, hmem 2,
    hAdisj (by decide), hAdisj (by decide), hAdisj (by decide)⟩

/-- Cyclic step weight on `Fin (3r + 2)`: `-2` inside `S`, `+1` outside `S`. -/
def raneyStep {r : ℕ} (S : Finset (Fin (3 * r + 2))) (k : ℕ) : ℤ :=
  if (⟨k % (3 * r + 2), Nat.mod_lt k (by omega)⟩ : Fin (3 * r + 2)) ∈ S then -2 else 1

/-- Prefix walk sum `∑_{u < t} raneyStep S u` for Raney's Cycle Lemma. -/
def raneyWalk {r : ℕ} (S : Finset (Fin (3 * r + 2))) (t : ℕ) : ℤ :=
  ∑ u ∈ Finset.range t, raneyStep S u

/-- Periodicity of `raneyWalk`: advancing by one full period `3r + 2` increases the walk by `+2`
whenever `S.card = r`. -/
theorem raneyWalk_add_period {r : ℕ} {S : Finset (Fin (3 * r + 2))} (hS : S.card = r) (t : ℕ) :
    raneyWalk S (t + (3 * r + 2)) = raneyWalk S t + 2 := by
  let N := 3 * r + 2
  have hsplit : raneyWalk S (t + N) = raneyWalk S t + ∑ u ∈ Finset.Ico t (t + N), raneyStep S u := by
    unfold raneyWalk
    have hdisj : Disjoint (Finset.range t) (Finset.Ico t (t + N)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    have hunion : Finset.range (t + N) = Finset.range t ∪ Finset.Ico t (t + N) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hunion, Finset.sum_union hdisj]
  rw [hsplit]
  congr 1
  have hbij : ∑ u ∈ Finset.Ico t (t + N), raneyStep S u =
      ∑ x : Fin N, (if x ∈ S then (-2 : ℤ) else 1) := by
    refine Finset.sum_bij (fun u _ => (⟨u % N, Nat.mod_lt u (by omega)⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [Finset.mem_Ico] at hu₁ hu₂
      have hmod : u₁ % N = u₂ % N := congrArg Fin.val heq
      have hdiv : u₁ = N * (u₁ / N) + u₁ % N := (Nat.div_add_mod u₁ N).symm
      have hdiv2 : u₂ = N * (u₂ / N) + u₂ % N := (Nat.div_add_mod u₂ N).symm
      have hq : u₁ / N = u₂ / N := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : N * (u₁ / N) + N ≤ N * (u₂ / N) := by
            have h1 : u₁ / N + 1 ≤ u₂ / N := hlt
            calc N * (u₁ / N) + N = N * (u₁ / N + 1) := by ring
              _ ≤ N * (u₂ / N) := Nat.mul_le_mul_left N h1
          omega
        · have : N * (u₂ / N) + N ≤ N * (u₁ / N) := by
            have h1 : u₂ / N + 1 ≤ u₁ / N := hgt
            calc N * (u₂ / N) + N = N * (u₂ / N + 1) := by ring
              _ ≤ N * (u₁ / N) := Nat.mul_le_mul_left N h1
          omega
      rw [hdiv, hdiv2, hq, hmod]
    · intro x _
      let q := t / N
      let rem := t % N
      have ht_eq : N * q + rem = t := Nat.div_add_mod t N
      have hrem : rem < N := Nat.mod_lt t (by omega)
      by_cases hx : rem ≤ x.val
      · refine ⟨N * q + x.val, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
        ext; dsimp only; rw [Nat.mul_comm]; exact Nat.mul_add_mod_of_lt x.isLt
      · refine ⟨N * (q + 1) + x.val, Finset.mem_Ico.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩
        ext; dsimp only; rw [Nat.mul_comm]; exact Nat.mul_add_mod_of_lt x.isLt
    · intro u _; rfl
  rw [hbij]
  have hsum_val : (∑ x : Fin N, if x ∈ S then (-2 : ℤ) else 1) =
      (N : ℤ) - 3 * (S.card : ℤ) := by
    have hpt : ∀ x : Fin N, (if x ∈ S then (-2 : ℤ) else 1) = 1 - (if x ∈ S then (3 : ℤ) else 0) := by
      intro x; split <;> omega
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      mul_one, Finset.sum_ite_mem, Finset.univ_inter, nsmul_eq_mul]
    ring
  rw [hsum_val, hS]
  dsimp only [N]
  omega

/-- A cyclic starting index `s : Fin (3r + 2)` is *good* for `S` iff every non-empty prefix
sum starting at `s` of length `1 ≤ k ≤ 3r + 2` is strictly positive. -/
def IsGoodStart {r : ℕ} (S : Finset (Fin (3 * r + 2))) (s : Fin (3 * r + 2)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 3 * r + 2 → raneyWalk S s.val < raneyWalk S (s.val + k)

instance {r : ℕ} (S : Finset (Fin (3 * r + 2))) (s : Fin (3 * r + 2)) :
    Decidable (IsGoodStart S s) := by
  unfold IsGoodStart
  exact inferInstanceAs (Decidable (∀ k : ℕ, 1 ≤ k → k ≤ 3 * r + 2 →
    raneyWalk S s.val < raneyWalk S (s.val + k)))

/-- **Raney Cycle Lemma (Exact 2-Good-Starts Theorem):**
Every `r`-subset `S` of `Fin (3r + 2)` has **exact cardinality 2** of good cyclic starting
indices `s : Fin (3r + 2)`. -/
theorem card_goodStarts_eq_two {r : ℕ} {S : Finset (Fin (3 * r + 2))} (hS : S.card = r) :
    ((Finset.univ : Finset (Fin (3 * r + 2))).filter (IsGoodStart S)).card = 2 := by
  let N := 3 * r + 2
  have hNpos : 2 ≤ N := by omega
  have hper : ∀ t : ℕ, raneyWalk S (t + N) = raneyWalk S t + 2 := raneyWalk_add_period hS
  have hstep_val : ∀ t : ℕ, raneyWalk S (t + 1) = raneyWalk S t + raneyStep S t := by
    intro t; simp [raneyWalk, Finset.sum_range_succ]
  -- Minimum walk value on `Finset.range N`
  have hrange_ne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
  rcases Finset.exists_min_image (Finset.range N) (raneyWalk S) hrange_ne with ⟨t₀, ht₀, hmin⟩
  let M : ℤ := raneyWalk S t₀
  let mins : Finset ℕ := (Finset.range N).filter (fun t => raneyWalk S t = M)
  have hmins_ne : mins.Nonempty := ⟨t₀, Finset.mem_filter.2 ⟨ht₀, rfl⟩⟩
  let s₀ : ℕ := mins.max' hmins_ne
  have hs₀_mem : s₀ ∈ mins := Finset.max'_mem mins hmins_ne
  have hs₀_lt : s₀ < N := Finset.mem_range.1 (Finset.mem_filter.1 hs₀_mem).1
  have hs₀_val : raneyWalk S s₀ = M := (Finset.mem_filter.1 hs₀_mem).2
  have hs₀_max : ∀ t < N, raneyWalk S t = M → t ≤ s₀ := fun t ht hval =>
    Finset.le_max' mins t (Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, hval⟩)
  -- `s₀` is good: `∀ 1 ≤ k ≤ N, M < raneyWalk S (s₀ + k)`
  have hs₀_good : ∀ k : ℕ, 1 ≤ k → k ≤ N → M < raneyWalk S (s₀ + k) := by
    intro k hk1 hkN
    by_cases hlt : s₀ + k < N
    · have hge : M ≤ raneyWalk S (s₀ + k) := hmin (s₀ + k) (Finset.mem_range.2 hlt)
      by_contra hle
      have heq : raneyWalk S (s₀ + k) = M := by omega
      have := hs₀_max (s₀ + k) hlt heq
      omega
    · have hu_lt : s₀ + k - N < N := by omega
      have hge : M ≤ raneyWalk S (s₀ + k - N) := hmin (s₀ + k - N) (Finset.mem_range.2 hu_lt)
      have heq : s₀ + k = (s₀ + k - N) + N := by omega
      rw [heq, hper]
      omega
  -- Consequently `raneyWalk S (s₀ + 1) = M + 1` (since `raneyStep S s₀ ∈ {-2, 1}` and `> M`)
  have hs₀_succ : raneyWalk S (s₀ + 1) = M + 1 := by
    have hgt := hs₀_good 1 (by omega) (by omega)
    rw [hstep_val, hs₀_val] at hgt ⊢
    by_cases hmem : (⟨s₀ % (3 * r + 2), Nat.mod_lt s₀ (by omega)⟩ : Fin (3 * r + 2)) ∈ S
    · simp only [raneyStep, hmem, ↓reduceIte] at hgt; omega
    · simp only [raneyStep, hmem, ↓reduceIte] at hgt ⊢
  -- Take `t₁ := max'` of `{t ∈ Ico (s₀ + 1) (s₀ + N) | raneyWalk S t = M + 1}`
  let hits : Finset ℕ := (Finset.Ico (s₀ + 1) (s₀ + N)).filter (fun t => raneyWalk S t = M + 1)
  have hhits_ne : hits.Nonempty :=
    ⟨s₀ + 1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, hs₀_succ⟩⟩
  let t₁ : ℕ := hits.max' hhits_ne
  have ht₁_mem : t₁ ∈ hits := Finset.max'_mem hits hhits_ne
  have ht₁_ico : s₀ + 1 ≤ t₁ ∧ t₁ < s₀ + N := Finset.mem_Ico.1 (Finset.mem_filter.1 ht₁_mem).1
  have ht₁_val : raneyWalk S t₁ = M + 1 := (Finset.mem_filter.1 ht₁_mem).2
  have ht₁_max : ∀ t, s₀ + 1 ≤ t → t < s₀ + N → raneyWalk S t = M + 1 → t ≤ t₁ := fun t h1 h2 h3 =>
    Finset.le_max' hits t (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, h3⟩)
  -- `t₁` is good: `∀ 1 ≤ k ≤ N, M + 1 < raneyWalk S (t₁ + k)`
  have ht₁_good : ∀ k : ℕ, 1 ≤ k → k ≤ N → M + 1 < raneyWalk S (t₁ + k) := by
    intro k hk1 hkN
    by_cases hlt : t₁ + k < s₀ + N
    · have hgtM : M < raneyWalk S (t₁ + k) := by
        have heq : t₁ + k = s₀ + (t₁ + k - s₀) := by omega
        rw [heq]; exact hs₀_good (t₁ + k - s₀) (by omega) (by omega)
      by_contra hle
      have heq : raneyWalk S (t₁ + k) = M + 1 := by omega
      have := ht₁_max (t₁ + k) (by omega) hlt heq
      omega
    · by_cases heqN : t₁ + k = s₀ + N
      · rw [heqN, hper, hs₀_val]; omega
      · have hu_gt : s₀ < t₁ + k - N := by omega
        have hu_lt : t₁ + k - N < s₀ + N := by omega
        have hgtM : M < raneyWalk S (t₁ + k - N) := by
          have heq : t₁ + k - N = s₀ + (t₁ + k - N - s₀) := by omega
          rw [heq]; exact hs₀_good (t₁ + k - N - s₀) (by omega) (by omega)
        have hshift : t₁ + k = (t₁ + k - N) + N := by omega
        rw [hshift, hper]
        omega
  -- Period-invariance of goodness: `IsGoodStart S s ↔ ∀ 1 ≤ k ≤ N, walk t < walk (t + k)` for `t ≡ s (mod N)`
  have hgood_shiftN : ∀ t : ℕ,
      (∀ k : ℕ, 1 ≤ k → k ≤ N → raneyWalk S t < raneyWalk S (t + k)) ↔
      (∀ k : ℕ, 1 ≤ k → k ≤ N → raneyWalk S (t + N) < raneyWalk S (t + N + k)) := by
    intro t
    constructor <;> intro h k hk1 hkN
    · have heq : t + N + k = (t + k) + N := by omega
      rw [heq, hper, hper]; have := h k hk1 hkN; omega
    · have heq : t + N + k = (t + k) + N := by omega
      have h1 := h k hk1 hkN
      rw [heq, hper, hper] at h1; omega
  let fin0 : Fin N := ⟨s₀, hs₀_lt⟩
  let fin1 : Fin N := ⟨t₁ % N, Nat.mod_lt t₁ (by omega)⟩
  have hne01 : fin0 ≠ fin1 := by
    intro heq
    have hval : s₀ = t₁ % N := congrArg Fin.val heq
    by_cases hlt : t₁ < N
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hlt2 : t₁ - N < N := by omega
      have hmod : t₁ % N = t₁ - N := by
        have h1 : t₁ = (t₁ - N) + N := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hmod] at hval; omega
  have hflt_eq : (Finset.univ : Finset (Fin N)).filter (IsGoodStart S) = {fin0, fin1} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hgood
      let t := if s₀ ≤ s.val then s.val else s.val + N
      have ht_ge : s₀ ≤ t := by dsimp only [t]; split <;> omega
      have ht_lt : t < s₀ + N := by dsimp only [t]; split <;> omega
      have ht_good : ∀ k : ℕ, 1 ≤ k → k ≤ N → raneyWalk S t < raneyWalk S (t + k) := by
        dsimp only [t]
        split
        · exact hgood
        · exact (hgood_shiftN s.val).1 hgood
      by_cases hts0 : t = s₀
      · left
        ext
        dsimp only [t, fin0] at hts0 ⊢
        split at hts0 <;> omega
      · right
        have ht_ico : s₀ + 1 ≤ t := by omega
        have ht_gtM : M < raneyWalk S t := by
          have heq : t = s₀ + (t - s₀) := by omega
          rw [heq]; exact hs₀_good (t - s₀) (by omega) (by omega)
        have ht_ltM2 : raneyWalk S t < M + 2 := by
          have h1 := ht_good (s₀ + N - t) (by omega) (by omega)
          have heq : t + (s₀ + N - t) = s₀ + N := by omega
          rw [heq, hper, hs₀_val] at h1
          exact h1
        have ht_eqM1 : raneyWalk S t = M + 1 := by omega
        have ht_le_t1 : t ≤ t₁ := ht₁_max t ht_ico ht_lt ht_eqM1
        have ht_eq_t1 : t = t₁ := by
          by_contra hne
          have h1 := ht_good (t₁ - t) (by omega) (by omega)
          have heq : t + (t₁ - t) = t₁ := by omega
          rw [heq, ht_eqM1, ht₁_val] at h1
          omega
        ext
        change s.val = t₁ % N
        rw [← ht_eq_t1]
        dsimp only [t]
        split
        · exact (Nat.mod_eq_of_lt s.isLt).symm
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
    · rintro (rfl | rfl)
      · intro k hk1 hkN
        change raneyWalk S s₀ < raneyWalk S (s₀ + k)
        rw [hs₀_val]; exact hs₀_good k hk1 hkN
      · intro k hk1 hkN
        by_cases hlt : t₁ < N
        · have hmod : fin1.val = t₁ := Nat.mod_eq_of_lt hlt
          rw [hmod, ht₁_val]; exact ht₁_good k hk1 hkN
        · have hlt2 : t₁ - N < N := by omega
          have hmod : fin1.val = t₁ - N := by
            have h1 : t₁ = (t₁ - N) + N := by omega
            change t₁ % N = t₁ - N
            conv_lhs => rw [h1]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          have ht1_eq : fin1.val + N = t₁ := by omega
          have hgood_shift := (hgood_shiftN fin1.val).2 (by
            rw [ht1_eq]
            intro j hj1 hjN
            rw [ht₁_val]; exact ht₁_good j hj1 hjN)
          exact hgood_shift k hk1 hkN
  rw [hflt_eq, Finset.card_pair hne01]

/-- **Exact Raney Forced-Zero Count (Raney 1960, Theorem 2.1):**
For every `r : ℕ`, `(r + 1) * (raneyZeroFamily r).card = Nat.choose (3 * r + 1) r`. -/
theorem raneyZeroFamily_card :
    ∀ r : ℕ, (r + 1) * (raneyZeroFamily r).card = Nat.choose (3 * r + 1) r := by
  intro r
  let N := 3 * r + 2
  let P : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard r
  -- Bijection between `{S ∈ P | IsGoodStart S 0}` and `raneyZeroFamily r`
  have hgood0_card : (P.filter (fun S => IsGoodStart S ⟨0, by omega⟩)).card =
      (raneyZeroFamily r).card := by
    apply Finset.card_bij (fun S _ => (Finset.univ : Finset (Fin (3 * r + 1))).filter
      (fun x => x.succ ∈ S))
    · intro S hS
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard_univ] at hS
      rcases hS with ⟨hSc, hgood0⟩
      -- `0 ∉ S` from `k = 1`
      have h0not : (⟨0, by omega⟩ : Fin N) ∉ S := by
        intro h0
        have h1 := hgood0 1 (by omega) (by omega)
        change raneyWalk S 0 < raneyWalk S (0 + 1) at h1
        simp only [Nat.zero_add, raneyWalk, Finset.range_zero, Finset.sum_empty, Finset.range_one,
          Finset.sum_singleton, raneyStep, Nat.zero_mod, h0, ↓reduceIte] at h1
        omega
      let E : Finset (Fin (3 * r + 1)) := Finset.univ.filter (fun x => x.succ ∈ S)
      have hEmap : E.map (Fin.succEmb (3 * r + 1)) = S := by
        ext y
        simp only [E, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.coe_succEmb]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy
          have hyne : y ≠ ⟨0, by omega⟩ := fun h => h0not (h ▸ hy)
          have hypos : 0 < y.val := by
            have : y.val ≠ 0 := fun h => hyne (Fin.ext h); omega
          refine ⟨⟨y.val - 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
          have heq : (⟨y.val - 1, by omega⟩ : Fin (3 * r + 1)).succ = y := Fin.ext (by simp; omega)
          rwa [heq]
      have hEcard : E.card = r := by
        rw [← Finset.card_map (Fin.succEmb (3 * r + 1)), hEmap, hSc]
      rw [mem_raneyZeroFamily_iff]
      refine ⟨hEcard, fun m hm => ?_⟩
      have hwalk := hgood0 (m + 1) (by omega) (by omega)
      change raneyWalk S 0 < raneyWalk S (0 + (m + 1)) at hwalk
      rw [Nat.zero_add] at hwalk
      have hwalk0 : raneyWalk S 0 = 0 := by simp [raneyWalk]
      rw [hwalk0] at hwalk
      -- Compute `raneyWalk S (m + 1) = 1 + m - 3 * prefixCount E m`
      have hwalk_eq : raneyWalk S (m + 1) = (m + 1 : ℤ) - 3 * (prefixCount E m : ℤ) := by
        have hstep_eq : ∀ u ∈ Finset.range (m + 1),
            raneyStep S u = 1 - (if h : u < N then (if (⟨u, h⟩ : Fin N) ∈ S then (3 : ℤ) else 0) else 0) := by
          intro u hu
          have hult : u < m + 1 := Finset.mem_range.1 hu
          have huN : u < N := by omega
          have hmod : u % N = u := Nat.mod_eq_of_lt huN
          unfold raneyStep
          have hfin : (⟨u % N, Nat.mod_lt u (by omega)⟩ : Fin N) = ⟨u, huN⟩ := Fin.ext hmod
          rw [hfin]; simp only [huN, ↓reduceDIte]; split <;> omega
        unfold raneyWalk
        rw [Finset.sum_congr rfl hstep_eq, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one]
        have hcnt : (∑ u ∈ Finset.range (m + 1),
            if h : u < N then (if (⟨u, h⟩ : Fin N) ∈ S then (3 : ℤ) else 0) else 0) =
            3 * (prefixCount E m : ℤ) := by
          have hflt : ((Finset.range (m + 1)).filter
              (fun u => ∃ hu : u < N, (⟨u, hu⟩ : Fin N) ∈ S)).card = prefixCount E m := by
            symm
            apply Finset.card_bij (fun x _ => x.val + 1)
            · intro x hx
              simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ⟨by omega, hx.1⟩⟩
            · intro x₁ _ x₂ _ h; ext; omega
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_range] at hu
              rcases hu with ⟨hum, huN, huS⟩
              have hupos : 0 < u := by
                by_contra h0
                have hu0 : u = 0 := by omega
                subst hu0; exact h0not huS
              refine ⟨⟨u - 1, by omega⟩, ?_, by dsimp only; omega⟩
              simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
              have heq : (⟨u - 1, by omega⟩ : Fin (3 * r + 1)).succ = ⟨u, huN⟩ :=
                Fin.ext (by simp; omega)
              exact ⟨heq.symm ▸ huS, by omega⟩
          have hsum_ite : (∑ u ∈ Finset.range (m + 1),
              if h : u < N then (if (⟨u, h⟩ : Fin N) ∈ S then (3 : ℤ) else 0) else 0) =
              3 * (((Finset.range (m + 1)).filter
                (fun u => ∃ hu : u < N, (⟨u, hu⟩ : Fin N) ∈ S)).card : ℤ) := by
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro u hu
            have hult : u < N := by have := Finset.mem_range.1 hu; omega
            by_cases h : (⟨u, hult⟩ : Fin N) ∈ S
            · simp [h, hult]
            · simp [h, hult]
          rw [hsum_ite, hflt]
        rw [hcnt]; push_cast; ring
      rw [hwalk_eq] at hwalk
      change 3 * prefixCount E m ≤ m
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard_univ] at hS₁ hS₂
      have h0not : ∀ S : Finset (Fin N), IsGoodStart S ⟨0, by omega⟩ →
          (⟨0, by omega⟩ : Fin N) ∉ S := by
        intro S hgood h0
        have h1 := hgood 1 (by omega) (by omega)
        change raneyWalk S 0 < raneyWalk S (0 + 1) at h1
        simp only [Nat.zero_add, raneyWalk, Finset.range_zero, Finset.sum_empty, Finset.range_one,
          Finset.sum_singleton, raneyStep, Nat.zero_mod, h0, ↓reduceIte] at h1
        omega
      ext y
      by_cases hy0 : y = ⟨0, by omega⟩
      · rw [hy0]; exact iff_of_false (h0not S₁ hS₁.2) (h0not S₂ hS₂.2)
      · have hypos : 0 < y.val := by
          have : y.val ≠ 0 := fun h => hy0 (Fin.ext h); omega
        let x : Fin (3 * r + 1) := ⟨y.val - 1, by omega⟩
        have hxs : x.succ = y := Fin.ext (by simp [x]; omega)
        have hmem := Finset.ext_iff.1 heq x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hxs] at hmem
        exact hmem
    · intro E hE
      rcases (mem_raneyZeroFamily_iff E).1 hE with ⟨hEcard, hpref⟩
      let S : Finset (Fin N) := E.map (Fin.succEmb (3 * r + 1))
      have hScard : S.card = r := by rw [Finset.card_map, hEcard]
      have h0not : (⟨0, by omega⟩ : Fin N) ∉ S := by
        simp only [S, Finset.mem_map, Fin.coe_succEmb, not_exists, not_and]
        intro x _ h; exact Fin.succ_ne_zero x h
      have hback : (Finset.univ : Finset (Fin (3 * r + 1))).filter (fun x => x.succ ∈ S) = E := by
        ext x; simp [S]
      refine ⟨S, ?_, hback⟩
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard_univ]
      refine ⟨hScard, fun k hk1 hkN => ?_⟩
      change raneyWalk S 0 < raneyWalk S (0 + k)
      rw [Nat.zero_add]
      have hwalk0 : raneyWalk S 0 = 0 := by simp [raneyWalk]
      rw [hwalk0]
      let m := k - 1
      have hkm : k = m + 1 := by omega
      rw [hkm]
      have hwalk_eq : raneyWalk S (m + 1) = (m + 1 : ℤ) - 3 * (prefixCount E m : ℤ) := by
        have hstep_eq : ∀ u ∈ Finset.range (m + 1),
            raneyStep S u = 1 - (if h : u < N then (if (⟨u, h⟩ : Fin N) ∈ S then (3 : ℤ) else 0) else 0) := by
          intro u hu
          have hult : u < m + 1 := Finset.mem_range.1 hu
          have huN : u < N := by omega
          have hmod : u % N = u := Nat.mod_eq_of_lt huN
          unfold raneyStep
          have hfin : (⟨u % N, Nat.mod_lt u (by omega)⟩ : Fin N) = ⟨u, huN⟩ := Fin.ext hmod
          rw [hfin]; simp only [huN, ↓reduceDIte]; split <;> omega
        unfold raneyWalk
        rw [Finset.sum_congr rfl hstep_eq, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one]
        have hflt : ((Finset.range (m + 1)).filter
            (fun u => ∃ hu : u < N, (⟨u, hu⟩ : Fin N) ∈ S)).card = prefixCount E m := by
          symm
          apply Finset.card_bij (fun x _ => x.val + 1)
          · intro x hx
            simp only [Finset.mem_filter] at hx
            exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
              ⟨by omega, Finset.mem_map.2 ⟨x, hx.1, Fin.ext (by simp)⟩⟩⟩
          · intro x₁ _ x₂ _ h; ext; omega
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_range] at hu
            rcases hu with ⟨hum, huN, huS⟩
            rcases Finset.mem_map.1 huS with ⟨x, hxE, hxs⟩
            have hxu : x.val + 1 = u := congrArg Fin.val hxs
            exact ⟨x, Finset.mem_filter.2 ⟨hxE, by omega⟩, hxu⟩
        have hsum_ite : (∑ u ∈ Finset.range (m + 1),
            if h : u < N then (if (⟨u, h⟩ : Fin N) ∈ S then (3 : ℤ) else 0) else 0) =
            3 * (((Finset.range (m + 1)).filter
              (fun u => ∃ hu : u < N, (⟨u, hu⟩ : Fin N) ∈ S)).card : ℤ) := by
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u hu
          have hult : u < N := by have := Finset.mem_range.1 hu; omega
          by_cases h : (⟨u, hult⟩ : Fin N) ∈ S
          · simp [h, hult]
          · simp [h, hult]
        rw [hsum_ite, hflt]; push_cast; ring
      rw [hwalk_eq]
      have hp := hpref m (by omega)
      omega
  -- Rotation invariance: for each `s : Fin N`, `{S ∈ P | IsGoodStart S s}` has the same card
  have hrot_card : ∀ s : Fin N,
      (P.filter (fun S => IsGoodStart S s)).card =
      (P.filter (fun S => IsGoodStart S ⟨0, by omega⟩)).card := by
    intro s
    apply Finset.card_bij (fun S _ => S.map (rotFin s).symm.toEmbedding)
    · intro S hS
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard_univ] at hS ⊢
      refine ⟨by rw [Finset.card_map, hS.1], fun k hk1 hkN => ?_⟩
      have hstep_rot : ∀ u : ℕ,
          raneyStep (S.map (rotFin s).symm.toEmbedding) u = raneyStep S (s.val + u) := by
        intro u
        unfold raneyStep
        have hiff : (⟨u % N, Nat.mod_lt u (by omega)⟩ : Fin N) ∈
              S.map (rotFin s).symm.toEmbedding ↔
            (⟨(s.val + u) % N, Nat.mod_lt (s.val + u) (by omega)⟩ : Fin N) ∈ S := by
          rw [Finset.mem_map_equiv]
          simp only [Equiv.symm_symm]
          have hrot_eq : rotFin s ⟨u % N, Nat.mod_lt u (by omega)⟩ =
              ⟨(s.val + u) % N, Nat.mod_lt (s.val + u) (by omega)⟩ := by
            ext
            change cycAdd N s.val (u % N) = (s.val + u) % N
            have h1 : (s.val + u) % N = (s.val + u % N) % N := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt s.isLt]
            rw [h1]
            unfold cycAdd
            have hlt1 := s.isLt
            have hlt2 := Nat.mod_lt u (show 0 < N by omega)
            by_cases hlt : s.val + u % N < N
            · simp only [hlt, ↓reduceIte]
              exact (Nat.mod_eq_of_lt hlt).symm
            · simp only [hlt, ↓reduceIte]
              have hsub : s.val + u % N = (s.val + u % N - N) + N := by omega
              symm
              conv_lhs => rw [hsub]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hrot_eq]
        exact if_congr hiff rfl rfl
      have hwalk_rot : raneyWalk (S.map (rotFin s).symm.toEmbedding) k =
          raneyWalk S (s.val + k) - raneyWalk S s.val := by
        have hsplit : raneyWalk S (s.val + k) =
            raneyWalk S s.val + ∑ u ∈ Finset.range k, raneyStep S (s.val + u) := by
          unfold raneyWalk
          rw [Finset.sum_range_add]
        have hsum_eq : raneyWalk (S.map (rotFin s).symm.toEmbedding) k =
            ∑ u ∈ Finset.range k, raneyStep S (s.val + u) := by
          unfold raneyWalk
          exact Finset.sum_congr rfl fun u _ => hstep_rot u
        omega
      have h0 : raneyWalk (S.map (rotFin s).symm.toEmbedding) 0 = 0 := by simp [raneyWalk]
      change raneyWalk _ 0 < raneyWalk _ (0 + k)
      rw [h0, Nat.zero_add, hwalk_rot]
      have := hS.2 k hk1 hkN
      omega
    · intro S₁ _ S₂ _ heq
      have h := congrArg (fun T => T.map (rotFin s).toEmbedding) heq
      simpa [Finset.map_map] using h
    · intro T hT
      let S := T.map (rotFin s).toEmbedding
      have hback : S.map (rotFin s).symm.toEmbedding = T := by
        ext x; simp [S, Finset.mem_map_equiv]
      refine ⟨S, ?_, hback⟩
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard_univ] at hT ⊢
      refine ⟨by rw [Finset.card_map, hT.1], fun k hk1 hkN => ?_⟩
      have hstep_rot : ∀ u : ℕ, raneyStep S (s.val + u) = raneyStep T u := by
        intro u
        unfold raneyStep
        have hiff : (⟨(s.val + u) % N, Nat.mod_lt (s.val + u) (by omega)⟩ : Fin N) ∈ S ↔
            (⟨u % N, Nat.mod_lt u (by omega)⟩ : Fin N) ∈ T := by
          have hrot_eq : rotFin s ⟨u % N, Nat.mod_lt u (by omega)⟩ =
              ⟨(s.val + u) % N, Nat.mod_lt (s.val + u) (by omega)⟩ := by
            ext
            change cycAdd N s.val (u % N) = (s.val + u) % N
            have h1 : (s.val + u) % N = (s.val + u % N) % N := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt s.isLt]
            rw [h1]
            unfold cycAdd
            have hlt1 := s.isLt
            have hlt2 := Nat.mod_lt u (show 0 < N by omega)
            by_cases hlt : s.val + u % N < N
            · simp only [hlt, ↓reduceIte]
              exact (Nat.mod_eq_of_lt hlt).symm
            · simp only [hlt, ↓reduceIte]
              have hsub : s.val + u % N = (s.val + u % N - N) + N := by omega
              symm
              conv_lhs => rw [hsub]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [← hrot_eq]
          simp [S]
        exact if_congr hiff rfl rfl
      have hsplit : raneyWalk S (s.val + k) = raneyWalk S s.val + raneyWalk T k := by
        unfold raneyWalk
        rw [Finset.sum_range_add]
        congr 1
        exact Finset.sum_congr rfl fun u _ => hstep_rot u
      have h0 : raneyWalk T 0 = 0 := by simp [raneyWalk]
      have hk := hT.2 k hk1 hkN
      change raneyWalk T 0 < raneyWalk T (0 + k) at hk
      rw [h0, Nat.zero_add] at hk
      omega
  -- Double count `∑ S ∈ P, ∑ s : Fin N, (if IsGoodStart S s then 1 else 0)`
  have hdc1 : (∑ S ∈ P, ((Finset.univ : Finset (Fin N)).filter (IsGoodStart S)).card) =
      2 * Nat.choose N r := by
    have hconst : ∀ S ∈ P, ((Finset.univ : Finset (Fin N)).filter (IsGoodStart S)).card = 2 := by
      intro S hS
      exact card_goodStarts_eq_two (Finset.mem_powersetCard.1 hS).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hPc : P.card = Nat.choose N r := by simp [P, Finset.card_powersetCard]
    rw [hPc, Nat.mul_comm]
  have hdc2 : (∑ S ∈ P, ((Finset.univ : Finset (Fin N)).filter (IsGoodStart S)).card) =
      N * (raneyZeroFamily r).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hconst : ∀ s : Fin N, (∑ S ∈ P, if IsGoodStart S s then 1 else 0) =
        (raneyZeroFamily r).card := by
      intro s
      rw [← Finset.card_filter, hrot_card s, hgood0_card]
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rfl
  have hmain : N * (raneyZeroFamily r).card = 2 * Nat.choose N r := hdc2.symm.trans hdc1
  -- Binomial absorption: `(2r + 2) * C(3r + 2, r) = (3r + 2) * C(3r + 1, r)`
  have habs : (2 * r + 2) * Nat.choose N r = N * Nat.choose (3 * r + 1) r := by
    have h1 := Nat.choose_mul_succ_eq (3 * r + 1) r
    have hsub : 3 * r + 1 + 1 - r = 2 * r + 2 := by omega
    rw [hsub] at h1
    dsimp only [N]
    linarith
  have hmul : N * ((r + 1) * (raneyZeroFamily r).card) = N * Nat.choose (3 * r + 1) r := by
    calc N * ((r + 1) * (raneyZeroFamily r).card)
        = (r + 1) * (N * (raneyZeroFamily r).card) := by ring
      _ = (r + 1) * (2 * Nat.choose N r) := by rw [hmain]
      _ = (2 * r + 2) * Nat.choose N r := by ring
      _ = N * Nat.choose (3 * r + 1) r := habs
  exact Nat.eq_of_mul_eq_mul_left (show 0 < N by omega) hmul

/-! ## 2. Exact Binomial Ratio Identities in `ℚ` -/

/-- Exact rational formula `|A_1(3r + 1, r)| = ((5r + 1) / (3(3r + 1))) * C(3r + 1, r)`. -/
theorem starTwoFamily_card_diag_rat {r : ℕ} (hr : 1 ≤ r) :
    ((starTwoFamily (3 * r + 1) r).card : ℚ) =
      ((5 * r + 1 : ℚ) / (3 * (3 * r + 1))) * (Nat.choose (3 * r + 1) r : ℚ) := by
  rw [starTwoFamily_card (by omega)]
  have hsub_eq : 3 * r + 1 - 2 = 3 * r - 1 := by omega
  rw [hsub_eq]
  have hsub_le : Nat.choose (3 * r - 1) r ≤ Nat.choose (3 * r + 1) r :=
    Nat.choose_le_choose r (by omega)
  rw [Nat.cast_sub hsub_le]
  have h1 : (2 * r + 1) * Nat.choose (3 * r + 1) r = (3 * r + 1) * Nat.choose (3 * r) r := by
    have ha := Nat.choose_mul_succ_eq (3 * r) r
    have hsub : 3 * r + 1 - r = 2 * r + 1 := by omega
    rw [hsub] at ha
    linarith
  have h2 : 2 * Nat.choose (3 * r) r = 3 * Nat.choose (3 * r - 1) r :=
    two_mul_choose_three_mul hr
  have h3 : 3 * (3 * r + 1) * Nat.choose (3 * r - 1) r =
      2 * (2 * r + 1) * Nat.choose (3 * r + 1) r := by
    nlinarith
  have h3q : (3 * (3 * r + 1) : ℚ) * (Nat.choose (3 * r - 1) r : ℚ) =
      (2 * (2 * r + 1) : ℚ) * (Nat.choose (3 * r + 1) r : ℚ) := by exact_mod_cast h3
  have hden : (3 * (3 * r + 1) : ℚ) ≠ 0 := by positivity
  have hch : (Nat.choose (3 * r - 1) r : ℚ) =
      ((2 * (2 * r + 1) : ℚ) / (3 * (3 * r + 1))) * (Nat.choose (3 * r + 1) r : ℚ) := by
    field_simp [hden]; linarith
  rw [hch]
  field_simp [hden]
  ring

/-! ## 3. Half-Integral Raney–Star LP Barrier (`m1-report.md` Theorem 4A, ALL `r ≥ 4`) -/

/-- Half-integral Raney–Star fractional weight `ŷ^(r) ∈ {0, 1/2, 1}` on `Fin (3r + 1)`:
`1` if `0 ∈ E`, `0` if `E ∈ raneyZeroFamily r`, and `1/2` otherwise. -/
def raneyStarWeight (r : ℕ) (E : Finset (Fin (3 * r + 1))) : ℚ :=
  if (⟨0, Nat.zero_lt_succ (3 * r)⟩ : Fin (3 * r + 1)) ∈ E then 1
  else if E ∈ raneyZeroFamily r then 0
  else (1 : ℚ) / 2

theorem raneyStarWeight_bounds (r : ℕ) (E : Finset (Fin (3 * r + 1))) :
    0 ≤ raneyStarWeight r E ∧ raneyStarWeight r E ≤ 1 := by
  unfold raneyStarWeight
  split <;> [constructor <;> norm_num; (split <;> constructor <;> norm_num)]

theorem raneyStarWeight_raney_zero {r : ℕ} {E : Finset (Fin (3 * r + 1))}
    (hE : E ∈ raneyZeroFamily r) : raneyStarWeight r E = 0 := by
  unfold raneyStarWeight
  simp only [raneyZeroFamily_not_mem_zero hE, hE, ↓reduceIte]

/-- Gale monotonicity (antitonicity): `D ≤_Gale E → ŷ(E) ≤ ŷ(D)`. -/
theorem raneyStarWeight_gale_antitone {r : ℕ} {D E : Finset (Fin (3 * r + 1))}
    (hDE : GaleLe D E) : raneyStarWeight r E ≤ raneyStarWeight r D := by
  have h0_mono : (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E →
      (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ D := by
    intro h0E
    have hpref := ((galeLe_iff_prefixCount D E).1 hDE).2 1
    have hE1 : 1 ≤ prefixCount E 1 := by
      unfold prefixCount
      exact Finset.card_pos.2 ⟨⟨0, by omega⟩, Finset.mem_filter.2 ⟨h0E, by change 0 < 1; omega⟩⟩
    have hD1 : 1 ≤ prefixCount D 1 := le_trans hE1 hpref
    rcases Finset.card_pos.1 hD1 with ⟨x, hx⟩
    simp only [Finset.mem_filter] at hx
    have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by dsimp only; have := hx.2; omega)
    exact hx0 ▸ hx.1
  unfold raneyStarWeight
  by_cases h0E : (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E
  · simp only [h0E, h0_mono h0E, ↓reduceIte, le_rfl]
  · simp only [h0E, ↓reduceIte]
    by_cases h0D : (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ D
    · simp only [h0D, ↓reduceIte]; split <;> norm_num
    · simp only [h0D, ↓reduceIte]
      by_cases hEr : E ∈ raneyZeroFamily r
      · simp only [hEr, ↓reduceIte]; split <;> norm_num
      · have hDr : D ∉ raneyZeroFamily r := fun hD => hEr (raneyZeroFamily_gale_upward hD hDE)
        simp only [hEr, hDr, ↓reduceIte, le_rfl]

/-- All 3-matching cuts hold: any three pairwise disjoint edges sum to at most `2`. -/
theorem raneyStarWeight_three_matching {r : ℕ} {A B C : Finset (Fin (3 * r + 1))}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    raneyStarWeight r A + raneyStarWeight r B + raneyStarWeight r C ≤ 2 := by
  have hle : ∀ E : Finset (Fin (3 * r + 1)),
      raneyStarWeight r E ≤ if (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E then 1 else (1 : ℚ) / 2 := by
    intro E; unfold raneyStarWeight; split
    · exact le_rfl
    · split <;> norm_num
  have hA := hle A; have hB := hle B; have hC := hle C
  by_cases h0A : (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ A
  · have h0B : (⟨0, by omega⟩ : Fin (3 * r + 1)) ∉ B := Finset.disjoint_left.1 hAB h0A
    have h0C : (⟨0, by omega⟩ : Fin (3 * r + 1)) ∉ C := Finset.disjoint_left.1 hAC h0A
    simp only [h0A, h0B, h0C, ↓reduceIte] at hA hB hC; linarith
  · by_cases h0B : (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ B
    · have h0C : (⟨0, by omega⟩ : Fin (3 * r + 1)) ∉ C := Finset.disjoint_left.1 hBC h0B
      simp only [h0A, h0B, h0C, ↓reduceIte] at hA hB hC; linarith
    · by_cases h0C : (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ C
      · simp only [h0A, h0B, h0C, ↓reduceIte] at hA hB hC; linarith
      · simp only [h0A, h0B, h0C, ↓reduceIte] at hA hB hC; linarith

/-- All `3r + 1` Kleitman `(3r)`-subuniverse clique cuts hold for `raneyStarWeight` (`r ≥ 1`). -/
theorem raneyStarWeight_kleitman_cut {r : ℕ} (hr : 1 ≤ r) (v : Fin (3 * r + 1)) :
    ∑ E ∈ ((Finset.univ : Finset (Fin (3 * r + 1))).erase v).powersetCard r,
      raneyStarWeight r E ≤ (Nat.choose (3 * r - 1) r : ℚ) := by
  let Uv := (Finset.univ : Finset (Fin (3 * r + 1))).erase v
  let Pv := Uv.powersetCard r
  have hUv_card : Uv.card = 3 * r := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]; omega
  have hPv_card : Pv.card = Nat.choose (3 * r) r := by
    rw [Finset.card_powersetCard, hUv_card]
  have htwo := two_mul_choose_three_mul hr
  have hle : ∀ E : Finset (Fin (3 * r + 1)),
      raneyStarWeight r E ≤ if (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E then 1 else (1 : ℚ) / 2 := by
    intro E; unfold raneyStarWeight; split
    · exact le_rfl
    · split <;> norm_num
  have hsum_le : ∑ E ∈ Pv, raneyStarWeight r E ≤
      ∑ E ∈ Pv, (if (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E then (1 : ℚ) else 1 / 2) :=
    Finset.sum_le_sum fun E _ => hle E
  by_cases hv0 : v = ⟨0, by omega⟩
  · -- When `v = 0`, `0 ∉ E` for all `E ∈ Pv`, so sum `≤ (1/2) C(3r, r) < C(3r - 1, r)`!
    have hpt : ∀ E ∈ Pv,
        (if (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E then (1 : ℚ) else 1 / 2) = 1 / 2 := by
      intro E hE
      have h0not : (⟨0, by omega⟩ : Fin (3 * r + 1)) ∉ E := by
        intro h0
        have := (Finset.mem_powersetCard.1 hE).1 h0
        exact (Finset.mem_erase.1 this).1 hv0.symm
      simp only [h0not, ↓reduceIte]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hPv_card, nsmul_eq_mul] at hsum_le
    have htwo_q : (2 : ℚ) * (Nat.choose (3 * r) r : ℚ) = 3 * (Nat.choose (3 * r - 1) r : ℚ) := by
      exact_mod_cast htwo
    linarith
  · -- When `v ≠ 0`, `|{E ∈ Pv | 0 ∈ E}| = C(3r - 1, r - 1)` and `|{E ∈ Pv | 0 ∉ E}| = C(3r - 1, r)`
    have h0in : (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ Uv :=
      Finset.mem_erase.2 ⟨Ne.symm hv0, Finset.mem_univ _⟩
    have hsplit : (∑ E ∈ Pv, (if (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E then (1 : ℚ) else 1 / 2)) =
        ((Pv.filter (fun E => (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E)).card : ℚ) +
        ((Pv.filter (fun E => (⟨0, by omega⟩ : Fin (3 * r + 1)) ∉ E)).card : ℚ) * (1 / 2) := by
      have hpt : ∀ E ∈ Pv, (if (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E then (1 : ℚ) else 1 / 2) =
          (if (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E then (1 : ℚ) else 0) +
          (if (⟨0, by omega⟩ : Fin (3 * r + 1)) ∉ E then (1 : ℚ) / 2 else 0) := by
        intro E _; split_ifs <;> ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        mul_one]
    have hcard_out : (Pv.filter (fun E => (⟨0, by omega⟩ : Fin (3 * r + 1)) ∉ E)).card =
        Nat.choose (3 * r - 1) r := by
      have heq : Pv.filter (fun E => (⟨0, by omega⟩ : Fin (3 * r + 1)) ∉ E) =
          (Uv.erase ⟨0, by omega⟩).powersetCard r := by
        ext E
        simp only [Pv, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
          Finset.mem_erase]
        constructor
        · rintro ⟨⟨hsub, hc⟩, h0not⟩
          exact ⟨fun x hx => ⟨fun h => h0not (h ▸ hx), hsub hx⟩, hc⟩
        · rintro ⟨hsub, hc⟩
          exact ⟨⟨fun x hx => (hsub hx).2, hc⟩, fun h0 => (hsub h0).1 rfl⟩
      rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem h0in, hUv_card]
    have hcard_in : (Pv.filter (fun E => (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E)).card =
        Nat.choose (3 * r - 1) (r - 1) := by
      have htot := Finset.card_filter_add_card_filter_not (s := Pv)
        (p := fun E => (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E)
      rw [hcard_out, hPv_card] at htot
      have hpasc : Nat.choose (3 * r) r =
          Nat.choose (3 * r - 1) (r - 1) + Nat.choose (3 * r - 1) r := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
        have h1 : 3 * (k + 1) = (3 * (k + 1) - 1) + 1 := by omega
        conv_lhs => rw [h1]
        exact Nat.choose_succ_succ (3 * (k + 1) - 1) k
      omega
    rw [hsplit, hcard_in, hcard_out] at hsum_le
    have hch : (Nat.choose (3 * r - 1) r : ℚ) = 2 * (Nat.choose (3 * r - 1) (r - 1) : ℚ) := by
      exact_mod_cast choose_three_mul_sub_one hr
    linarith

/-- **Exact Total Weight of `raneyStarWeight` (`m1-report.md` Theorem 4A):**
`∑ ŷ^(r)_E = (r(2r + 1) / ((r + 1)(3r + 1))) * C(3r + 1, r)`. -/
theorem raneyStarWeight_total {r : ℕ} (hr : 1 ≤ r) :
    ∑ E ∈ (Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r, raneyStarWeight r E =
      ((r * (2 * r + 1) : ℚ) / ((r + 1) * (3 * r + 1))) * (Nat.choose (3 * r + 1) r : ℚ) := by
  let P := (Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r
  have hpt : ∀ E ∈ P, raneyStarWeight r E =
      (1 : ℚ) / 2 +
      (if (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E then (1 : ℚ) / 2 else 0) -
      (if E ∈ raneyZeroFamily r then (1 : ℚ) / 2 else 0) := by
    intro E _
    unfold raneyStarWeight
    by_cases h0 : (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E
    · have hnr : E ∉ raneyZeroFamily r := fun hr0 => raneyZeroFamily_not_mem_zero hr0 h0
      simp only [h0, hnr, ↓reduceIte]; norm_num
    · by_cases hrz : E ∈ raneyZeroFamily r
      · simp only [h0, hrz, ↓reduceIte]; norm_num
      · simp only [h0, hrz, ↓reduceIte]; norm_num
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  have hPcard : P.card = Nat.choose (3 * r + 1) r := by simp [P, Finset.card_powersetCard]
  have hZflt : P.filter (fun E => E ∈ raneyZeroFamily r) = raneyZeroFamily r := by
    ext E
    simp only [P, Finset.mem_filter, Finset.mem_powersetCard_univ, and_iff_right_iff_imp]
    intro hE; exact ((mem_raneyZeroFamily_iff E).1 hE).1
  have h0flt : (P.filter (fun E => (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E)).card =
      Nat.choose (3 * r) (r - 1) := by
    have hpart := Finset.card_filter_add_card_filter_not (s := P)
      (p := fun E => (⟨0, by omega⟩ : Fin (3 * r + 1)) ∈ E)
    have hout : (P.filter (fun E => (⟨0, by omega⟩ : Fin (3 * r + 1)) ∉ E)).card =
        Nat.choose (3 * r) r := by
      have heq : P.filter (fun E => (⟨0, by omega⟩ : Fin (3 * r + 1)) ∉ E) =
          ((Finset.univ : Finset (Fin (3 * r + 1))).erase ⟨0, by omega⟩).powersetCard r := by
        ext E
        simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
          Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨⟨_, hc⟩, h0⟩
          exact ⟨fun x hx h => h0 (h ▸ hx), hc⟩
        · rintro ⟨hsub, hc⟩
          exact ⟨⟨fun _ _ => trivial, hc⟩, fun h0 => hsub h0 rfl⟩
      rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      simp
    have hpasc : Nat.choose (3 * r + 1) r = Nat.choose (3 * r) (r - 1) + Nat.choose (3 * r) r := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
      exact Nat.choose_succ_succ (3 * (k + 1)) k
    rw [hout, hPcard] at hpart
    omega
  rw [hPcard, hZflt, h0flt]
  have hZcard : ((r + 1 : ℚ) * ((raneyZeroFamily r).card : ℚ)) = (Nat.choose (3 * r + 1) r : ℚ) := by
    exact_mod_cast raneyZeroFamily_card r
  have h0card : ((3 * r + 1 : ℚ) * (Nat.choose (3 * r) (r - 1) : ℚ)) =
      (r : ℚ) * (Nat.choose (3 * r + 1) r : ℚ) := by
    have hnat : (3 * r + 1) * Nat.choose (3 * r) (r - 1) = r * Nat.choose (3 * r + 1) r := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
      have h := Nat.add_one_mul_choose_eq (3 * (k + 1)) k
      change (3 * (k + 1) + 1) * Nat.choose (3 * (k + 1)) k =
        (k + 1) * Nat.choose (3 * (k + 1) + 1) (k + 1)
      linarith
    exact_mod_cast hnat
  have hden1 : (r + 1 : ℚ) ≠ 0 := by positivity
  have hden2 : (3 * r + 1 : ℚ) ≠ 0 := by positivity
  have hZeq : ((raneyZeroFamily r).card : ℚ) = (Nat.choose (3 * r + 1) r : ℚ) / (r + 1 : ℚ) := by
    field_simp [hden1]; linarith
  have h0eq : (Nat.choose (3 * r) (r - 1) : ℚ) =
      (r : ℚ) * (Nat.choose (3 * r + 1) r : ℚ) / (3 * r + 1 : ℚ) := by
    field_simp [hden2]; linarith
  rw [hZeq, h0eq]
  field_simp [hden1, hden2]
  ring

/-- **Exact Raney–Star LP Surplus Formula (`m1-report.md` Theorem 4A):**
`W(ŷ^(r)) - |A_1(3r + 1, r)| = ((r^2 - 3r - 1) / (3(r + 1)(3r + 1))) * C(3r + 1, r)`. -/
theorem raneyStarWeight_sub_starTwo {r : ℕ} (hr : 1 ≤ r) :
    (∑ E ∈ (Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r, raneyStarWeight r E) -
      ((starTwoFamily (3 * r + 1) r).card : ℚ) =
      (((r : ℚ) ^ 2 - 3 * r - 1) / (3 * (r + 1) * (3 * r + 1))) *
        (Nat.choose (3 * r + 1) r : ℚ) := by
  rw [raneyStarWeight_total hr, starTwoFamily_card_diag_rat hr]
  have hden1 : (r + 1 : ℚ) ≠ 0 := by positivity
  have hden2 : (3 * r + 1 : ℚ) ≠ 0 := by positivity
  field_simp [hden1, hden2]
  ring

/-- **Strict `LP_KR` Barrier Across ALL `r ≥ 4` (`m1-report.md` Theorem 4A):**
For every `r ≥ 4`, the `LP_KR`-feasible half-integral Raney–Star witness strictly exceeds
`|A_1(3r + 1, r)|` (`396 > 385` at `r = 4`, `5005/2 > 2366` at `r = 5`). -/
theorem raneyStarWeight_gt_starTwo {r : ℕ} (hr : 4 ≤ r) :
    ((starTwoFamily (3 * r + 1) r).card : ℚ) <
      ∑ E ∈ (Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r, raneyStarWeight r E := by
  have hdiff := raneyStarWeight_sub_starTwo (show 1 ≤ r by omega)
  have hpos_ch : (0 : ℚ) < (Nat.choose (3 * r + 1) r : ℚ) := by
    exact_mod_cast Nat.choose_pos (show r ≤ 3 * r + 1 by omega)
  have hpos_num : (0 : ℚ) < (r : ℚ) ^ 2 - 3 * r - 1 := by
    have hrq : (4 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
    nlinarith
  have hpos_den : (0 : ℚ) < 3 * ((r : ℚ) + 1) * (3 * (r : ℚ) + 1) := by positivity
  have hpos : (0 : ℚ) <
      (((r : ℚ) ^ 2 - 3 * r - 1) / (3 * (r + 1) * (3 * r + 1))) *
        (Nat.choose (3 * r + 1) r : ℚ) := by positivity
  linarith

/-! ## 4. Universal Parity-Free Linear-Ramp Cone-LP Barrier (`AS6` Theorem 3.2, ALL `r ≥ 7`) -/

/-- Unfiltered linear-ramp weight `w_{S(E)}` on `S(E) = prefixCount E (2r + 2)`. -/
def rawLinearRamp (r : ℕ) (E : Finset (Fin (3 * r + 1))) : ℚ :=
  if prefixCount E (2 * r + 2) ≤ 2 then 0
  else ((prefixCount E (2 * r + 2) - 2 : ℕ) : ℚ) / (r - 2 : ℚ)

/-- Universal parity-free linear-ramp cone-LP witness `y*^(r)` (`AS6` Theorem 3.2):
`0` on `raneyZeroFamily r` or `prefixCount E (2r + 2) ≤ 2`, else `(prefixCount E (2r + 2) - 2) / (r - 2)`. -/
def linearRampWeight (r : ℕ) (E : Finset (Fin (3 * r + 1))) : ℚ :=
  if E ∈ raneyZeroFamily r then 0 else rawLinearRamp r E

theorem linearRampWeight_bounds {r : ℕ} (hr : 3 ≤ r) {E : Finset (Fin (3 * r + 1))}
    (hE : E.card = r) :
    0 ≤ linearRampWeight r E ∧ linearRampWeight r E ≤ 1 := by
  have hden : (0 : ℚ) < (r : ℚ) - 2 := by
    have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
    linarith
  unfold linearRampWeight rawLinearRamp
  split
  · constructor <;> norm_num
  · split
    · constructor <;> norm_num
    · have hle : prefixCount E (2 * r + 2) ≤ r :=
        le_trans (prefixCount_le_card E (2 * r + 2)) (le_of_eq hE)
      have hnum_le : ((prefixCount E (2 * r + 2) - 2 : ℕ) : ℚ) ≤ (r : ℚ) - 2 := by
        have h1 : prefixCount E (2 * r + 2) - 2 ≤ r - 2 := by omega
        have h2 : ((r - 2 : ℕ) : ℚ) = (r : ℚ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ r)]; norm_num
        rw [← h2]; exact_mod_cast h1
      refine ⟨by positivity, (div_le_one hden).2 hnum_le⟩

/-- **Universal `J(F) ≥ 2` Cone Attainment:**
For every `r ≥ 3` and every `E ∈ C(Fin (3r + 1), r)` contained in `{0, …, 2r + 1}` (in particular,
for BOTH halves `B, C` of EVERY `J(F) ≥ 2` 2-partition `B ⊔ C = {2, …, 2r + 1}` simultaneously!),
`linearRampWeight r E = 1`. -/
theorem linearRampWeight_cone_one {r : ℕ} (hr : 3 ≤ r) {E : Finset (Fin (3 * r + 1))}
    (hE : E.card = r) (hsub : ∀ x ∈ E, x.val < 2 * r + 2) :
    linearRampWeight r E = 1 := by
  have hpref : prefixCount E (2 * r + 2) = r := by
    unfold prefixCount
    rw [Finset.filter_eq_self.2 hsub, hE]
  have hnotZ : E ∉ raneyZeroFamily r := by
    intro hZ
    have h1 := ((mem_raneyZeroFamily_iff E).1 hZ).2 (2 * r + 2) (by omega)
    omega
  unfold linearRampWeight rawLinearRamp
  have hnotle : ¬ r ≤ 2 := by omega
  simp only [hnotZ, hpref, hnotle, ↓reduceIte]
  have hcast : ((r - 2 : ℕ) : ℚ) = (r : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ r)]; norm_num
  have hne : (r : ℚ) - 2 ≠ 0 := by
    have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
    linarith
  rw [hcast, div_self hne]

theorem linearRampWeight_raney_zero {r : ℕ} {E : Finset (Fin (3 * r + 1))}
    (hE : E ∈ raneyZeroFamily r) : linearRampWeight r E = 0 := by
  unfold linearRampWeight; simp only [hE, ↓reduceIte]

/-- Gale monotonicity (antitonicity): `D ≤_Gale E → y*(E) ≤ y*(D)`. -/
theorem linearRampWeight_gale_antitone {r : ℕ} (hr : 3 ≤ r) {D E : Finset (Fin (3 * r + 1))}
    (hDE : GaleLe D E) : linearRampWeight r E ≤ linearRampWeight r D := by
  have hden : (0 : ℚ) < (r : ℚ) - 2 := by
    have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
    linarith
  have hpref : prefixCount E (2 * r + 2) ≤ prefixCount D (2 * r + 2) :=
    ((galeLe_iff_prefixCount D E).1 hDE).2 (2 * r + 2)
  unfold linearRampWeight rawLinearRamp
  by_cases hEZ : E ∈ raneyZeroFamily r
  · simp only [hEZ, ↓reduceIte]
    split
    · exact le_rfl
    · split
      · exact le_rfl
      · positivity
  · have hDZ : D ∉ raneyZeroFamily r := fun hD => hEZ (raneyZeroFamily_gale_upward hD hDE)
    simp only [hEZ, hDZ, ↓reduceIte]
    by_cases hEle : prefixCount E (2 * r + 2) ≤ 2
    · simp only [hEle, ↓reduceIte]; split
      · exact le_rfl
      · positivity
    · have hDgt : ¬ prefixCount D (2 * r + 2) ≤ 2 := by omega
      simp only [hEle, hDgt, ↓reduceIte]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hden)
      exact_mod_cast (show prefixCount E (2 * r + 2) - 2 ≤ prefixCount D (2 * r + 2) - 2 by omega)

/-- All 3-matching cuts hold for `linearRampWeight` (`r ≥ 3`). -/
theorem linearRampWeight_three_matching {r : ℕ} (hr : 3 ≤ r)
    {A B C : Finset (Fin (3 * r + 1))}
    (hA : A.card = r) (hB : B.card = r) (hC : C.card = r)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    linearRampWeight r A + linearRampWeight r B + linearRampWeight r C ≤ 2 := by
  have hden : (0 : ℚ) < (r : ℚ) - 2 := by
    have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
    linarith
  have hle_raw : ∀ E : Finset (Fin (3 * r + 1)), linearRampWeight r E ≤ rawLinearRamp r E := by
    intro E; unfold linearRampWeight rawLinearRamp; split
    · split
      · exact le_rfl
      · positivity
    · exact le_rfl
  have hle1 : ∀ E : Finset (Fin (3 * r + 1)), E.card = r → rawLinearRamp r E ≤ 1 := by
    intro E hEc
    unfold rawLinearRamp; split
    · norm_num
    · have h1 : prefixCount E (2 * r + 2) - 2 ≤ r - 2 := by
        have := hEc ▸ prefixCount_le_card E (2 * r + 2); omega
      have h2 : ((r - 2 : ℕ) : ℚ) = (r : ℚ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ r)]; norm_num
      refine (div_le_one hden).2 ?_
      rw [← h2]; exact_mod_cast h1
  have hsum_pref : prefixCount A (2 * r + 2) + prefixCount B (2 * r + 2) +
      prefixCount C (2 * r + 2) ≤ 2 * r + 2 := by
    let P := (Finset.univ : Finset (Fin (3 * r + 1))).filter (fun x => x.val < 2 * r + 2)
    have hdisj12 : Disjoint (A.filter (fun x => x.val < 2 * r + 2))
        (B.filter (fun x => x.val < 2 * r + 2)) :=
      hAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdisj13 : Disjoint (A.filter (fun x => x.val < 2 * r + 2))
        (C.filter (fun x => x.val < 2 * r + 2)) :=
      hAC.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdisj23 : Disjoint (B.filter (fun x => x.val < 2 * r + 2))
        (C.filter (fun x => x.val < 2 * r + 2)) :=
      hBC.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsub : A.filter (fun x => x.val < 2 * r + 2) ∪
        B.filter (fun x => x.val < 2 * r + 2) ∪
        C.filter (fun x => x.val < 2 * r + 2) ⊆ P := by
      intro x hx
      simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
    have h1 := Finset.card_le_card hsub
    rw [card_union_three_disjoint hdisj12 hdisj13 hdisj23, card_filter_val_lt (by omega)] at h1
    exact h1
  have hraw : rawLinearRamp r A + rawLinearRamp r B + rawLinearRamp r C ≤ 2 := by
    by_cases ha : prefixCount A (2 * r + 2) ≤ 2
    · have : rawLinearRamp r A = 0 := by simp [rawLinearRamp, ha]
      have := hle1 B hB; have := hle1 C hC; linarith
    · by_cases hb : prefixCount B (2 * r + 2) ≤ 2
      · have : rawLinearRamp r B = 0 := by simp [rawLinearRamp, hb]
        have := hle1 A hA; have := hle1 C hC; linarith
      · by_cases hc : prefixCount C (2 * r + 2) ≤ 2
        · have : rawLinearRamp r C = 0 := by simp [rawLinearRamp, hc]
          have := hle1 A hA; have := hle1 B hB; linarith
        · unfold rawLinearRamp
          simp only [ha, hb, hc, ↓reduceIte]
          rw [← add_div, ← add_div]
          refine (div_le_iff₀ hden).2 ?_
          have hnat : (prefixCount A (2 * r + 2) - 2) + (prefixCount B (2 * r + 2) - 2) +
              (prefixCount C (2 * r + 2) - 2) ≤ 2 * (r - 2) := by omega
          have hq : ((prefixCount A (2 * r + 2) - 2 : ℕ) : ℚ) +
              ((prefixCount B (2 * r + 2) - 2 : ℕ) : ℚ) +
              ((prefixCount C (2 * r + 2) - 2 : ℕ) : ℚ) ≤ ((2 * (r - 2) : ℕ) : ℚ) := by
            exact_mod_cast hnat
          have hcast : ((2 * (r - 2) : ℕ) : ℚ) = 2 * ((r : ℚ) - 2) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num
          linarith
  have := hle_raw A; have := hle_raw B; have := hle_raw C
  linarith

/-- Double-counting helper: summing `|E ∩ A|` over all `r`-subsets `E` of `U` (`A ⊆ U`) equals
`|A| * C(|U| - 1, r - 1)` when `1 ≤ r`. -/
theorem sum_inter_card_powersetCard {α : Type*} [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) {r : ℕ} (hr : 1 ≤ r) :
    ∑ E ∈ U.powersetCard r, (E ∩ A).card = A.card * Nat.choose (U.card - 1) (r - 1) := by
  have h1 : ∑ E ∈ U.powersetCard r, (E ∩ A).card =
      ∑ E ∈ U.powersetCard r, ∑ x ∈ A, if x ∈ E then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro E _
    rw [← Finset.card_filter]
    congr 1; ext x; simp [Finset.mem_inter, and_comm]
  rw [h1, Finset.sum_comm]
  have hconst : ∀ x ∈ A, (∑ E ∈ U.powersetCard r, if x ∈ E then 1 else 0) =
      Nat.choose (U.card - 1) (r - 1) := by
    intro x hx
    rw [← Finset.card_filter]
    have hxU : x ∈ U := hAU hx
    have hbij : ((U.powersetCard r).filter (fun E => x ∈ E)).card =
        ((U.erase x).powersetCard (r - 1)).card := by
      apply Finset.card_bij (fun E _ => E.erase x)
      · intro E hE
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hE ⊢
        refine ⟨fun y hy => Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hy).1,
          hE.1.1 (Finset.mem_of_mem_erase hy)⟩, ?_⟩
        rw [Finset.card_erase_of_mem hE.2, hE.1.2]
      · intro E₁ hE₁ E₂ hE₂ heq
        have h1 := (Finset.mem_filter.1 hE₁).2
        have h2 := (Finset.mem_filter.1 hE₂).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro B hB
        rcases Finset.mem_powersetCard.1 hB with ⟨hBU, hBc⟩
        have hxB : x ∉ B := fun h => (Finset.mem_erase.1 (hBU h)).1 rfl
        refine ⟨insert x B, ?_, Finset.erase_insert hxB⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨fun y hy => ?_, ?_⟩, Finset.mem_insert_self x B⟩
        · rcases Finset.mem_insert.1 hy with rfl | hyB
          · exact hxU
          · exact Finset.mem_of_mem_erase (hBU hyB)
        · rw [Finset.card_insert_of_notMem hxB, hBc]; omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hxU]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

/-- **All `3r + 1` Kleitman Subuniverse Cuts Hold for `linearRampWeight` Across ALL `r ≥ 3`**
(`AS6` Theorem 3.2(1)). -/
theorem linearRampWeight_kleitman_cut {r : ℕ} (hr : 3 ≤ r) (v : Fin (3 * r + 1)) :
    ∑ E ∈ ((Finset.univ : Finset (Fin (3 * r + 1))).erase v).powersetCard r,
      linearRampWeight r E ≤ (Nat.choose (3 * r - 1) r : ℚ) := by
  let Uv := (Finset.univ : Finset (Fin (3 * r + 1))).erase v
  let Pv := Uv.powersetCard r
  let Pref : Finset (Fin (3 * r + 1)) := Finset.univ.filter (fun x => x.val < 2 * r + 2)
  let Av := Pref.erase v
  have hden : (0 : ℚ) < (r : ℚ) - 2 := by
    have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
    linarith
  have hUv_card : Uv.card = 3 * r := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]; omega
  have hPv_card : Pv.card = Nat.choose (3 * r) r := by
    rw [Finset.card_powersetCard, hUv_card]
  have hAv_sub : Av ⊆ Uv := fun x hx =>
    Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, Finset.mem_univ x⟩
  have hpref_eq : ∀ E ∈ Pv, prefixCount E (2 * r + 2) = (E ∩ Av).card := by
    intro E hE
    unfold prefixCount
    congr 1; ext x
    simp only [Av, Pref, Finset.mem_filter, Finset.mem_inter, Finset.mem_erase,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxE, hxlt⟩
      exact ⟨hxE, (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hE).1 hxE)).1, hxlt⟩
    · rintro ⟨hxE, _, hxlt⟩
      exact ⟨hxE, hxlt⟩
  have hsum_pref_nat : ∑ E ∈ Pv, prefixCount E (2 * r + 2) =
      Av.card * Nat.choose (3 * r - 1) (r - 1) := by
    rw [Finset.sum_congr rfl hpref_eq, sum_inter_card_powersetCard Uv Av hAv_sub (by omega),
      hUv_card]
  have hle_raw : ∑ E ∈ Pv, linearRampWeight r E ≤ ∑ E ∈ Pv, rawLinearRamp r E := by
    apply Finset.sum_le_sum
    intro E _
    unfold linearRampWeight rawLinearRamp
    split
    · split
      · exact le_rfl
      · positivity
    · exact le_rfl
  -- Exact binomial identities: `C(3r - 1, r) = 2 * C(3r - 1, r - 1)` and `C(3r, r) = 3 * C(3r - 1, r - 1)`
  have hch2 : Nat.choose (3 * r - 1) r = 2 * Nat.choose (3 * r - 1) (r - 1) :=
    choose_three_mul_sub_one (by omega)
  have hch3 : Nat.choose (3 * r) r = 3 * Nat.choose (3 * r - 1) (r - 1) := by
    have h2 := two_mul_choose_three_mul (r := r) (by omega)
    omega
  have hch2_q : (Nat.choose (3 * r - 1) r : ℚ) = 2 * (Nat.choose (3 * r - 1) (r - 1) : ℚ) := by
    exact_mod_cast hch2
  have hch3_q : (Nat.choose (3 * r) r : ℚ) = 3 * (Nat.choose (3 * r - 1) (r - 1) : ℚ) := by
    exact_mod_cast hch3
  by_cases hv : v.val < 2 * r + 2
  · -- Case `v < 2r + 2`: `Av.card = 2r + 1`, `|(Uv \ Av)| = r - 1`, so `prefixCount ≥ 1` everywhere
    -- and at most `2r + 1` sets have `prefixCount = 1`!
    have hv_in : v ∈ Pref := Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩
    have hAv_card : Av.card = 2 * r + 1 := by
      rw [Finset.card_erase_of_mem hv_in, card_filter_val_lt (by omega)]; omega
    have hcompl_card : (Uv \ Av).card = r - 1 := by
      rw [Finset.card_sdiff_of_subset hAv_sub, hUv_card, hAv_card]; omega
    have hpt : ∀ E ∈ Pv, rawLinearRamp r E =
        (((prefixCount E (2 * r + 2) : ℚ) - 2) / ((r : ℚ) - 2)) +
        (if prefixCount E (2 * r + 2) = 1 then (1 : ℚ) / ((r : ℚ) - 2) else 0) := by
      intro E hE
      have hge1 : 1 ≤ prefixCount E (2 * r + 2) := by
        rw [hpref_eq E hE]
        have hEc := (Finset.mem_powersetCard.1 hE).2
        have hEs : E \ Av ⊆ Uv \ Av :=
          Finset.sdiff_subset_sdiff (Finset.mem_powersetCard.1 hE).1 (Finset.Subset.refl _)
        have h1 := Finset.card_le_card hEs
        have h2 := Finset.card_sdiff_add_card_inter E Av
        omega
      unfold rawLinearRamp
      by_cases h1 : prefixCount E (2 * r + 2) = 1
      · rw [h1]; norm_num; ring
      · by_cases h2 : prefixCount E (2 * r + 2) = 2
        · rw [h2]; norm_num
        · have hgt2 : ¬ prefixCount E (2 * r + 2) ≤ 2 := by omega
          simp only [hgt2, h1, ↓reduceIte, add_zero, Nat.cast_sub (by omega : 2 ≤ prefixCount E (2 * r + 2))]
          push_cast; rfl
    have hcnt1 : (Pv.filter (fun E => prefixCount E (2 * r + 2) = 1)).card ≤ 2 * r + 1 := by
      have hsub : Pv.filter (fun E => prefixCount E (2 * r + 2) = 1) ⊆
          Av.image (fun x => insert x (Uv \ Av)) := by
        intro E hE
        simp only [Finset.mem_filter] at hE
        rcases hE with ⟨hEP, hpc1⟩
        rw [hpref_eq E hEP] at hpc1
        rcases Finset.card_eq_one.1 hpc1 with ⟨x, hx_eq⟩
        have hxE : x ∈ E ∧ x ∈ Av := Finset.mem_inter.1 (hx_eq ▸ Finset.mem_singleton_self x)
        have hEs : E \ Av ⊆ Uv \ Av :=
          Finset.sdiff_subset_sdiff (Finset.mem_powersetCard.1 hEP).1 (Finset.Subset.refl _)
        have hEcard := (Finset.mem_powersetCard.1 hEP).2
        have hdiff_c : (E \ Av).card = r - 1 := by
          have := Finset.card_sdiff_add_card_inter E Av; omega
        have hdiff_eq : E \ Av = Uv \ Av := Finset.eq_of_subset_of_card_le hEs (by omega)
        refine Finset.mem_image.2 ⟨x, hxE.2, ?_⟩
        ext y
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hy)
          · exact hxE.1
          · exact (Finset.mem_sdiff.1 (hdiff_eq.symm ▸ hy)).1
        · intro hyE
          by_cases hyA : y ∈ Av
          · left
            have : y ∈ E ∩ Av := Finset.mem_inter.2 ⟨hyE, hyA⟩
            rw [hx_eq, Finset.mem_singleton] at this; exact this
          · right; rw [← hdiff_eq]; exact Finset.mem_sdiff.2 ⟨hyE, hyA⟩
      calc (Pv.filter (fun E => prefixCount E (2 * r + 2) = 1)).card
          ≤ (Av.image (fun x => insert x (Uv \ Av))).card := Finset.card_le_card hsub
        _ ≤ Av.card := Finset.card_image_le
        _ = 2 * r + 1 := hAv_card
    have hsum_raw : ∑ E ∈ Pv, rawLinearRamp r E =
        (((∑ E ∈ Pv, (prefixCount E (2 * r + 2) : ℚ)) - 2 * (Pv.card : ℚ)) +
          ((Pv.filter (fun E => prefixCount E (2 * r + 2) = 1)).card : ℚ)) / ((r : ℚ) - 2) := by
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one_div, add_div]
      ring
    have hsum_pref_q : (∑ E ∈ Pv, (prefixCount E (2 * r + 2) : ℚ)) =
        (2 * r + 1 : ℚ) * (Nat.choose (3 * r - 1) (r - 1) : ℚ) := by
      rw [← Nat.cast_sum, hsum_pref_nat, hAv_card]; push_cast; rfl
    have hcnt1_q : ((Pv.filter (fun E => prefixCount E (2 * r + 2) = 1)).card : ℚ) ≤
        (2 * r + 1 : ℚ) := by exact_mod_cast hcnt1
    have hchoose_ge : 2 * r + 1 ≤ Nat.choose (3 * r - 1) (r - 1) := by
      have h1 : Nat.choose (3 * r - 1) 2 ≤ Nat.choose (3 * r - 1) (r - 1) := by
        have hstep : ∀ k : ℕ, 2 ≤ k → k ≤ r - 1 →
            Nat.choose (3 * r - 1) 2 ≤ Nat.choose (3 * r - 1) k := by
          intro k hk2 hkr
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk2' : k = 1
            · subst hk2'; exact le_rfl
            · have hprev := ih (by omega) (by omega)
              have hmono : Nat.choose (3 * r - 1) k ≤ Nat.choose (3 * r - 1) (k + 1) := by
                have h := Nat.choose_succ_right_eq (3 * r - 1) k
                have hle_coef : k + 1 ≤ 3 * r - 1 - k := by omega
                have hmul : Nat.choose (3 * r - 1) k * (k + 1) ≤
                    Nat.choose (3 * r - 1) (k + 1) * (k + 1) := by
                  calc Nat.choose (3 * r - 1) k * (k + 1)
                      ≤ Nat.choose (3 * r - 1) k * (3 * r - 1 - k) :=
                        Nat.mul_le_mul_left _ hle_coef
                    _ = Nat.choose (3 * r - 1) (k + 1) * (k + 1) := h.symm
                exact Nat.le_of_mul_le_mul_right hmul (by omega)
              exact le_trans hprev hmono
        exact hstep (r - 1) (by omega) le_rfl
      have h2 : 2 * (2 * r + 1) ≤ 2 * Nat.choose (3 * r - 1) 2 := by
        rw [Nat.choose_two_right]
        have hdiv : 2 * ((3 * r - 1) * (3 * r - 1 - 1) / 2) = (3 * r - 1) * (3 * r - 1 - 1) := by
          apply Nat.mul_div_cancel'
          exact Nat.even_mul_pred_self (3 * r - 1) |>.two_dvd
        rw [hdiv]
        have hsub : 3 * r - 1 - 1 = 3 * r - 2 := by omega
        rw [hsub]
        have hle1 : 2 * r + 1 ≤ 3 * r - 2 := by omega
        have hle2 : 2 ≤ 3 * r - 1 := by omega
        exact Nat.mul_le_mul hle2 hle1
      omega
    have hchoose_ge_q : (2 * r + 1 : ℚ) ≤ (Nat.choose (3 * r - 1) (r - 1) : ℚ) := by
      exact_mod_cast hchoose_ge
    have hsum_raw' : ∑ E ∈ Pv, rawLinearRamp r E =
        (((2 * r + 1 : ℚ) * (Nat.choose (3 * r - 1) (r - 1) : ℚ) -
          2 * (3 * (Nat.choose (3 * r - 1) (r - 1) : ℚ))) +
          ((Pv.filter (fun E => prefixCount E (2 * r + 2) = 1)).card : ℚ)) / ((r : ℚ) - 2) := by
      rw [hsum_raw, hsum_pref_q, hPv_card, hch3_q]
    have hbound : ∑ E ∈ Pv, rawLinearRamp r E ≤ (Nat.choose (3 * r - 1) r : ℚ) := by
      rw [hsum_raw', div_le_iff₀ hden, hch2_q]
      nlinarith
    exact le_trans hle_raw hbound
  · -- Case `2r + 2 ≤ v`: `Av.card = 2r + 2`, `|(Uv \ Av)| = r - 2`, so `prefixCount ≥ 2` EVERYWHERE!
    have hv_not : v ∉ Pref := by simp [Pref, hv]
    have hAv_card : Av.card = 2 * r + 2 := by
      dsimp only [Av]
      rw [Finset.erase_eq_of_notMem hv_not]
      exact card_filter_val_lt (by omega)
    have hcompl_card : (Uv \ Av).card = r - 2 := by
      rw [Finset.card_sdiff_of_subset hAv_sub, hUv_card, hAv_card]; omega
    have hpt : ∀ E ∈ Pv, rawLinearRamp r E =
        ((prefixCount E (2 * r + 2) : ℚ) - 2) / ((r : ℚ) - 2) := by
      intro E hE
      have hge2 : 2 ≤ prefixCount E (2 * r + 2) := by
        rw [hpref_eq E hE]
        have hEc := (Finset.mem_powersetCard.1 hE).2
        have hEs : E \ Av ⊆ Uv \ Av :=
          Finset.sdiff_subset_sdiff (Finset.mem_powersetCard.1 hE).1 (Finset.Subset.refl _)
        have h1 := Finset.card_le_card hEs
        have h2 := Finset.card_sdiff_add_card_inter E Av
        omega
      unfold rawLinearRamp
      by_cases h2 : prefixCount E (2 * r + 2) = 2
      · rw [h2]; norm_num
      · have hgt2 : ¬ prefixCount E (2 * r + 2) ≤ 2 := by omega
        simp only [hgt2, ↓reduceIte, Nat.cast_sub (by omega : 2 ≤ prefixCount E (2 * r + 2))]
        push_cast; rfl
    have hsum_raw : ∑ E ∈ Pv, rawLinearRamp r E = (Nat.choose (3 * r - 1) r : ℚ) := by
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, hsum_pref_nat, hAv_card, hPv_card]
      rw [hch3_q, hch2_q]
      have hne : (r : ℚ) - 2 ≠ 0 := ne_of_gt hden
      push_cast
      field_simp [hne]
      ring
    linarith

/-- Helper: exact sum of `rawLinearRamp r E` over all `r`-subsets of `Fin (3r + 1)`. -/
theorem rawLinearRamp_total {r : ℕ} (hr : 3 ≤ r) :
    ∑ E ∈ (Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r, rawLinearRamp r E =
      ((2 * (r : ℚ) ^ 2 - 4 * r - 2) / ((r - 2) * (3 * r + 1))) *
        (Nat.choose (3 * r + 1) r : ℚ) + (2 * r + 2 : ℚ) / (r - 2) := by
  let U := (Finset.univ : Finset (Fin (3 * r + 1)))
  let P := U.powersetCard r
  let Pref : Finset (Fin (3 * r + 1)) := U.filter (fun x => x.val < 2 * r + 2)
  have hPref_card : Pref.card = 2 * r + 2 := card_filter_val_lt (by omega)
  have hcompl_card : (U \ Pref).card = r - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hPref_card]; omega
  have hpref_eq : ∀ E ∈ P, prefixCount E (2 * r + 2) = (E ∩ Pref).card := by
    intro E _; unfold prefixCount; congr 1; ext x; simp [Pref, U]
  have hpt : ∀ E ∈ P, rawLinearRamp r E =
      (((prefixCount E (2 * r + 2) : ℚ) - 2) / ((r : ℚ) - 2)) +
      (if prefixCount E (2 * r + 2) = 1 then (1 : ℚ) / ((r : ℚ) - 2) else 0) := by
    intro E hE
    have hge1 : 1 ≤ prefixCount E (2 * r + 2) := by
      rw [hpref_eq E hE]
      have hEc := (Finset.mem_powersetCard.1 hE).2
      have hEs : E \ Pref ⊆ U \ Pref :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ E) (Finset.Subset.refl _)
      have h1 := Finset.card_le_card hEs
      have h2 := Finset.card_sdiff_add_card_inter E Pref
      omega
    unfold rawLinearRamp
    by_cases h1 : prefixCount E (2 * r + 2) = 1
    · rw [h1]; norm_num; ring
    · by_cases h2 : prefixCount E (2 * r + 2) = 2
      · rw [h2]; norm_num
      · have hgt2 : ¬ prefixCount E (2 * r + 2) ≤ 2 := by omega
        simp only [hgt2, h1, ↓reduceIte, add_zero, Nat.cast_sub (by omega : 2 ≤ prefixCount E (2 * r + 2))]
        push_cast; rfl
  have hcnt1 : (P.filter (fun E => prefixCount E (2 * r + 2) = 1)).card = 2 * r + 2 := by
    have heq : P.filter (fun E => prefixCount E (2 * r + 2) = 1) =
        Pref.image (fun x => insert x (U \ Pref)) := by
      ext E
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hEP, hpc1⟩
        rw [hpref_eq E hEP] at hpc1
        rcases Finset.card_eq_one.1 hpc1 with ⟨x, hx_eq⟩
        have hxE : x ∈ E ∧ x ∈ Pref := Finset.mem_inter.1 (hx_eq ▸ Finset.mem_singleton_self x)
        have hEs : E \ Pref ⊆ U \ Pref :=
          Finset.sdiff_subset_sdiff (Finset.subset_univ E) (Finset.Subset.refl _)
        have hEcard := (Finset.mem_powersetCard.1 hEP).2
        have hdiff_c : (E \ Pref).card = r - 1 := by
          have := Finset.card_sdiff_add_card_inter E Pref; omega
        have hdiff_eq : E \ Pref = U \ Pref := Finset.eq_of_subset_of_card_le hEs (by omega)
        refine ⟨x, hxE.2, ?_⟩
        ext y
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hy)
          · exact hxE.1
          · exact (Finset.mem_sdiff.1 (hdiff_eq.symm ▸ hy)).1
        · intro hyE
          by_cases hyA : y ∈ Pref
          · left
            have : y ∈ E ∩ Pref := Finset.mem_inter.2 ⟨hyE, hyA⟩
            rw [hx_eq, Finset.mem_singleton] at this; exact this
          · right; rw [← hdiff_eq]; exact Finset.mem_sdiff.2 ⟨hyE, hyA⟩
      · rintro ⟨x, hxPref, rfl⟩
        have hxnot : x ∉ U \ Pref := fun h => (Finset.mem_sdiff.1 h).2 hxPref
        have hc : (insert x (U \ Pref)).card = r := by
          rw [Finset.card_insert_of_notMem hxnot, hcompl_card]; omega
        have hEP : insert x (U \ Pref) ∈ P :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hc⟩
        refine ⟨hEP, ?_⟩
        rw [hpref_eq _ hEP]
        have hinter : insert x (U \ Pref) ∩ Pref = {x} := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | ⟨_, hnot⟩, hyP⟩
            · rfl
            · exact absurd hyP hnot
          · rintro rfl; exact ⟨Or.inl rfl, hxPref⟩
        rw [hinter, Finset.card_singleton]
    rw [heq, Finset.card_image_of_injOn, hPref_card]
    intro x₁ hx₁ x₂ hx₂ h
    dsimp only at h
    have hx1_in : x₁ ∈ insert x₂ (U \ Pref) := by rw [← h]; exact Finset.mem_insert_self x₁ _
    rcases Finset.mem_insert.1 hx1_in with h12 | hnot
    · exact h12
    · exact absurd hx₁ (Finset.mem_sdiff.1 hnot).2
  have hsum_pref_nat : ∑ E ∈ P, prefixCount E (2 * r + 2) =
      (2 * r + 2) * Nat.choose (3 * r) (r - 1) := by
    rw [Finset.sum_congr rfl hpref_eq, sum_inter_card_powersetCard U Pref (Finset.subset_univ _)
      (by omega), hPref_card]
    simp [U]
  have h0card : ((3 * r + 1 : ℚ) * (Nat.choose (3 * r) (r - 1) : ℚ)) =
      (r : ℚ) * (Nat.choose (3 * r + 1) r : ℚ) := by
    have hnat : (3 * r + 1) * Nat.choose (3 * r) (r - 1) = r * Nat.choose (3 * r + 1) r := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
      have h := Nat.add_one_mul_choose_eq (3 * (k + 1)) k
      change (3 * (k + 1) + 1) * Nat.choose (3 * (k + 1)) k =
        (k + 1) * Nat.choose (3 * (k + 1) + 1) (k + 1)
      linarith
    exact_mod_cast hnat
  have hden1 : (r : ℚ) - 2 ≠ 0 := by
    have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
    linarith
  have hden2 : (3 * r + 1 : ℚ) ≠ 0 := by positivity
  have h0eq : (Nat.choose (3 * r) (r - 1) : ℚ) =
      (r : ℚ) * (Nat.choose (3 * r + 1) r : ℚ) / (3 * r + 1 : ℚ) := by
    field_simp [hden2]; linarith
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one_div, hcnt1, ← Nat.cast_sum, hsum_pref_nat]
  have hPcard : P.card = Nat.choose (3 * r + 1) r := by simp [P, U, Finset.card_powersetCard]
  rw [hPcard]
  push_cast
  rw [h0eq]
  field_simp [hden1, hden2]
  ring

/-- **Analytic Lower Bound on Linear-Ramp Surplus (`AS6` Theorem 3.2(2)):**
For all `r ≥ 3`,
`W(y*^(r)) - |A_1(3r + 1, r)| ≥ (r(r^2 - 8r + 3) / (3(r - 2)(r + 1)(3r + 1))) * C(3r + 1, r) + (2r + 2) / (r - 2)`. -/
theorem linearRampWeight_sub_starTwo_ge {r : ℕ} (hr : 3 ≤ r) :
    ((r * ((r : ℚ) ^ 2 - 8 * r + 3)) / (3 * (r - 2) * (r + 1) * (3 * r + 1))) *
      (Nat.choose (3 * r + 1) r : ℚ) + (2 * r + 2 : ℚ) / (r - 2) ≤
    (∑ E ∈ (Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r, linearRampWeight r E) -
      ((starTwoFamily (3 * r + 1) r).card : ℚ) := by
  let P := (Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r
  have hden : (0 : ℚ) < (r : ℚ) - 2 := by
    have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
    linarith
  have hsplit : ∑ E ∈ P, linearRampWeight r E =
      (∑ E ∈ P, rawLinearRamp r E) - ∑ E ∈ raneyZeroFamily r, rawLinearRamp r E := by
    have hZsub : raneyZeroFamily r ⊆ P := Finset.filter_subset _ _
    have hpt : ∀ E ∈ P, linearRampWeight r E =
        rawLinearRamp r E - (if E ∈ raneyZeroFamily r then rawLinearRamp r E else 0) := by
      intro E _; unfold linearRampWeight; split <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_filter]
    have hflt : P.filter (fun E => E ∈ raneyZeroFamily r) = raneyZeroFamily r := by
      ext E; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hZsub h
    rw [hflt]
  have hZ_le : ∑ E ∈ raneyZeroFamily r, rawLinearRamp r E ≤
      ((2 : ℚ) / 3) * ((raneyZeroFamily r).card : ℚ) := by
    calc ∑ E ∈ raneyZeroFamily r, rawLinearRamp r E
        ≤ ∑ _E ∈ raneyZeroFamily r, ((2 : ℚ) / 3) := by
          apply Finset.sum_le_sum
          intro E hE
          have h3 := ((mem_raneyZeroFamily_iff E).1 hE).2 (2 * r + 2) (by omega)
          unfold rawLinearRamp
          split
          · norm_num
          · rename_i hgt
            rw [div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 3)]
            have hnat : 3 * (prefixCount E (2 * r + 2) - 2) ≤ 2 * (r - 2) := by omega
            have hq : (3 : ℚ) * ((prefixCount E (2 * r + 2) - 2 : ℕ) : ℚ) ≤
                (2 : ℚ) * ((r - 2 : ℕ) : ℚ) := by exact_mod_cast hnat
            have hr2 : ((r - 2 : ℕ) : ℚ) = (r : ℚ) - 2 := by
              rw [Nat.cast_sub (by omega : 2 ≤ r)]; norm_num
            rw [hr2] at hq
            linarith
      _ = ((2 : ℚ) / 3) * ((raneyZeroFamily r).card : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hZeq : ((raneyZeroFamily r).card : ℚ) = (Nat.choose (3 * r + 1) r : ℚ) / (r + 1 : ℚ) := by
    have hZcard : ((r + 1 : ℚ) * ((raneyZeroFamily r).card : ℚ)) = (Nat.choose (3 * r + 1) r : ℚ) := by
      exact_mod_cast raneyZeroFamily_card r
    have hden1 : (r + 1 : ℚ) ≠ 0 := by positivity
    field_simp [hden1]; linarith
  rw [hsplit, rawLinearRamp_total hr, starTwoFamily_card_diag_rat (by omega)]
  have hden_r2 : (r : ℚ) - 2 ≠ 0 := ne_of_gt hden
  have hden_r1 : (r + 1 : ℚ) ≠ 0 := by positivity
  have hden_3r1 : (3 * r + 1 : ℚ) ≠ 0 := by positivity
  have halg : ((2 * (r : ℚ) ^ 2 - 4 * r - 2) / ((r - 2) * (3 * r + 1))) *
      (Nat.choose (3 * r + 1) r : ℚ) + (2 * r + 2 : ℚ) / (r - 2) -
      (2 / 3) * ((Nat.choose (3 * r + 1) r : ℚ) / (r + 1)) -
      ((5 * r + 1 : ℚ) / (3 * (3 * r + 1))) * (Nat.choose (3 * r + 1) r : ℚ) =
      ((r * ((r : ℚ) ^ 2 - 8 * r + 3)) / (3 * (r - 2) * (r + 1) * (3 * r + 1))) *
        (Nat.choose (3 * r + 1) r : ℚ) + (2 * r + 2 : ℚ) / (r - 2) := by
    field_simp [hden_r2, hden_r1, hden_3r1]
    ring
  rw [hZeq] at hZ_le
  linarith

/-- Strict linear-ramp overshoot for ALL `r ≥ 8`. -/
theorem linearRampWeight_gt_starTwo_ge_8 {r : ℕ} (hr : 8 ≤ r) :
    ((starTwoFamily (3 * r + 1) r).card : ℚ) <
      ∑ E ∈ (Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r, linearRampWeight r E := by
  have hge := linearRampWeight_sub_starTwo_ge (show 3 ≤ r by omega)
  have hpos_ch : (0 : ℚ) < (Nat.choose (3 * r + 1) r : ℚ) := by
    exact_mod_cast Nat.choose_pos (show r ≤ 3 * r + 1 by omega)
  have hrq : (8 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hpos_poly : (0 : ℚ) < (r : ℚ) ^ 2 - 8 * r + 3 := by nlinarith
  have hpos_r2 : (0 : ℚ) < (r : ℚ) - 2 := by linarith
  have hpos_term1 : (0 : ℚ) <
      ((r * ((r : ℚ) ^ 2 - 8 * r + 3)) / (3 * (r - 2) * (r + 1) * (3 * r + 1))) *
        (Nat.choose (3 * r + 1) r : ℚ) := by positivity
  have hpos_term2 : (0 : ℚ) < (2 * (r : ℚ) + 2) / ((r : ℚ) - 2) := by positivity
  linarith

/-- Sharp pure-kernel overshoot at `r = 7` (closing the `r = 7` hole of `Theorem 4B`):
every `E ∈ raneyZeroFamily 7` has `prefixCount E 16 ≤ 5`, and those with `prefixCount E 16 = 5`
split into `E ∩ [16] ∈ raneyZeroFamily 5` (`728` choices) and `E ∩ {17..21}` (`C(5, 2) = 10`
choices), bounding `∑_{E ∈ Z_7} rawLinearRamp 7 E ≤ (2/5) * 21318 + (1/5) * 7280 = 49916 / 5`
and yielding `W(y*^(7)) ≥ 477236 / 5 > 93024 = |A_1(22, 7)|`. -/
theorem linearRampWeight_gt_starTwo_7 :
    ((starTwoFamily 22 7).card : ℚ) <
      ∑ E ∈ (Finset.univ : Finset (Fin 22)).powersetCard 7, linearRampWeight 7 E := by
  let P := (Finset.univ : Finset (Fin (3 * 7 + 1))).powersetCard 7
  have hsplit : ∑ E ∈ P, linearRampWeight 7 E =
      (∑ E ∈ P, rawLinearRamp 7 E) - ∑ E ∈ raneyZeroFamily 7, rawLinearRamp 7 E := by
    have hZsub : raneyZeroFamily 7 ⊆ P := Finset.filter_subset _ _
    have hpt : ∀ E ∈ P, linearRampWeight 7 E =
        rawLinearRamp 7 E - (if E ∈ raneyZeroFamily 7 then rawLinearRamp 7 E else 0) := by
      intro E _; unfold linearRampWeight; split <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_filter]
    have hflt : P.filter (fun E => E ∈ raneyZeroFamily 7) = raneyZeroFamily 7 := by
      ext E; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hZsub h
    rw [hflt]
  -- Bound `|{E ∈ raneyZeroFamily 7 | prefixCount E 16 = 5}| ≤ 728 * 10 = 7280`
  let Z7_5 := (raneyZeroFamily 7).filter (fun E => prefixCount E 16 = 5)
  let top5 : Finset (Fin (3 * 7 + 1)) := Finset.univ.filter (fun x => 17 ≤ x.val)
  have htop5_card : top5.card = 5 := by
    simpa [top5] using card_filter_val_ge (n := 3 * 7 + 1) (k := 17) (by omega)
  have h16not_of_mem : ∀ E ∈ Z7_5, (⟨16, by omega⟩ : Fin (3 * 7 + 1)) ∉ E := by
    intro E hE h16
    rcases Finset.mem_filter.1 hE with ⟨hEZ, hpc5⟩
    have h17 := ((mem_raneyZeroFamily_iff E).1 hEZ).2 17 (by omega)
    have hsub : E.filter (fun x => x.val < 16) ⊂ E.filter (fun x => x.val < 17) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩,
        fun heq => by
          have hmem : (⟨16, by omega⟩ : Fin (3 * 7 + 1)) ∈ E.filter (fun x => x.val < 17) :=
            Finset.mem_filter.2 ⟨h16, show (16 : ℕ) < 17 by omega⟩
          rw [← heq] at hmem
          have hlt := (Finset.mem_filter.1 hmem).2
          change (16 : ℕ) < 16 at hlt; omega⟩
    have hlt := Finset.card_lt_card hsub
    change prefixCount E 16 < prefixCount E 17 at hlt
    omega
  have hZ7_5_card : Z7_5.card ≤ (raneyZeroFamily 5).card * (top5.powersetCard 2).card := by
    rw [← Finset.card_product]
    let f1 : Finset (Fin (3 * 7 + 1)) → Finset (Fin (3 * 5 + 1)) :=
      fun E => Finset.univ.filter (fun x : Fin (3 * 5 + 1) => (⟨x.val, by omega⟩ : Fin (3 * 7 + 1)) ∈ E)
    let f2 : Finset (Fin (3 * 7 + 1)) → Finset (Fin (3 * 7 + 1)) :=
      fun E => E.filter (fun x : Fin (3 * 7 + 1) => 17 ≤ x.val)
    let φ : Finset (Fin (3 * 7 + 1)) → Finset (Fin (3 * 5 + 1)) × Finset (Fin (3 * 7 + 1)) :=
      fun E => (f1 E, f2 E)
    have hZ7_5_mem : ∀ E ∈ Z7_5, E ∈ raneyZeroFamily 7 ∧ prefixCount E 16 = 5 := fun E hE =>
      Finset.mem_filter.1 hE
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro E hE_coe
      have hE : E ∈ Z7_5 := Finset.mem_coe.1 hE_coe
      have hEZ : E ∈ raneyZeroFamily 7 := (hZ7_5_mem E hE).1
      have hpc5 : prefixCount E 16 = 5 := (hZ7_5_mem E hE).2
      have hEc : E.card = 7 := ((mem_raneyZeroFamily_iff E).1 hEZ).1
      have hpref : ∀ m ≤ 3 * 7 + 1, 3 * prefixCount E m ≤ m := ((mem_raneyZeroFamily_iff E).1 hEZ).2
      have h16not : (⟨16, by omega⟩ : Fin (3 * 7 + 1)) ∉ E := h16not_of_mem E hE
      have hE1_card : (f1 E).card = 5 := by
        have hbij : (f1 E).card = prefixCount E 16 := by
          unfold prefixCount
          apply Finset.card_bij (fun x _ => (⟨x.val, by omega⟩ : Fin (3 * 7 + 1)))
          · intro x hx; simp only [f1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact Finset.mem_filter.2 ⟨hx, x.isLt⟩
          · intro x₁ _ x₂ _ h; ext; exact Fin.mk.inj h
          · intro y hy; simp only [Finset.mem_filter] at hy
            exact ⟨⟨y.val, hy.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy.1⟩, Fin.ext rfl⟩
        exact hbij.trans hpc5
      have hE1_Z5 : f1 E ∈ raneyZeroFamily 5 := by
        rw [mem_raneyZeroFamily_iff]
        refine ⟨hE1_card, fun m hm => ?_⟩
        have hpeq : prefixCount (f1 E) m = prefixCount E m := by
          unfold prefixCount
          apply Finset.card_bij (fun x _ => (⟨x.val, by omega⟩ : Fin (3 * 7 + 1)))
          · intro x hx
            simp only [f1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact Finset.mem_filter.2 ⟨hx.1, hx.2⟩
          · intro x₁ _ x₂ _ h; ext; exact Fin.mk.inj h
          · intro y hy
            simp only [Finset.mem_filter] at hy
            refine ⟨⟨y.val, by omega⟩, ?_, Fin.ext rfl⟩
            exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hy.1⟩, hy.2⟩
        rw [hpeq]; exact hpref m (by omega)
      have hE2_card : (f2 E).card = 2 := by
        have hpart := Finset.card_filter_add_card_filter_not (s := E) (p := fun x => x.val < 16)
        have hneg : E.filter (fun x => ¬ x.val < 16) = f2 E := by
          ext y
          simp only [f2, Finset.mem_filter, not_lt]
          refine and_congr_right fun hyE => ?_
          constructor
          · intro hge
            by_cases h16 : y.val = 16
            · exfalso
              have hy : y = ⟨16, by omega⟩ := Fin.ext h16
              exact h16not (hy ▸ hyE)
            · omega
          · intro h17; omega
        rw [hneg] at hpart
        change prefixCount E 16 + (f2 E).card = E.card at hpart
        omega
      have hE2_mem : f2 E ∈ top5.powersetCard 2 := by
        rw [Finset.mem_powersetCard]
        exact ⟨fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ y, (Finset.mem_filter.1 hy).2⟩,
          hE2_card⟩
      rw [Finset.mem_coe, Finset.mem_product]
      exact ⟨hE1_Z5, hE2_mem⟩
    · intro A hA B hB heq
      have h16A : (⟨16, by omega⟩ : Fin (3 * 7 + 1)) ∉ A := h16not_of_mem A (Finset.mem_coe.1 hA)
      have h16B : (⟨16, by omega⟩ : Fin (3 * 7 + 1)) ∉ B := h16not_of_mem B (Finset.mem_coe.1 hB)
      rcases Prod.mk.inj heq with ⟨heq1, heq2⟩
      ext y
      by_cases hy16 : y.val < 16
      · have h := Finset.ext_iff.1 heq1 ⟨y.val, hy16⟩
        simpa [f1] using h
      · by_cases hyeq : y.val = 16
        · have hy : y = ⟨16, by omega⟩ := Fin.ext hyeq
          rw [hy]; exact iff_of_false h16A h16B
        · have hy17 : 17 ≤ y.val := by omega
          have h := Finset.ext_iff.1 heq2 y
          simpa [f2, hy17] using h
  have hZ5_card : (raneyZeroFamily 5).card = 728 := by
    have h := raneyZeroFamily_card 5
    have hc : Nat.choose (3 * 5 + 1) 5 = 4368 := by decide
    omega
  have hZ7_card : (raneyZeroFamily 7).card = 21318 := by
    have h := raneyZeroFamily_card 7
    have hc : Nat.choose (3 * 7 + 1) 7 = 170544 := by decide
    omega
  have htop5_pow : (top5.powersetCard 2).card = 10 := by
    rw [Finset.card_powersetCard, htop5_card]; decide
  have hZ7_5_le : Z7_5.card ≤ 7280 := by
    rw [hZ5_card, htop5_pow] at hZ7_5_card; exact hZ7_5_card
  have hZ7_sum_le : ∑ E ∈ raneyZeroFamily 7, rawLinearRamp 7 E ≤ (49916 : ℚ) / 5 := by
    have hpt : ∀ E ∈ raneyZeroFamily 7, rawLinearRamp 7 E ≤
        (2 : ℚ) / 5 + (if prefixCount E 16 = 5 then (1 : ℚ) / 5 else 0) := by
      intro E hE
      have hpc5 : prefixCount E 16 ≤ 5 := by
        have := ((mem_raneyZeroFamily_iff E).1 hE).2 16 (by omega); omega
      unfold rawLinearRamp
      change (if prefixCount E 16 ≤ 2 then 0 else ((prefixCount E 16 - 2 : ℕ) : ℚ) / ((7 : ℚ) - 2)) ≤ _
      by_cases h5 : prefixCount E 16 = 5
      · rw [h5]; norm_num
      · simp only [h5, ↓reduceIte, add_zero]
        by_cases h2 : prefixCount E 16 ≤ 2
        · simp only [h2, ↓reduceIte]; norm_num
        · simp only [h2, ↓reduceIte]
          have hle4 : prefixCount E 16 - 2 ≤ 2 := by omega
          have hq : ((prefixCount E 16 - 2 : ℕ) : ℚ) ≤ 2 := by exact_mod_cast hle4
          linarith
    calc ∑ E ∈ raneyZeroFamily 7, rawLinearRamp 7 E
        ≤ ∑ E ∈ raneyZeroFamily 7,
            ((2 : ℚ) / 5 + (if prefixCount E 16 = 5 then (1 : ℚ) / 5 else 0)) :=
          Finset.sum_le_sum hpt
      _ = ((2 : ℚ) / 5) * ((raneyZeroFamily 7).card : ℚ) +
          ((1 : ℚ) / 5) * (Z7_5.card : ℚ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul]
          ring
      _ ≤ ((2 : ℚ) / 5) * 21318 + ((1 : ℚ) / 5) * 7280 := by
          rw [hZ7_card]
          have hq : (Z7_5.card : ℚ) ≤ 7280 := by exact_mod_cast hZ7_5_le
          linarith
      _ = (49916 : ℚ) / 5 := by norm_num
  have hraw7 := rawLinearRamp_total (r := 7) (by omega)
  have hch22 : (Nat.choose 22 7 : ℚ) = 170544 := by norm_num [Nat.choose]
  have hstar7 : ((starTwoFamily 22 7).card : ℚ) = 93024 := by
    rw [starTwoFamily_card (by omega)]
    have hc : Nat.choose 22 7 - Nat.choose 20 7 = 93024 := by decide
    exact_mod_cast hc
  change ((starTwoFamily 22 7).card : ℚ) < ∑ E ∈ P, linearRampWeight 7 E
  rw [hsplit, hraw7, hstar7]
  have hch22' : (Nat.choose (3 * 7 + 1) 7 : ℚ) = 170544 := hch22
  rw [hch22']
  linarith

/-- **Universal Parity-Free Linear-Ramp Cone-LP Barrier (`AS6` Theorem 3.2, ALL `r ≥ 7`):**
For EVERY `r ≥ 7` without parity gaps (closing the cases `r = 7, 8, 10` left open by the half-integral barrier), the
`J(F) ≥ 2` cone-LP feasible witness `linearRampWeight r` strictly exceeds `|A_1(3r + 1, r)|`. -/
theorem linearRampWeight_gt_starTwo {r : ℕ} (hr : 7 ≤ r) :
    ((starTwoFamily (3 * r + 1) r).card : ℚ) <
      ∑ E ∈ (Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r, linearRampWeight r E := by
  by_cases hr7 : r = 7
  · subst hr7; exact linearRampWeight_gt_starTwo_7
  · exact linearRampWeight_gt_starTwo_ge_8 (by omega)

end ErdosMatching5
