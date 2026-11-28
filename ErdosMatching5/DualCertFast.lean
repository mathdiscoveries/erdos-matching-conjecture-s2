/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosMatching5.ShiftingAndReduction
public import ErdosMatching5.AllRAndRefutation

import Mathlib.Tactic

/-!
# Fast Pure-Kernel Radix-8 Tree Verifier for Scaled `[3r]`-Board LP Dual Certificates

Provides an `O(N + M)` pure-kernel verifier (`checkScaledBoardCert`, ZERO `native_decide`,
ZERO `sorry`, standard axioms only) for scaled natural-number LP dual certificates on the
`[3r]`-board (`nSets ≤ 8192`, supporting `r = 4` with `495` 4-sets and `r = 5` with `3,003`
5-sets):

1. **Depth-4 Radix-8 + Binary Root Tree (`T1`–`T5`, capacity `8192`):**
   `get` and `addAt` take at most 5 constructor pattern matches (`O(1)` kernel steps), avoiding
   quadratic list scans over `3,003` columns.
2. **Bitmask Disjointness & `O(r)` Top-Suffix Length:**
   Bitmask `&&&` disjointness (`disjoint_toFinset_of_bitmask_and_eq_zero`) and reverse-scan
   `fastTopSuffixLen` (`fastTopSuffixLen_eq_card_topSuffix`) cut column setup by >100×.
3. **General Scaled Branch Dual Certificate Soundness (`card_le_of_scaledBoardCert`):**
   Supports arbitrary common integer scale `scaleD ≥ 1`, forced-one Gale downsets (`forcedOnes`),
   forced-zero Gale upsets (`forcedZeros`), Raney forced zeros, self-disjoint `avoidJ`-avoiders,
   Gale cover inequalities (`covTerms`), 3-matching cuts (`partTerms`), and `avoidJ`-avoider
   2-matching cuts (`pairTerms`, valid under `¬ HasDisjointAvoiders avoidJ F`).
4. **Compressed `J ≥ 2` Avoider Partition (`exists_compressed_avoiders_2`):**
   Compresses any disjoint `{0, 1}`-avoiders in a shifted `r`-uniform `NoThreeMatching` family on
   `Fin (3r + 1)` to a partition `B' ⊔ C' = {2, …, 2r + 1}` on `Fin (3r)` with `2 ∈ B'`,
   immediately forbidding `{0, 1, 2r + 2, …, 3r - 1}` from `F₀`.
-/

@[expose] public section

namespace ErdosMatching5.DualCertFast

open ErdosMatching5

/-! ## 1. Fixed-Depth Radix-8 Tree (`T1`..`T5`, Capacity `8,192`) -/

structure T1 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  a6 : α
  a7 : α

def T1.const {α : Type} (v : α) : T1 α := ⟨v, v, v, v, v, v, v, v⟩

def T1.get {α : Type} (t : T1 α) (i : ℕ) : α :=
  match i with
  | 0 => t.a0
  | 1 => t.a1
  | 2 => t.a2
  | 3 => t.a3
  | 4 => t.a4
  | 5 => t.a5
  | 6 => t.a6
  | _ => t.a7

def T1.set {α : Type} (t : T1 α) (i : ℕ) (v : α) : T1 α :=
  match i with
  | 0 => { t with a0 := v }
  | 1 => { t with a1 := v }
  | 2 => { t with a2 := v }
  | 3 => { t with a3 := v }
  | 4 => { t with a4 := v }
  | 5 => { t with a5 := v }
  | 6 => { t with a6 := v }
  | _ => { t with a7 := v }

def T1.addAt (t : T1 ℕ) (i v : ℕ) : T1 ℕ :=
  match i with
  | 0 => { t with a0 := t.a0 + v }
  | 1 => { t with a1 := t.a1 + v }
  | 2 => { t with a2 := t.a2 + v }
  | 3 => { t with a3 := t.a3 + v }
  | 4 => { t with a4 := t.a4 + v }
  | 5 => { t with a5 := t.a5 + v }
  | 6 => { t with a6 := t.a6 + v }
  | _ => { t with a7 := t.a7 + v }

def T1.sumFn (f : ℕ → ℕ) (base : ℕ) : ℕ :=
  f base + f (base + 1) + f (base + 2) + f (base + 3) +
  f (base + 4) + f (base + 5) + f (base + 6) + f (base + 7)

def T1.sumW (t : T1 ℕ) (x : ℕ → ℕ) (base : ℕ) : ℕ :=
  t.a0 * x base + t.a1 * x (base + 1) + t.a2 * x (base + 2) + t.a3 * x (base + 3) +
  t.a4 * x (base + 4) + t.a5 * x (base + 5) + t.a6 * x (base + 6) + t.a7 * x (base + 7)

theorem T1.get_set_eq {α : Type} (t : T1 α) {i : ℕ} (hi : i < 8) (v : α) :
    (t.set i v).get i = v := by
  interval_cases i <;> rfl

theorem T1.get_set_ne {α : Type} (t : T1 α) {i j : ℕ} (hi : i < 8) (hj : j < 8) (hne : j ≠ i)
    (v : α) : (t.set i v).get j = t.get j := by
  interval_cases i <;> interval_cases j <;> first | contradiction | rfl

theorem T1.sumW_eq_sumFn (t : T1 ℕ) (x : ℕ → ℕ) (base : ℕ) :
    t.sumW x base = T1.sumFn (fun k => t.get (k - base) * x k) base := by
  simp [T1.sumW, T1.sumFn, T1.get]

theorem T1.sumW_const_zero (x : ℕ → ℕ) (base : ℕ) :
    (T1.const 0).sumW x base = 0 := by
  simp [T1.const, T1.sumW]

theorem T1.sumW_addAt (t : T1 ℕ) {i : ℕ} (hi : i < 8) (v : ℕ) (x : ℕ → ℕ) (base : ℕ) :
    (t.addAt i v).sumW x base = t.sumW x base + v * x (base + i) := by
  interval_cases i <;> simp only [T1.addAt, T1.sumW, Nat.add_zero] <;> ring

theorem T1.sumFn_le {f g : ℕ → ℕ} {base : ℕ}
    (h : ∀ k, base ≤ k → k < base + 8 → f k ≤ g k) :
    T1.sumFn f base ≤ T1.sumFn g base := by
  have h0 := h base (by omega) (by omega)
  have h1 := h (base + 1) (by omega) (by omega)
  have h2 := h (base + 2) (by omega) (by omega)
  have h3 := h (base + 3) (by omega) (by omega)
  have h4 := h (base + 4) (by omega) (by omega)
  have h5 := h (base + 5) (by omega) (by omega)
  have h6 := h (base + 6) (by omega) (by omega)
  have h7 := h (base + 7) (by omega) (by omega)
  dsimp [T1.sumFn]; omega

theorem T1.sumFn_add (f g : ℕ → ℕ) (base : ℕ) :
    T1.sumFn (fun k => f k + g k) base = T1.sumFn f base + T1.sumFn g base := by
  dsimp [T1.sumFn]; ring

theorem T1.sumFn_mul_left (c : ℕ) (f : ℕ → ℕ) (base : ℕ) :
    T1.sumFn (fun k => c * f k) base = c * T1.sumFn f base := by
  dsimp [T1.sumFn]; ring

theorem T1.sumFn_eq_range (f : ℕ → ℕ) (base : ℕ) :
    T1.sumFn f base = ((List.range 8).map (fun d => f (base + d))).sum := by
  dsimp [T1.sumFn]
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr]; simp; omega

structure T2 (α : Type) where
  c : T1 (T1 α)

def T2.const {α : Type} (v : α) : T2 α := ⟨T1.const (T1.const v)⟩
def T2.get {α : Type} (t : T2 α) (i : ℕ) : α := (t.c.get (i / 8)).get (i % 8)
def T2.set {α : Type} (t : T2 α) (i : ℕ) (v : α) : T2 α :=
  let q := i / 8
  ⟨t.c.set q ((t.c.get q).set (i % 8) v)⟩
def T2.addAt (t : T2 ℕ) (i v : ℕ) : T2 ℕ :=
  let q := i / 8
  ⟨t.c.set q ((t.c.get q).addAt (i % 8) v)⟩
def T2.sumFn (f : ℕ → ℕ) (base : ℕ) : ℕ :=
  T1.sumFn f base + T1.sumFn f (base + 8) + T1.sumFn f (base + 16) + T1.sumFn f (base + 24) +
  T1.sumFn f (base + 32) + T1.sumFn f (base + 40) + T1.sumFn f (base + 48) + T1.sumFn f (base + 56)
def T2.sumW (t : T2 ℕ) (x : ℕ → ℕ) (base : ℕ) : ℕ :=
  t.c.a0.sumW x base + t.c.a1.sumW x (base + 8) + t.c.a2.sumW x (base + 16) +
  t.c.a3.sumW x (base + 24) + t.c.a4.sumW x (base + 32) + t.c.a5.sumW x (base + 40) +
  t.c.a6.sumW x (base + 48) + t.c.a7.sumW x (base + 56)

theorem T2.get_set_eq {α : Type} (t : T2 α) {i : ℕ} (hi : i < 64) (v : α) :
    (t.set i v).get i = v := by
  dsimp [T2.get, T2.set]
  rw [T1.get_set_eq _ (by omega), T1.get_set_eq _ (by omega)]

theorem T2.get_set_ne {α : Type} (t : T2 α) {i j : ℕ} (hi : i < 64) (hj : j < 64) (hne : j ≠ i)
    (v : α) : (t.set i v).get j = t.get j := by
  dsimp [T2.get, T2.set]
  by_cases hq : j / 8 = i / 8
  · rw [hq, T1.get_set_eq _ (by omega)]
    exact T1.get_set_ne _ (by omega) (by omega) (by omega) v
  · rw [T1.get_set_ne _ (by omega) (by omega) hq]

theorem T2.sumW_const_zero (x : ℕ → ℕ) (base : ℕ) : (T2.const 0).sumW x base = 0 := by
  simp [T2.const, T1.const, T2.sumW, T1.sumW]

theorem T2.sumW_addAt (t : T2 ℕ) {i : ℕ} (hi : i < 64) (v : ℕ) (x : ℕ → ℕ) (base : ℕ) :
    (t.addAt i v).sumW x base = t.sumW x base + v * x (base + i) := by
  dsimp only [T2.addAt, T2.sumW]
  have hq : i / 8 < 8 := by omega
  have hr : i % 8 < 8 := by omega
  interval_cases hdiv : i / 8
  · simp only [T1.set, T1.get, T1.sumW_addAt _ hr]; rw [show base + i % 8 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T1.sumW_addAt _ hr]; rw [show base + 8 + i % 8 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T1.sumW_addAt _ hr]; rw [show base + 16 + i % 8 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T1.sumW_addAt _ hr]; rw [show base + 24 + i % 8 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T1.sumW_addAt _ hr]; rw [show base + 32 + i % 8 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T1.sumW_addAt _ hr]; rw [show base + 40 + i % 8 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T1.sumW_addAt _ hr]; rw [show base + 48 + i % 8 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T1.sumW_addAt _ hr]; rw [show base + 56 + i % 8 = base + i by omega]; ring

theorem T2.sumW_eq_sumFn (t : T2 ℕ) (x : ℕ → ℕ) (base : ℕ) :
    t.sumW x base = T2.sumFn (fun k => t.get (k - base) * x k) base := by
  have hblock : ∀ q : ℕ, q < 8 →
      (t.c.get q).sumW x (base + 8 * q) =
        T1.sumFn (fun k => t.get (k - base) * x k) (base + 8 * q) := by
    intro q hq
    rw [T1.sumW_eq_sumFn]
    have hcongr : ∀ d < 8,
        (t.c.get q).get (base + 8 * q + d - (base + 8 * q)) =
        t.get (base + 8 * q + d - base) := by
      intro d hd
      dsimp [T2.get]
      have h1 : base + 8 * q + d - (base + 8 * q) = d := by omega
      have h2 : (base + 8 * q + d - base) / 8 = q := by omega
      have h3 : (base + 8 * q + d - base) % 8 = d := by omega
      rw [h1, h2, h3]
    dsimp [T1.sumFn]
    have h0 := hcongr 0 (by omega); simp only [Nat.add_zero] at h0
    have h1 := hcongr 1 (by omega); have h2 := hcongr 2 (by omega)
    have h3 := hcongr 3 (by omega); have h4 := hcongr 4 (by omega)
    have h5 := hcongr 5 (by omega); have h6 := hcongr 6 (by omega)
    have h7 := hcongr 7 (by omega)
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  dsimp [T2.sumW, T2.sumFn]
  have b0 := hblock 0 (by omega); simp only [T1.get, Nat.mul_zero, Nat.add_zero] at b0
  have b1 := hblock 1 (by omega); simp only [T1.get, Nat.mul_one] at b1
  have b2 := hblock 2 (by omega); simp only [T1.get] at b2
  have b3 := hblock 3 (by omega); simp only [T1.get] at b3
  have b4 := hblock 4 (by omega); simp only [T1.get] at b4
  have b5 := hblock 5 (by omega); simp only [T1.get] at b5
  have b6 := hblock 6 (by omega); simp only [T1.get] at b6
  have b7 := hblock 7 (by omega); simp only [T1.get] at b7
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

theorem T2.sumFn_le {f g : ℕ → ℕ} {base : ℕ}
    (h : ∀ k, base ≤ k → k < base + 64 → f k ≤ g k) :
    T2.sumFn f base ≤ T2.sumFn g base := by
  dsimp [T2.sumFn]
  have h0 := T1.sumFn_le (f := f) (g := g) (base := base) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h1 := T1.sumFn_le (f := f) (g := g) (base := base + 8) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h2 := T1.sumFn_le (f := f) (g := g) (base := base + 16) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h3 := T1.sumFn_le (f := f) (g := g) (base := base + 24) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h4 := T1.sumFn_le (f := f) (g := g) (base := base + 32) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h5 := T1.sumFn_le (f := f) (g := g) (base := base + 40) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h6 := T1.sumFn_le (f := f) (g := g) (base := base + 48) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h7 := T1.sumFn_le (f := f) (g := g) (base := base + 56) (fun k hk1 hk2 => h k (by omega) (by omega))
  omega

theorem T2.sumFn_add (f g : ℕ → ℕ) (base : ℕ) :
    T2.sumFn (fun k => f k + g k) base = T2.sumFn f base + T2.sumFn g base := by
  simp only [T2.sumFn, T1.sumFn_add]; ring

theorem T2.sumFn_mul_left (c : ℕ) (f : ℕ → ℕ) (base : ℕ) :
    T2.sumFn (fun k => c * f k) base = c * T2.sumFn f base := by
  simp only [T2.sumFn, T1.sumFn_mul_left]; ring

theorem T2.sumFn_eq_range (f : ℕ → ℕ) (base : ℕ) :
    T2.sumFn f base = ((List.range 64).map (fun d => f (base + d))).sum := by
  have hsplit : ∀ k : ℕ,
      ((List.range (8 * (k + 1))).map (fun d => f (base + d))).sum =
      ((List.range (8 * k)).map (fun d => f (base + d))).sum + T1.sumFn f (base + 8 * k) := by
    intro k
    have hr : List.range (8 * (k + 1)) =
        List.range (8 * k) ++ (List.range 8).map (fun d => 8 * k + d) := by
      have : 8 * (k + 1) = 8 * k + 8 := by omega
      rw [this, List.range_add]
    rw [hr, List.map_append, List.sum_append, List.map_map, T1.sumFn_eq_range]
    refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun d _ => ?_))
    exact congrArg f (Nat.add_assoc base (8 * k) d).symm
  have h8 := hsplit 7
  have h7 := hsplit 6
  have h6 := hsplit 5
  have h5 := hsplit 4
  have h4 := hsplit 3
  have h3 := hsplit 2
  have h2 := hsplit 1
  have h1 := hsplit 0
  simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil, List.sum_nil,
    Nat.zero_add] at h1
  change ((List.range 64).map _).sum = ((List.range 56).map _).sum + T1.sumFn f (base + 56) at h8
  change ((List.range 56).map _).sum = ((List.range 48).map _).sum + T1.sumFn f (base + 48) at h7
  change ((List.range 48).map _).sum = ((List.range 40).map _).sum + T1.sumFn f (base + 40) at h6
  change ((List.range 40).map _).sum = ((List.range 32).map _).sum + T1.sumFn f (base + 32) at h5
  change ((List.range 32).map _).sum = ((List.range 24).map _).sum + T1.sumFn f (base + 24) at h4
  change ((List.range 24).map _).sum = ((List.range 16).map _).sum + T1.sumFn f (base + 16) at h3
  change ((List.range 16).map _).sum = ((List.range 8).map _).sum + T1.sumFn f (base + 8) at h2
  change ((List.range 8).map _).sum = T1.sumFn f base at h1
  dsimp only [T2.sumFn]; omega

structure T3 (α : Type) where
  c : T1 (T2 α)

def T3.const {α : Type} (v : α) : T3 α := ⟨T1.const (T2.const v)⟩
def T3.get {α : Type} (t : T3 α) (i : ℕ) : α := (t.c.get (i / 64)).get (i % 64)
def T3.set {α : Type} (t : T3 α) (i : ℕ) (v : α) : T3 α :=
  let q := i / 64
  ⟨t.c.set q ((t.c.get q).set (i % 64) v)⟩
def T3.addAt (t : T3 ℕ) (i v : ℕ) : T3 ℕ :=
  let q := i / 64
  ⟨t.c.set q ((t.c.get q).addAt (i % 64) v)⟩
def T3.sumFn (f : ℕ → ℕ) (base : ℕ) : ℕ :=
  T2.sumFn f base + T2.sumFn f (base + 64) + T2.sumFn f (base + 128) + T2.sumFn f (base + 192) +
  T2.sumFn f (base + 256) + T2.sumFn f (base + 320) + T2.sumFn f (base + 384) + T2.sumFn f (base + 448)
def T3.sumW (t : T3 ℕ) (x : ℕ → ℕ) (base : ℕ) : ℕ :=
  t.c.a0.sumW x base + t.c.a1.sumW x (base + 64) + t.c.a2.sumW x (base + 128) +
  t.c.a3.sumW x (base + 192) + t.c.a4.sumW x (base + 256) + t.c.a5.sumW x (base + 320) +
  t.c.a6.sumW x (base + 384) + t.c.a7.sumW x (base + 448)

theorem T3.get_set_eq {α : Type} (t : T3 α) {i : ℕ} (hi : i < 512) (v : α) :
    (t.set i v).get i = v := by
  dsimp [T3.get, T3.set]
  rw [T1.get_set_eq _ (by omega), T2.get_set_eq _ (by omega)]

theorem T3.get_set_ne {α : Type} (t : T3 α) {i j : ℕ} (hi : i < 512) (hj : j < 512) (hne : j ≠ i)
    (v : α) : (t.set i v).get j = t.get j := by
  dsimp [T3.get, T3.set]
  by_cases hq : j / 64 = i / 64
  · rw [hq, T1.get_set_eq _ (by omega)]
    exact T2.get_set_ne _ (by omega) (by omega) (by omega) v
  · rw [T1.get_set_ne _ (by omega) (by omega) hq]

theorem T3.sumW_const_zero (x : ℕ → ℕ) (base : ℕ) : (T3.const 0).sumW x base = 0 := by
  dsimp only [T3.const, T1.const, T3.sumW]
  simp only [T2.sumW_const_zero, Nat.add_zero]

theorem T3.sumW_addAt (t : T3 ℕ) {i : ℕ} (hi : i < 512) (v : ℕ) (x : ℕ → ℕ) (base : ℕ) :
    (t.addAt i v).sumW x base = t.sumW x base + v * x (base + i) := by
  dsimp only [T3.addAt, T3.sumW]
  have hq : i / 64 < 8 := by omega
  have hr : i % 64 < 64 := by omega
  interval_cases hdiv : i / 64
  · simp only [T1.set, T1.get, T2.sumW_addAt _ hr]; rw [show base + i % 64 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T2.sumW_addAt _ hr]; rw [show base + 64 + i % 64 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T2.sumW_addAt _ hr]; rw [show base + 128 + i % 64 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T2.sumW_addAt _ hr]; rw [show base + 192 + i % 64 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T2.sumW_addAt _ hr]; rw [show base + 256 + i % 64 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T2.sumW_addAt _ hr]; rw [show base + 320 + i % 64 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T2.sumW_addAt _ hr]; rw [show base + 384 + i % 64 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T2.sumW_addAt _ hr]; rw [show base + 448 + i % 64 = base + i by omega]; ring

theorem T3.sumW_eq_sumFn (t : T3 ℕ) (x : ℕ → ℕ) (base : ℕ) :
    t.sumW x base = T3.sumFn (fun k => t.get (k - base) * x k) base := by
  have hblock : ∀ q : ℕ, q < 8 →
      (t.c.get q).sumW x (base + 64 * q) =
        T2.sumFn (fun k => t.get (k - base) * x k) (base + 64 * q) := by
    intro q hq
    rw [T2.sumW_eq_sumFn, T2.sumFn_eq_range, T2.sumFn_eq_range]
    congr 1; apply List.map_congr_left
    intro d hd
    have hd_lt : d < 64 := List.mem_range.1 hd
    dsimp [T3.get]
    have h1 : base + 64 * q + d - (base + 64 * q) = d := by omega
    have h2 : (base + 64 * q + d - base) / 64 = q := by omega
    have h3 : (base + 64 * q + d - base) % 64 = d := by omega
    rw [h1, h2, h3]
  dsimp [T3.sumW, T3.sumFn]
  have b0 := hblock 0 (by omega); simp only [T1.get, Nat.mul_zero, Nat.add_zero] at b0
  have b1 := hblock 1 (by omega); simp only [T1.get, Nat.mul_one] at b1
  have b2 := hblock 2 (by omega); simp only [T1.get] at b2
  have b3 := hblock 3 (by omega); simp only [T1.get] at b3
  have b4 := hblock 4 (by omega); simp only [T1.get] at b4
  have b5 := hblock 5 (by omega); simp only [T1.get] at b5
  have b6 := hblock 6 (by omega); simp only [T1.get] at b6
  have b7 := hblock 7 (by omega); simp only [T1.get] at b7
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

theorem T3.sumFn_le {f g : ℕ → ℕ} {base : ℕ}
    (h : ∀ k, base ≤ k → k < base + 512 → f k ≤ g k) :
    T3.sumFn f base ≤ T3.sumFn g base := by
  dsimp [T3.sumFn]
  have h0 := T2.sumFn_le (f := f) (g := g) (base := base) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h1 := T2.sumFn_le (f := f) (g := g) (base := base + 64) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h2 := T2.sumFn_le (f := f) (g := g) (base := base + 128) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h3 := T2.sumFn_le (f := f) (g := g) (base := base + 192) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h4 := T2.sumFn_le (f := f) (g := g) (base := base + 256) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h5 := T2.sumFn_le (f := f) (g := g) (base := base + 320) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h6 := T2.sumFn_le (f := f) (g := g) (base := base + 384) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h7 := T2.sumFn_le (f := f) (g := g) (base := base + 448) (fun k hk1 hk2 => h k (by omega) (by omega))
  omega

theorem T3.sumFn_add (f g : ℕ → ℕ) (base : ℕ) :
    T3.sumFn (fun k => f k + g k) base = T3.sumFn f base + T3.sumFn g base := by
  simp only [T3.sumFn, T2.sumFn_add]; ring

theorem T3.sumFn_mul_left (c : ℕ) (f : ℕ → ℕ) (base : ℕ) :
    T3.sumFn (fun k => c * f k) base = c * T3.sumFn f base := by
  simp only [T3.sumFn, T2.sumFn_mul_left]; ring

theorem T3.sumFn_eq_range (f : ℕ → ℕ) (base : ℕ) :
    T3.sumFn f base = ((List.range 512).map (fun d => f (base + d))).sum := by
  have hsplit : ∀ k : ℕ,
      ((List.range (64 * (k + 1))).map (fun d => f (base + d))).sum =
      ((List.range (64 * k)).map (fun d => f (base + d))).sum + T2.sumFn f (base + 64 * k) := by
    intro k
    have hr : List.range (64 * (k + 1)) =
        List.range (64 * k) ++ (List.range 64).map (fun d => 64 * k + d) := by
      have : 64 * (k + 1) = 64 * k + 64 := by omega
      rw [this, List.range_add]
    rw [hr, List.map_append, List.sum_append, List.map_map, T2.sumFn_eq_range]
    refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun d _ => ?_))
    exact congrArg f (Nat.add_assoc base (64 * k) d).symm
  have h8 := hsplit 7; have h7 := hsplit 6; have h6 := hsplit 5; have h5 := hsplit 4
  have h4 := hsplit 3; have h3 := hsplit 2; have h2 := hsplit 1; have h1 := hsplit 0
  simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil, List.sum_nil,
    Nat.zero_add] at h1
  change ((List.range 512).map _).sum = ((List.range 448).map _).sum + T2.sumFn f (base + 448) at h8
  change ((List.range 448).map _).sum = ((List.range 384).map _).sum + T2.sumFn f (base + 384) at h7
  change ((List.range 384).map _).sum = ((List.range 320).map _).sum + T2.sumFn f (base + 320) at h6
  change ((List.range 320).map _).sum = ((List.range 256).map _).sum + T2.sumFn f (base + 256) at h5
  change ((List.range 256).map _).sum = ((List.range 192).map _).sum + T2.sumFn f (base + 192) at h4
  change ((List.range 192).map _).sum = ((List.range 128).map _).sum + T2.sumFn f (base + 128) at h3
  change ((List.range 128).map _).sum = ((List.range 64).map _).sum + T2.sumFn f (base + 64) at h2
  change ((List.range 64).map _).sum = T2.sumFn f base at h1
  dsimp only [T3.sumFn]; omega

structure T4 (α : Type) where
  c : T1 (T3 α)

def T4.const {α : Type} (v : α) : T4 α := ⟨T1.const (T3.const v)⟩
def T4.get {α : Type} (t : T4 α) (i : ℕ) : α := (t.c.get (i / 512)).get (i % 512)
def T4.set {α : Type} (t : T4 α) (i : ℕ) (v : α) : T4 α :=
  let q := i / 512
  ⟨t.c.set q ((t.c.get q).set (i % 512) v)⟩
def T4.addAt (t : T4 ℕ) (i v : ℕ) : T4 ℕ :=
  let q := i / 512
  ⟨t.c.set q ((t.c.get q).addAt (i % 512) v)⟩
def T4.sumFn (f : ℕ → ℕ) (base : ℕ) : ℕ :=
  T3.sumFn f base + T3.sumFn f (base + 512) + T3.sumFn f (base + 1024) + T3.sumFn f (base + 1536) +
  T3.sumFn f (base + 2048) + T3.sumFn f (base + 2560) + T3.sumFn f (base + 3072) + T3.sumFn f (base + 3584)
def T4.sumW (t : T4 ℕ) (x : ℕ → ℕ) (base : ℕ) : ℕ :=
  t.c.a0.sumW x base + t.c.a1.sumW x (base + 512) + t.c.a2.sumW x (base + 1024) +
  t.c.a3.sumW x (base + 1536) + t.c.a4.sumW x (base + 2048) + t.c.a5.sumW x (base + 2560) +
  t.c.a6.sumW x (base + 3072) + t.c.a7.sumW x (base + 3584)

theorem T4.get_set_eq {α : Type} (t : T4 α) {i : ℕ} (hi : i < 4096) (v : α) :
    (t.set i v).get i = v := by
  dsimp [T4.get, T4.set]
  rw [T1.get_set_eq _ (by omega), T3.get_set_eq _ (by omega)]

theorem T4.get_set_ne {α : Type} (t : T4 α) {i j : ℕ} (hi : i < 4096) (hj : j < 4096) (hne : j ≠ i)
    (v : α) : (t.set i v).get j = t.get j := by
  dsimp [T4.get, T4.set]
  by_cases hq : j / 512 = i / 512
  · rw [hq, T1.get_set_eq _ (by omega)]
    exact T3.get_set_ne _ (by omega) (by omega) (by omega) v
  · rw [T1.get_set_ne _ (by omega) (by omega) hq]

theorem T4.sumW_const_zero (x : ℕ → ℕ) (base : ℕ) : (T4.const 0).sumW x base = 0 := by
  dsimp only [T4.const, T1.const, T4.sumW]
  simp only [T3.sumW_const_zero, Nat.add_zero]

theorem T4.sumW_addAt (t : T4 ℕ) {i : ℕ} (hi : i < 4096) (v : ℕ) (x : ℕ → ℕ) (base : ℕ) :
    (t.addAt i v).sumW x base = t.sumW x base + v * x (base + i) := by
  dsimp only [T4.addAt, T4.sumW]
  have hq : i / 512 < 8 := by omega
  have hr : i % 512 < 512 := by omega
  interval_cases hdiv : i / 512
  · simp only [T1.set, T1.get, T3.sumW_addAt _ hr]; rw [show base + i % 512 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T3.sumW_addAt _ hr]; rw [show base + 512 + i % 512 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T3.sumW_addAt _ hr]; rw [show base + 1024 + i % 512 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T3.sumW_addAt _ hr]; rw [show base + 1536 + i % 512 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T3.sumW_addAt _ hr]; rw [show base + 2048 + i % 512 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T3.sumW_addAt _ hr]; rw [show base + 2560 + i % 512 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T3.sumW_addAt _ hr]; rw [show base + 3072 + i % 512 = base + i by omega]; ring
  · simp only [T1.set, T1.get, T3.sumW_addAt _ hr]; rw [show base + 3584 + i % 512 = base + i by omega]; ring

theorem T4.sumW_eq_sumFn (t : T4 ℕ) (x : ℕ → ℕ) (base : ℕ) :
    t.sumW x base = T4.sumFn (fun k => t.get (k - base) * x k) base := by
  have hblock : ∀ q : ℕ, q < 8 →
      (t.c.get q).sumW x (base + 512 * q) =
        T3.sumFn (fun k => t.get (k - base) * x k) (base + 512 * q) := by
    intro q hq
    rw [T3.sumW_eq_sumFn, T3.sumFn_eq_range, T3.sumFn_eq_range]
    refine congrArg List.sum (List.map_congr_left fun d hd => ?_)
    have hd_lt : d < 512 := List.mem_range.1 hd
    dsimp [T4.get]
    have h1 : base + 512 * q + d - (base + 512 * q) = d := by omega
    have h2 : (base + 512 * q + d - base) / 512 = q := by omega
    have h3 : (base + 512 * q + d - base) % 512 = d := by omega
    rw [h1, h2, h3]
  dsimp [T4.sumW, T4.sumFn]
  have b0 := hblock 0 (by omega); simp only [T1.get, Nat.mul_zero, Nat.add_zero] at b0
  have b1 := hblock 1 (by omega); simp only [T1.get, Nat.mul_one] at b1
  have b2 := hblock 2 (by omega); simp only [T1.get] at b2
  have b3 := hblock 3 (by omega); simp only [T1.get] at b3
  have b4 := hblock 4 (by omega); simp only [T1.get] at b4
  have b5 := hblock 5 (by omega); simp only [T1.get] at b5
  have b6 := hblock 6 (by omega); simp only [T1.get] at b6
  have b7 := hblock 7 (by omega); simp only [T1.get] at b7
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

theorem T4.sumFn_le {f g : ℕ → ℕ} {base : ℕ}
    (h : ∀ k, base ≤ k → k < base + 4096 → f k ≤ g k) :
    T4.sumFn f base ≤ T4.sumFn g base := by
  dsimp [T4.sumFn]
  have h0 := T3.sumFn_le (f := f) (g := g) (base := base) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h1 := T3.sumFn_le (f := f) (g := g) (base := base + 512) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h2 := T3.sumFn_le (f := f) (g := g) (base := base + 1024) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h3 := T3.sumFn_le (f := f) (g := g) (base := base + 1536) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h4 := T3.sumFn_le (f := f) (g := g) (base := base + 2048) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h5 := T3.sumFn_le (f := f) (g := g) (base := base + 2560) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h6 := T3.sumFn_le (f := f) (g := g) (base := base + 3072) (fun k hk1 hk2 => h k (by omega) (by omega))
  have h7 := T3.sumFn_le (f := f) (g := g) (base := base + 3584) (fun k hk1 hk2 => h k (by omega) (by omega))
  omega

theorem T4.sumFn_add (f g : ℕ → ℕ) (base : ℕ) :
    T4.sumFn (fun k => f k + g k) base = T4.sumFn f base + T4.sumFn g base := by
  simp only [T4.sumFn, T3.sumFn_add]; ring

theorem T4.sumFn_mul_left (c : ℕ) (f : ℕ → ℕ) (base : ℕ) :
    T4.sumFn (fun k => c * f k) base = c * T4.sumFn f base := by
  simp only [T4.sumFn, T3.sumFn_mul_left]; ring

theorem T4.sumFn_eq_range (f : ℕ → ℕ) (base : ℕ) :
    T4.sumFn f base = ((List.range 4096).map (fun d => f (base + d))).sum := by
  have hsplit : ∀ k : ℕ,
      ((List.range (512 * (k + 1))).map (fun d => f (base + d))).sum =
      ((List.range (512 * k)).map (fun d => f (base + d))).sum + T3.sumFn f (base + 512 * k) := by
    intro k
    have hr : List.range (512 * (k + 1)) =
        List.range (512 * k) ++ (List.range 512).map (fun d => 512 * k + d) := by
      have : 512 * (k + 1) = 512 * k + 512 := by omega
      rw [this, List.range_add]
    rw [hr, List.map_append, List.sum_append, List.map_map, T3.sumFn_eq_range]
    refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun d _ => ?_))
    exact congrArg f (Nat.add_assoc base (512 * k) d).symm
  have h8 := hsplit 7; have h7 := hsplit 6; have h6 := hsplit 5; have h5 := hsplit 4
  have h4 := hsplit 3; have h3 := hsplit 2; have h2 := hsplit 1; have h1 := hsplit 0
  simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil, List.sum_nil,
    Nat.zero_add] at h1
  change ((List.range 4096).map _).sum = ((List.range 3584).map _).sum + T3.sumFn f (base + 3584) at h8
  change ((List.range 3584).map _).sum = ((List.range 3072).map _).sum + T3.sumFn f (base + 3072) at h7
  change ((List.range 3072).map _).sum = ((List.range 2560).map _).sum + T3.sumFn f (base + 2560) at h6
  change ((List.range 2560).map _).sum = ((List.range 2048).map _).sum + T3.sumFn f (base + 2048) at h5
  change ((List.range 2048).map _).sum = ((List.range 1536).map _).sum + T3.sumFn f (base + 1536) at h4
  change ((List.range 1536).map _).sum = ((List.range 1024).map _).sum + T3.sumFn f (base + 1024) at h3
  change ((List.range 1024).map _).sum = ((List.range 512).map _).sum + T3.sumFn f (base + 512) at h2
  change ((List.range 512).map _).sum = T3.sumFn f base at h1
  dsimp only [T4.sumFn]; omega

structure T5 (α : Type) where
  lo : T4 α
  hi : T4 α

def T5.const {α : Type} (v : α) : T5 α := ⟨T4.const v, T4.const v⟩
def T5.get {α : Type} (t : T5 α) (i : ℕ) : α :=
  if i < 4096 then t.lo.get i else t.hi.get (i - 4096)
def T5.set {α : Type} (t : T5 α) (i : ℕ) (v : α) : T5 α :=
  if i < 4096 then { t with lo := t.lo.set i v } else { t with hi := t.hi.set (i - 4096) v }
def T5.addAt (t : T5 ℕ) (i v : ℕ) : T5 ℕ :=
  if i < 4096 then { t with lo := t.lo.addAt i v } else { t with hi := t.hi.addAt (i - 4096) v }
def T5.sumFn (f : ℕ → ℕ) : ℕ := T4.sumFn f 0 + T4.sumFn f 4096
def T5.sumW (t : T5 ℕ) (x : ℕ → ℕ) : ℕ := t.lo.sumW x 0 + t.hi.sumW x 4096

theorem T5.get_set_eq {α : Type} (t : T5 α) {i : ℕ} (hi : i < 8192) (v : α) :
    (t.set i v).get i = v := by
  dsimp [T5.get, T5.set]
  split_ifs with h
  · exact T4.get_set_eq _ h v
  · exact T4.get_set_eq _ (by omega) v

theorem T5.get_set_ne {α : Type} (t : T5 α) {i j : ℕ} (hi : i < 8192) (hj : j < 8192) (hne : j ≠ i)
    (v : α) : (t.set i v).get j = t.get j := by
  dsimp only [T5.get, T5.set]
  by_cases hi1 : i < 4096 <;> by_cases hj1 : j < 4096
  · simp only [hi1, hj1, ↓reduceIte]; exact T4.get_set_ne _ hi1 hj1 hne v
  · simp only [hi1, hj1, ↓reduceIte]
  · simp only [hi1, hj1, ↓reduceIte]
  · simp only [hi1, hj1, ↓reduceIte]; exact T4.get_set_ne _ (by omega) (by omega) (by omega) v

theorem T5.sumW_const_zero (x : ℕ → ℕ) : (T5.const 0).sumW x = 0 := by
  dsimp only [T5.const, T5.sumW]
  simp only [T4.sumW_const_zero, Nat.add_zero]

theorem T5.sumW_addAt (t : T5 ℕ) {i : ℕ} (hi : i < 8192) (v : ℕ) (x : ℕ → ℕ) :
    (t.addAt i v).sumW x = t.sumW x + v * x i := by
  dsimp only [T5.addAt, T5.sumW]
  by_cases h : i < 4096
  · simp only [h, ↓reduceIte]
    rw [T4.sumW_addAt _ h, Nat.zero_add]; ring
  · simp only [h, ↓reduceIte]
    rw [T4.sumW_addAt _ (by omega)]
    rw [show 4096 + (i - 4096) = i by omega]; ring

theorem T5.sumW_eq_sumFn (t : T5 ℕ) (x : ℕ → ℕ) :
    t.sumW x = T5.sumFn (fun k => t.get k * x k) := by
  dsimp only [T5.sumW, T5.sumFn]
  rw [T4.sumW_eq_sumFn, T4.sumW_eq_sumFn, T4.sumFn_eq_range, T4.sumFn_eq_range,
    T4.sumFn_eq_range, T4.sumFn_eq_range]
  refine congrArg₂ (· + ·)
    (congrArg List.sum (List.map_congr_left fun d hd => ?_))
    (congrArg List.sum (List.map_congr_left fun d hd => ?_))
  · have hd_lt : d < 4096 := List.mem_range.1 hd
    simp only [Nat.zero_add, Nat.sub_zero, T5.get, hd_lt, ↓reduceIte]
  · have hd_lt : d < 4096 := List.mem_range.1 hd
    have hge : ¬ (4096 + d < 4096) := by omega
    have hsub : 4096 + d - 4096 = d := by omega
    simp only [T5.get, hge, ↓reduceIte, hsub]

theorem T5.sumFn_le {f g : ℕ → ℕ} (h : ∀ k < 8192, f k ≤ g k) :
    T5.sumFn f ≤ T5.sumFn g := by
  dsimp [T5.sumFn]
  have h1 := T4.sumFn_le (f := f) (g := g) (base := 0) (fun k _ hk2 => h k (by omega))
  have h2 := T4.sumFn_le (f := f) (g := g) (base := 4096) (fun k _ hk2 => h k (by omega))
  omega

theorem T5.sumFn_add (f g : ℕ → ℕ) :
    T5.sumFn (fun k => f k + g k) = T5.sumFn f + T5.sumFn g := by
  simp only [T5.sumFn, T4.sumFn_add]; ring

theorem T5.sumFn_mul_left (c : ℕ) (f : ℕ → ℕ) :
    T5.sumFn (fun k => c * f k) = c * T5.sumFn f := by
  simp only [T5.sumFn, T4.sumFn_mul_left]; ring

theorem T5.sumFn_eq_range (f : ℕ → ℕ) :
    T5.sumFn f = ((List.range 8192).map f).sum := by
  dsimp only [T5.sumFn]
  rw [T4.sumFn_eq_range, T4.sumFn_eq_range]
  have hr : List.range 8192 = List.range 4096 ++ (List.range 4096).map (fun d => 4096 + d) := by
    have : (8192 : ℕ) = 4096 + 4096 := by decide
    conv_lhs => rw [this]
    exact List.range_add
  rw [hr, List.map_append, List.sum_append, List.map_map]
  simp only [Nat.zero_add, Function.comp_def]

theorem T5.sumFn_eq_range_of_zero {n : ℕ} (hn : n ≤ 8192) (f : ℕ → ℕ)
    (hzero : ∀ k, n ≤ k → k < 8192 → f k = 0) :
    T5.sumFn f = ((List.range n).map f).sum := by
  rw [T5.sumFn_eq_range]
  have hr : List.range 8192 = List.range n ++ (List.range (8192 - n)).map (fun d => n + d) := by
    have : 8192 = n + (8192 - n) := by omega
    conv_lhs => rw [this]
    exact List.range_add
  rw [hr, List.map_append, List.sum_append, List.map_map]
  have htail : (((List.range (8192 - n)).map (f ∘ fun d => n + d)).sum) = 0 := by
    apply List.sum_eq_zero
    intro v hv
    rcases List.mem_map.1 hv with ⟨d, hd, rfl⟩
    have hd_lt : d < 8192 - n := List.mem_range.1 hd
    exact hzero (n + d) (by omega) (by omega)
  rw [htail, Nat.add_zero]

/-- Build a `T5 α` from a list of length `≤ 8192` in one linear pass (`O(n)`). -/
def T5.ofListGo {α : Type} : ℕ → T5 α → List α → T5 α
  | _, acc, [] => acc
  | i, acc, x :: xs => T5.ofListGo (i + 1) (acc.set i x) xs

def T5.ofList {α : Type} (default : α) (xs : List α) : T5 α :=
  T5.ofListGo 0 (T5.const default) xs

theorem T5.get_ofListGo {α : Type} :
    ∀ (xs : List α) (start : ℕ) (acc : T5 α) (j : ℕ),
      start + xs.length ≤ 8192 → j < 8192 →
      (T5.ofListGo start acc xs).get j =
        if h : start ≤ j ∧ j < start + xs.length then xs[j - start]'(by omega) else acc.get j
  | [], start, acc, j, _, _ => by
    simp [T5.ofListGo]
  | x :: xs, start, acc, j, hlen, hj => by
    simp only [T5.ofListGo, List.length_cons] at hlen ⊢
    rw [T5.get_ofListGo xs (start + 1) (acc.set start x) j (by omega) hj]
    by_cases hjs : j = start
    · subst hjs
      have h1 : ¬ (j + 1 ≤ j ∧ j < j + 1 + xs.length) := by omega
      have h2 : j ≤ j ∧ j < j + (xs.length + 1) := by omega
      simp only [h1, h2, ↓reduceDIte, Nat.sub_self, List.getElem_cons_zero]
      exact T5.get_set_eq acc (by omega) x
    · by_cases hlt : start + 1 ≤ j ∧ j < start + 1 + xs.length
      · have h2 : start ≤ j ∧ j < start + (xs.length + 1) := by omega
        rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true h2)]
        have heq : j - start = (j - (start + 1)) + 1 := by omega
        simp only [heq, List.getElem_cons_succ]
      · have h2 : ¬ (start ≤ j ∧ j < start + (xs.length + 1)) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_right_of_eq_false (eq_false h2)]
        exact T5.get_set_ne acc (by omega) hj hjs x

theorem T5.get_ofList {α : Type} (default : α) (xs : List α) (hlen : xs.length ≤ 8192)
    {j : ℕ} (hj : j < xs.length) :
    (T5.ofList default xs).get j = xs[j] := by
  unfold T5.ofList
  rw [T5.get_ofListGo xs 0 (T5.const default) j (by omega) (by omega)]
  have hc : 0 ≤ j ∧ j < 0 + xs.length := by omega
  rw [dite_eq_left_of_eq_true (eq_true hc)]
  simp only [Nat.sub_zero]

/-! ## 2. Bitmask Disjointness & `O(r)` Top-Suffix Length -/

/-- Bitmask of a list of natural numbers (bit `x` set iff `x ∈ s`). -/
def natListBitmask (s : List ℕ) : ℕ :=
  s.foldl (fun acc x => acc ||| (1 <<< x)) 0

theorem testBit_foldl_lor_shift (s : List ℕ) (acc k : ℕ) :
    (s.foldl (fun a x => a ||| (1 <<< x)) acc).testBit k =
      (acc.testBit k || s.any (fun x => x == k)) := by
  induction s generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hkx : k ≥ x
    · have hsub : (1 : ℕ).testBit (k - x) = (x == k) := by
        by_cases heq : x = k
        · subst heq; simp
        · have hpos : k - x ≥ 1 := by omega
          have h0 : (1 : ℕ).testBit (k - x) = false := by
            cases hdiff : k - x with
            | zero => omega
            | succ m => simp [Nat.testBit_succ]
          have hf : (x == k) = false := beq_eq_false_iff_ne.2 heq
          rw [h0, hf]
      simp [hkx, hsub, Bool.or_assoc]
    · have hne : (x == k) = false := beq_eq_false_iff_ne.2 (by omega)
      simp [hkx, hne]

theorem testBit_natListBitmask (s : List ℕ) (k : ℕ) :
    (natListBitmask s).testBit k = s.any (fun x => x == k) := by
  unfold natListBitmask
  rw [testBit_foldl_lor_shift]
  simp

theorem disjoint_toFinset_of_bitmask_and_eq_zero {m : ℕ} {a b : List (Fin m)}
    (hand : (natListBitmask (a.map Fin.val) &&& natListBitmask (b.map Fin.val)) = 0) :
    Disjoint a.toFinset b.toFinset := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  rw [List.mem_toFinset] at hxa hxb
  have hta : (natListBitmask (a.map Fin.val)).testBit x.val = true := by
    rw [testBit_natListBitmask, List.any_eq_true]
    exact ⟨x.val, List.mem_map_of_mem hxa, beq_self_eq_true x.val⟩
  have htb : (natListBitmask (b.map Fin.val)).testBit x.val = true := by
    rw [testBit_natListBitmask, List.any_eq_true]
    exact ⟨x.val, List.mem_map_of_mem hxb, beq_self_eq_true x.val⟩
  have hboth : (natListBitmask (a.map Fin.val) &&& natListBitmask (b.map Fin.val)).testBit x.val = true := by
    rw [Nat.testBit_and, hta, htb]; rfl
  rw [hand] at hboth
  simp at hboth

/-- `O(r)` trailing top-suffix length on strictly increasing `Fin n` lists. -/
def fastTopSuffixGo (cur : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => if x == cur then 1 + fastTopSuffixGo (cur - 1) xs else 0

def fastTopSuffixLen (n : ℕ) (s : List (Fin n)) : ℕ :=
  fastTopSuffixGo (n - 1) (s.map Fin.val).reverse

theorem fastTopSuffixGo_spec :
    ∀ (xs : List ℕ) (cur : ℕ),
      List.Pairwise (· > ·) xs →
      (∀ x ∈ xs, x ≤ cur) →
      fastTopSuffixGo cur xs =
        (xs.filter (fun z => ∀ y, z ≤ y → y ≤ cur → y ∈ xs)).length
  | [], cur, _, _ => rfl
  | x :: xs, cur, hpw, hle => by
    rcases List.pairwise_cons.1 hpw with ⟨hxgt, hpw_xs⟩
    have hxle : x ≤ cur := hle x List.mem_cons_self
    by_cases heq : x = cur
    · subst heq
      have hxs_le : ∀ y ∈ xs, y ≤ x - 1 := by
        intro y hy
        have := hxgt y hy
        omega
      have ih := fastTopSuffixGo_spec xs (x - 1) hpw_xs hxs_le
      have hhead : (∀ y, x ≤ y → y ≤ x → y ∈ x :: xs) := by
        intro y h1 h2
        have : y = x := by omega
        subst this; exact List.mem_cons_self
      have hfilt : ((x :: xs).filter (fun z => ∀ y, z ≤ y → y ≤ x → y ∈ x :: xs)) =
          x :: xs.filter (fun z => ∀ y, z ≤ y → y ≤ x - 1 → y ∈ xs) := by
        simp only [List.filter_cons, decide_eq_true hhead, ↓reduceIte]
        congr 1
        apply List.filter_congr
        intro z hz
        have hzx : z < x := hxgt z hz
        simp only [decide_eq_decide]
        constructor
        · intro h y hy1 hy2
          rcases List.mem_cons.1 (h y hy1 (by omega)) with rfl | hmem
          · omega
          · exact hmem
        · intro h y hy1 hy2
          by_cases hyx : y = x
          · subst hyx; exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (h y hy1 (by omega))
      simp only [fastTopSuffixGo, beq_self_eq_true, ↓reduceIte, hfilt, List.length_cons, ih]
      omega
    · have hxlt : x < cur := by omega
      have hne_b : (x == cur) = false := beq_eq_false_iff_ne.2 heq
      have hcur_not : cur ∉ x :: xs := by
        intro hmem
        rcases List.mem_cons.1 hmem with rfl | hxs
        · exact heq rfl
        · have := hxgt cur hxs; omega
      have hfilt_nil : ((x :: xs).filter (fun z => ∀ y, z ≤ y → y ≤ cur → y ∈ x :: xs)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz
        have hzle : z ≤ cur := hle z hz
        simp only [decide_eq_true_eq, not_forall]
        exact ⟨cur, hzle, le_rfl, hcur_not⟩
      simp only [fastTopSuffixGo, hne_b, Bool.false_eq_true, ↓reduceIte, hfilt_nil, List.length_nil]

theorem fastTopSuffixLen_eq_card_topSuffix {r : ℕ} (hr : 1 ≤ r) {s : List (Fin (3 * r))}
    (hpw : List.Pairwise (· < ·) s) :
    fastTopSuffixLen (3 * r) s = (topSuffix s.toFinset).card := by
  unfold fastTopSuffixLen
  have hpw_map : List.Pairwise (· < ·) (s.map Fin.val) :=
    hpw.map Fin.val (fun _ _ h => h)
  have hpw_rev : List.Pairwise (· > ·) (s.map Fin.val).reverse := by
    rw [List.pairwise_reverse]
    exact hpw_map.imp (fun h => h)
  have hle_rev : ∀ x ∈ (s.map Fin.val).reverse, x ≤ 3 * r - 1 := by
    intro x hx
    rw [List.mem_reverse, List.mem_map] at hx
    rcases hx with ⟨z, _, rfl⟩
    have := z.isLt; omega
  rw [fastTopSuffixGo_spec _ _ hpw_rev hle_rev]
  have hnd_s : s.Nodup := hpw.imp (fun h => ne_of_lt h)
  have hnd_map : (s.map Fin.val).Nodup := hnd_s.map (fun _ _ h => Fin.ext h)
  have hnd_rev : (s.map Fin.val).reverse.Nodup := List.nodup_reverse.2 hnd_map
  have hcard_eq :
      ((s.map Fin.val).reverse.filter
        (fun z => ∀ y, z ≤ y → y ≤ 3 * r - 1 → y ∈ (s.map Fin.val).reverse)).length =
      ((s.map Fin.val).reverse.filter
        (fun z => ∀ y, z ≤ y → y ≤ 3 * r - 1 → y ∈ (s.map Fin.val).reverse)).toFinset.card :=
    (List.toFinset_card_of_nodup (hnd_rev.filter _)).symm
  rw [hcard_eq]
  apply Finset.card_bij (fun (z : ℕ) (hz : z ∈ _) =>
    (⟨z, by
      have hm := (List.mem_filter.1 (List.mem_toFinset.1 hz)).1
      have := hle_rev z hm; omega⟩ : Fin (3 * r)))
  · intro z hz
    simp only [List.mem_toFinset, List.mem_filter, List.mem_reverse, List.mem_map,
      decide_eq_true_eq] at hz
    rcases hz with ⟨⟨a, has, rfl⟩, hall⟩
    simp only [topSuffix, Finset.mem_filter, List.mem_toFinset]
    refine ⟨has, fun y hy => ?_⟩
    have hy_in := hall y.val hy (by have := y.isLt; omega)
    rcases hy_in with ⟨b, hbs, hbv⟩
    have hby : b = y := Fin.ext hbv
    exact hby ▸ hbs
  · intro z₁ _ z₂ _ h
    exact congrArg Fin.val h
  · intro y hy
    simp only [topSuffix, Finset.mem_filter, List.mem_toFinset] at hy
    refine ⟨y.val, ?_, Fin.ext rfl⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_reverse, List.mem_map,
      decide_eq_true_eq]
    refine ⟨⟨y, hy.1, rfl⟩, fun w hw1 hw2 => ?_⟩
    have hw_lt : w < 3 * r := by omega
    exact ⟨⟨w, hw_lt⟩, hy.2 ⟨w, hw_lt⟩ hw1, rfl⟩

/-! ## 3. Scaled Branch Dual Certificate & Fast Pure-Kernel Checker -/

/-- Pure-integer scaled dual certificate on the `[3r]`-board (`nSets ≤ 8192`). -/
structure ScaledBoardCert (r : ℕ) where
  /-- Common positive integer denominator scaling all dual multipliers (`D ≥ 1`). -/
  scaleD : ℕ
  /-- Sorted `r`-lists of vertex indices in `[0, 3r)` known to lie in `F₀` (fixed to `1` on downset). -/
  forcedOnes : List (List ℕ)
  /-- Sorted `r`-lists of vertex indices in `[0, 3r)` known NOT to lie in `F₀` (fixed to `0` on upset). -/
  forcedZeros : List (List ℕ)
  /-- If `avoidJ > 0`, assumes `¬ HasDisjointAvoiders avoidJ F` (enabling `pairTerms` and self-disjoint zeros). -/
  avoidJ : ℕ
  /-- Upper-bound terms `(idx, mult)`: `mult * x_{idx} ≤ mult`. -/
  ubTerms : List (ℕ × ℕ)
  /-- Gale-shift cover terms `(uIdx, vIdx, mult)`: `mult * x_{vIdx} ≤ mult * x_{uIdx}`. -/
  covTerms : List (ℕ × ℕ × ℕ)
  /-- Disjoint 3-matching terms `(a, b, c, mult)`: `mult * (x_a + x_b + x_c) ≤ 2 * mult`. -/
  partTerms : List (ℕ × ℕ × ℕ × ℕ)
  /-- Disjoint `avoidJ`-avoider pairs `(a, b, mult)`: `mult * (x_a + x_b) ≤ mult`. -/
  pairTerms : List (ℕ × ℕ × ℕ)

/-- Coordinatewise `≤` on two `ℕ`-lists of length `r`. -/
def listCoordLe : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x ≤ y) && listCoordLe xs ys
  | _, _ => false

theorem listCoordLe_iff :
    ∀ (a b : List ℕ), listCoordLe a b = true ↔
      a.length = b.length ∧ ∀ k (h1 : k < a.length) (h2 : k < b.length), a[k] ≤ b[k]
  | [], [] => by simp [listCoordLe]
  | _ :: _, [] => by simp [listCoordLe]
  | [], _ :: _ => by simp [listCoordLe]
  | x :: xs, y :: ys => by
    simp only [listCoordLe, Bool.and_eq_true, decide_eq_true_eq, listCoordLe_iff xs ys,
      List.length_cons]
    constructor
    · rintro ⟨hxy, hlen, hall⟩
      refine ⟨by omega, fun k h1 h2 => ?_⟩
      cases k with
      | zero => exact hxy
      | succ k' => exact hall k' (by omega) (by omega)
    · rintro ⟨hlen, hall⟩
      refine ⟨hall 0 (by omega) (by omega), by omega, fun k h1 h2 => hall (k + 1) (by omega) (by omega)⟩

/-- Precomputed per-set metadata on the `[3r]`-board: `(coords, bitmask, 1 + topSuffixLen)`. -/
structure SetMeta where
  coords : List ℕ
  mask : ℕ
  wt : ℕ

def mkSetMeta (r : ℕ) (s : List (Fin (3 * r))) : SetMeta :=
  let cs := s.map Fin.val
  { coords := cs, mask := natListBitmask cs, wt := 1 + fastTopSuffixLen (3 * r) s }

def isRaneyCoords : ℕ → List ℕ → Bool
  | _, [] => true
  | k, x :: xs => decide (3 * k + 2 ≤ x) && isRaneyCoords (k + 1) xs

theorem isRaneyCoords_iff :
    ∀ (xs : List ℕ) (k0 : ℕ), isRaneyCoords k0 xs = true ↔
      ∀ k (hk : k < xs.length), 3 * (k0 + k) + 2 ≤ xs[k]
  | [], _ => by simp [isRaneyCoords]
  | x :: xs, k0 => by
    simp only [isRaneyCoords, Bool.and_eq_true, decide_eq_true_eq, isRaneyCoords_iff xs (k0 + 1),
      List.length_cons]
    constructor
    · rintro ⟨hx, hall⟩ k hk
      cases k with
      | zero => simpa using hx
      | succ k' =>
        have h := hall k' (by omega)
        have heq : k0 + 1 + k' = k0 + (k' + 1) := by omega
        rw [heq] at h
        exact h
    · intro hall
      refine ⟨by simpa using hall 0 (by omega), fun k hk => ?_⟩
      have h := hall (k + 1) (by omega)
      have heq : k0 + 1 + k = k0 + (k + 1) := by omega
      rwa [heq]

def isSelfDisjCoords (j : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | k, x :: xs => decide (2 * k + j + 1 ≤ x) && isSelfDisjCoords j (k + 1) xs

theorem isSelfDisjCoords_iff :
    ∀ (xs : List ℕ) (j k0 : ℕ), isSelfDisjCoords j k0 xs = true ↔
      ∀ k (hk : k < xs.length), 2 * (k0 + k) + j + 1 ≤ xs[k]
  | [], _, _ => by simp [isSelfDisjCoords]
  | x :: xs, j, k0 => by
    simp only [isSelfDisjCoords, Bool.and_eq_true, decide_eq_true_eq,
      isSelfDisjCoords_iff xs j (k0 + 1), List.length_cons]
    constructor
    · rintro ⟨hx, hall⟩ k hk
      cases k with
      | zero => simpa using hx
      | succ k' =>
        have h := hall k' (by omega)
        have heq : k0 + 1 + k' = k0 + (k' + 1) := by omega
        rw [heq] at h
        exact h
    · intro hall
      refine ⟨by simpa using hall 0 (by omega), fun k hk => ?_⟩
      have h := hall (k + 1) (by omega)
      have heq : k0 + 1 + k = k0 + (k + 1) := by omega
      rwa [heq]

/-- Column-check fold over `0, …, nSets - 1`, returning `(allFreeOk, sumF1Deficit, sumF1Credit)`. -/
def checkColsGo (D avoidJ : ℕ) (forcedOnes forcedZeros : List (List ℕ))
    (metaTree : T5 SetMeta) (lhsTree rhsTree : T5 ℕ) :
    ℕ → Bool → ℕ → ℕ → (Bool × ℕ × ℕ)
  | 0, ok, f1Def, f1Cred => (ok, f1Def, f1Cred)
  | idx + 1, ok, f1Def, f1Cred =>
    let info := metaTree.get idx
    let cs := info.coords
    let isF0 :=
      isRaneyCoords 0 cs ||
      (decide (0 < avoidJ) && isSelfDisjCoords avoidJ 0 cs) ||
      forcedZeros.any (fun fz => listCoordLe fz cs)
    if isF0 then
      checkColsGo D avoidJ forcedOnes forcedZeros metaTree lhsTree rhsTree idx ok f1Def f1Cred
    else
      let isF1 := forcedOnes.any (fun fo => listCoordLe cs fo)
      let lhsV := lhsTree.get idx
      let rhsV := rhsTree.get idx
      if isF1 then
        checkColsGo D avoidJ forcedOnes forcedZeros metaTree lhsTree rhsTree
          idx ok (f1Def + (D * info.wt + rhsV)) (f1Cred + lhsV)
      else
        let ok' := ok && decide (D * info.wt + rhsV ≤ lhsV)
        checkColsGo D avoidJ forcedOnes forcedZeros metaTree lhsTree rhsTree idx ok' f1Def f1Cred

/-- Fast `O(N + M)` pure-kernel verifier for `ScaledBoardCert r` proving `F.card ≤ T`. -/
def checkScaledBoardCert (r T : ℕ) (cert : ScaledBoardCert r) : Bool :=
  let sets := chooseLists (List.finRange (3 * r)) r
  let nSets := sets.length
  if !(decide (1 ≤ r) && decide (1 ≤ cert.scaleD) && decide (nSets ≤ 8192)) then false
  else
    let metaTree := T5.ofList ⟨[], 0, 0⟩ (sets.map (mkSetMeta r))
    let idxOk :=
      cert.ubTerms.all (fun t => decide (t.1 < nSets)) &&
      cert.covTerms.all (fun t => decide (t.1 < nSets) && decide (t.2.1 < nSets)) &&
      cert.partTerms.all (fun t =>
        decide (t.1 < nSets) && decide (t.2.1 < nSets) && decide (t.2.2.1 < nSets)) &&
      (cert.pairTerms.isEmpty || decide (0 < cert.avoidJ)) &&
      cert.pairTerms.all (fun t => decide (t.1 < nSets) && decide (t.2.1 < nSets))
    let covOk := cert.covTerms.all (fun t =>
      listCoordLe (metaTree.get t.1).coords (metaTree.get t.2.1).coords)
    let partOk := cert.partTerms.all (fun t =>
      let ma := (metaTree.get t.1).mask
      let mb := (metaTree.get t.2.1).mask
      let mc := (metaTree.get t.2.2.1).mask
      ((ma &&& mb) == 0) && ((ma &&& mc) == 0) && ((mb &&& mc) == 0))
    let pairOk := cert.pairTerms.all (fun t =>
      let ia := metaTree.get t.1
      let ib := metaTree.get t.2.1
      ia.coords.all (fun x => decide (cert.avoidJ ≤ x)) &&
      ib.coords.all (fun x => decide (cert.avoidJ ≤ x)) &&
      ((ia.mask &&& ib.mask) == 0))
    let lhs1 := cert.ubTerms.foldl (fun acc t => acc.addAt t.1 t.2) (T5.const 0)
    let lhs2 := cert.covTerms.foldl (fun acc t => acc.addAt t.2.1 t.2.2) lhs1
    let lhs3 := cert.partTerms.foldl
      (fun acc t => ((acc.addAt t.1 t.2.2.2).addAt t.2.1 t.2.2.2).addAt t.2.2.1 t.2.2.2) lhs2
    let lhsTree := cert.pairTerms.foldl
      (fun acc t => (acc.addAt t.1 t.2.2).addAt t.2.1 t.2.2) lhs3
    let rhsTree := cert.covTerms.foldl (fun acc t => acc.addAt t.1 t.2.2) (T5.const 0)
    let (colsOk, f1Def, f1Cred) :=
      checkColsGo cert.scaleD cert.avoidJ cert.forcedOnes cert.forcedZeros
        metaTree lhsTree rhsTree nSets true 0 0
    let objBase :=
      (cert.ubTerms.map Prod.snd).sum +
      (cert.partTerms.map (fun t => 2 * t.2.2.2)).sum +
      (cert.pairTerms.map (fun t => t.2.2)).sum
    idxOk && covOk && partOk && pairOk && colsOk &&
      decide (objBase + f1Def < cert.scaleD * (T + 1) + f1Cred)

/-! ## 4. Soundness Proof of `checkScaledBoardCert` -/

theorem foldl_addAt_sumW {α : Type*} (xs : List α) (idxFn valFn : α → ℕ)
    (hidx : ∀ t ∈ xs, idxFn t < 8192) (init : T5 ℕ) (x : ℕ → ℕ) :
    (xs.foldl (fun acc t => acc.addAt (idxFn t) (valFn t)) init).sumW x =
      init.sumW x + (xs.map (fun t => valFn t * x (idxFn t))).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have ht : idxFn t < 8192 := hidx t List.mem_cons_self
    rw [ih (fun u hu => hidx u (List.mem_cons_of_mem t hu)), T5.sumW_addAt init ht]
    omega

theorem foldl_addAt2_sumW {α : Type*} (xs : List α) (i1 i2 valFn : α → ℕ)
    (h1 : ∀ t ∈ xs, i1 t < 8192) (h2 : ∀ t ∈ xs, i2 t < 8192) (init : T5 ℕ) (x : ℕ → ℕ) :
    (xs.foldl (fun acc t => (acc.addAt (i1 t) (valFn t)).addAt (i2 t) (valFn t)) init).sumW x =
      init.sumW x + (xs.map (fun t => valFn t * (x (i1 t) + x (i2 t)))).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have ht1 : i1 t < 8192 := h1 t List.mem_cons_self
    have ht2 : i2 t < 8192 := h2 t List.mem_cons_self
    rw [ih (fun u hu => h1 u (List.mem_cons_of_mem t hu))
      (fun u hu => h2 u (List.mem_cons_of_mem t hu)),
      T5.sumW_addAt _ ht2, T5.sumW_addAt _ ht1]
    ring

theorem foldl_addAt3_sumW {α : Type*} (xs : List α) (i1 i2 i3 valFn : α → ℕ)
    (h1 : ∀ t ∈ xs, i1 t < 8192) (h2 : ∀ t ∈ xs, i2 t < 8192) (h3 : ∀ t ∈ xs, i3 t < 8192)
    (init : T5 ℕ) (x : ℕ → ℕ) :
    (xs.foldl (fun acc t =>
      ((acc.addAt (i1 t) (valFn t)).addAt (i2 t) (valFn t)).addAt (i3 t) (valFn t)) init).sumW x =
      init.sumW x + (xs.map (fun t => valFn t * (x (i1 t) + x (i2 t) + x (i3 t)))).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have ht1 : i1 t < 8192 := h1 t List.mem_cons_self
    have ht2 : i2 t < 8192 := h2 t List.mem_cons_self
    have ht3 : i3 t < 8192 := h3 t List.mem_cons_self
    rw [ih (fun u hu => h1 u (List.mem_cons_of_mem t hu))
      (fun u hu => h2 u (List.mem_cons_of_mem t hu))
      (fun u hu => h3 u (List.mem_cons_of_mem t hu)),
      T5.sumW_addAt _ ht3, T5.sumW_addAt _ ht2, T5.sumW_addAt _ ht1]
    ring

/-- Self-disjoint `j`-avoider forced-zero lemma: if `F` is shifted with `¬ HasDisjointAvoiders j F`,
no sorted `r`-list `B` on `Fin (3 * r)` with `B.toFinset ∈ F₀` can satisfy
`∀ k < r, 2 * k + j + 1 ≤ B[k].val`. -/
theorem not_mem_of_selfDisj_avoider {r j : ℕ}
    {F : Finset (Finset (Fin (3 * r + 1)))}
    (hSh : IsShifted F) (hNotAv : ¬ HasDisjointAvoiders j F)
    (B : List (Fin (3 * r))) (hBlen : B.length = r) (hPB : List.Pairwise (· < ·) B)
    (hsd : ∀ k (hk : k < B.length), 2 * k + j + 1 ≤ (B[k]).val) :
    B.toFinset.map Fin.castSuccEmb ∉ F := by
  intro hBF
  let emb : Fin (3 * r) ↪ Fin (3 * r + 1) := Fin.castSuccEmb
  let F₀ : Finset (Finset (Fin (3 * r))) :=
    ((Finset.univ : Finset (Fin (3 * r))).powersetCard r).filter (fun A => A.map emb ∈ F)
  have hSh₀ : IsShifted F₀ := by
    rw [isShifted_iff_mem_shiftSet]
    intro A hA u v huv hv hu
    simp only [F₀, Finset.mem_filter, Finset.mem_powersetCard_univ] at hA ⊢
    have hu_er : u ∉ A.erase v := fun h => hu (Finset.mem_of_mem_erase h)
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hu_er, Finset.card_erase_of_mem hv, hA.1]
      exact Nat.sub_add_cancel (hA.1 ▸ Finset.card_pos.2 ⟨v, hv⟩)
    · have hmap_eq : (insert u (A.erase v)).map emb =
          insert (emb u) ((A.map emb).erase (emb v)) := by
        ext y
        simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨x, rfl | ⟨hxv, hxA⟩, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨fun h => hxv (emb.injective h), x, hxA, rfl⟩
        · rintro (rfl | ⟨hyne, x, hxA, rfl⟩)
          · exact ⟨u, Or.inl rfl, rfl⟩
          · exact ⟨x, Or.inr ⟨fun h => hyne (h ▸ rfl), hxA⟩, rfl⟩
      rw [hmap_eq]
      exact (isShifted_iff_mem_shiftSet F).1 hSh (A.map emb) hA.2 (emb u) (emb v)
        huv (Finset.mem_map_of_mem emb hv) (by simpa [Finset.mem_map] using hu)
  have hBF₀ : B.toFinset ∈ F₀ := by
    simp only [F₀, Finset.mem_filter, Finset.mem_powersetCard_univ]
    have hnd : B.Nodup := hPB.imp (fun h => ne_of_lt h)
    exact ⟨by rw [List.toFinset_card_of_nodup hnd, hBlen], hBF⟩
  let mkList (c : ℕ) (hc : c ≤ 1) : List (Fin (3 * r)) :=
    (List.range r).attach.map (fun ⟨k, hk⟩ =>
      ⟨2 * k + j + c, by
        have hkr : k < B.length := by rw [hBlen]; exact List.mem_range.1 hk
        have hle := hsd k hkr
        have hlt := (B[k]'hkr).isLt
        omega⟩)
  have hlen : ∀ c hc, (mkList c hc).length = r := by intro c hc; simp [mkList]
  have hget : ∀ c hc k (hk : k < (mkList c hc).length),
      ((mkList c hc)[k]).val = 2 * k + j + c := by
    intro c hc k hk; simp [mkList]
  have hpw : ∀ c hc, List.Pairwise (· < ·) (mkList c hc) := by
    intro c hc
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    change ((mkList c hc)[a]).val < ((mkList c hc)[b]).val
    rw [hget c hc a ha, hget c hc b hb]; omega
  have hle : ∀ c hc k (hk1 : k < (mkList c hc).length) (hk2 : k < B.length),
      (mkList c hc)[k] ≤ B[k] := by
    intro c hc k hk1 hk2
    change ((mkList c hc)[k]).val ≤ (B[k]).val
    rw [hget c hc k hk1]
    have := hsd k hk2; omega
  have h0_in : (mkList 0 (by omega)).toFinset ∈ F₀ :=
    mem_of_sorted_coord_le hSh₀ (mkList 0 (by omega)) B (hlen 0 (by omega)) hBlen
      (hpw 0 (by omega)) hPB (hle 0 (by omega)) hBF₀
  have h1_in : (mkList 1 (by omega)).toFinset ∈ F₀ :=
    mem_of_sorted_coord_le hSh₀ (mkList 1 (by omega)) B (hlen 1 (by omega)) hBlen
      (hpw 1 (by omega)) hPB (hle 1 (by omega)) hBF₀
  have hdisj : Disjoint (mkList 0 (by omega)).toFinset (mkList 1 (by omega)).toFinset := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rw [List.mem_toFinset, List.mem_iff_getElem] at hx0 hx1
    rcases hx0 with ⟨a, ha, hga⟩
    rcases hx1 with ⟨b, hb, hgb⟩
    have hv0 : x.val = 2 * a + j + 0 := by rw [← hga, hget 0 (by omega) a ha]
    have hv1 : x.val = 2 * b + j + 1 := by rw [← hgb, hget 1 (by omega) b hb]
    omega
  have hav : ∀ c hc, ∀ y ∈ (mkList c hc).toFinset.map emb, j ≤ y.val := by
    intro c hc y hy
    rcases Finset.mem_map.1 hy with ⟨x, hx, rfl⟩
    rw [List.mem_toFinset, List.mem_iff_getElem] at hx
    rcases hx with ⟨a, ha, rfl⟩
    change j ≤ ((mkList c hc)[a]).val
    rw [hget c hc a ha]; omega
  exact hNotAv ⟨(mkList 0 (by omega)).toFinset.map emb, (Finset.mem_filter.1 h0_in).2,
    (mkList 1 (by omega)).toFinset.map emb, (Finset.mem_filter.1 h1_in).2,
    (Finset.disjoint_map emb).2 hdisj, hav 0 (by omega), hav 1 (by omega)⟩

theorem checkColsGo_sound {r : ℕ} (hr : 1 ≤ r) (D avoidJ : ℕ)
    (forcedOnes forcedZeros : List (List ℕ))
    (metaTree : T5 SetMeta) (lhsTree rhsTree : T5 ℕ)
    (sets : List (List (Fin (3 * r)))) (hsets_eq : sets = chooseLists (List.finRange (3 * r)) r)
    (hlen8192 : sets.length ≤ 8192)
    (hmeta : ∀ i (hi : i < sets.length), metaTree.get i = mkSetMeta r (sets[i]'hi))
    (F : Finset (Finset (Fin (3 * r + 1))))
    (hSh : IsShifted F) (hN : NoThreeMatching F)
    (F₀ : Finset (Finset (Fin (3 * r))))
    (hF₀_def : F₀ = ((Finset.univ : Finset (Fin (3 * r))).powersetCard r).filter
      (fun A => A.map Fin.castSuccEmb ∈ F))
    (hSh₀ : IsShifted F₀) (hN₀ : NoThreeMatching F₀)
    (hAv : 0 < avoidJ → ¬ HasDisjointAvoiders avoidJ F)
    (hFO : ∀ fo ∈ forcedOnes, ∀ s ∈ sets, listCoordLe (s.map Fin.val) fo = true → s.toFinset ∈ F₀)
    (hFZ : ∀ fz ∈ forcedZeros, ∀ s ∈ sets, listCoordLe fz (s.map Fin.val) = true → s.toFinset ∉ F₀) :
    let xAt (idx : ℕ) : ℕ := if (sets.getD idx []).toFinset ∈ F₀ then 1 else 0
    let wtAt (idx : ℕ) : ℕ := 1 + fastTopSuffixLen (3 * r) (sets.getD idx [])
    ∀ (k : ℕ) (hk : k ≤ sets.length) (ok0 : Bool) (def0 cred0 : ℕ),
      (checkColsGo D avoidJ forcedOnes forcedZeros metaTree lhsTree rhsTree k ok0 def0 cred0).1 = true →
      ok0 = true ∧
      D * ((List.range k).map (fun i => wtAt i * xAt i)).sum +
        ((List.range k).map (fun i => rhsTree.get i * xAt i)).sum +
        (checkColsGo D avoidJ forcedOnes forcedZeros metaTree lhsTree rhsTree k ok0 def0 cred0).2.2 + def0 ≤
      ((List.range k).map (fun i => lhsTree.get i * xAt i)).sum +
        (checkColsGo D avoidJ forcedOnes forcedZeros metaTree lhsTree rhsTree k ok0 def0 cred0).2.1 + cred0 := by
  intro xAt wtAt k
  induction k with
  | zero =>
    intro _ ok0 def0 cred0 hres
    simp only [checkColsGo, List.range_zero, List.map_nil, List.sum_nil, Nat.mul_zero,
      Nat.zero_add] at hres ⊢
    exact ⟨hres, by omega⟩
  | succ idx ih =>
    intro hk ok0 def0 cred0 hres
    have hidx : idx < sets.length := by omega
    have hgetD : sets.getD idx [] = sets[idx] := by simp [List.getD, hidx]
    have hmem_s : sets[idx] ∈ chooseLists (List.finRange (3 * r)) r :=
      hsets_eq ▸ List.getElem_mem hidx
    have hs_len : sets[idx].length = r := mem_chooseLists_length hmem_s
    have hs_pw : List.Pairwise (· < ·) sets[idx] := pairwise_lt_of_mem_chooseLists_finRange hmem_s
    have hmeta_idx : metaTree.get idx = mkSetMeta r sets[idx] := hmeta idx hidx
    have hwt_eq : (metaTree.get idx).wt = wtAt idx := by
      rw [hmeta_idx]; dsimp [mkSetMeta, wtAt]; rw [hgetD]
    have hcs_eq : (metaTree.get idx).coords = sets[idx].map Fin.val := by
      rw [hmeta_idx]; rfl
    have hrange_succ : ∀ g : ℕ → ℕ,
        ((List.range (idx + 1)).map g).sum = ((List.range idx).map g).sum + g idx := by
      intro g; rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
    dsimp only [checkColsGo] at hres
    rw [hcs_eq] at hres
    set isF0 : Bool :=
      isRaneyCoords 0 (sets[idx].map Fin.val) ||
      (decide (0 < avoidJ) && isSelfDisjCoords avoidJ 0 (sets[idx].map Fin.val)) ||
      forcedZeros.any (fun fz => listCoordLe fz (sets[idx].map Fin.val)) with hisF0_def
    by_cases hF0_b : isF0 = true
    · -- Forced zero column: prove `xAt idx = 0`!
      rw [ite_eq_left_of_eq_true _ _ (eq_true hF0_b)] at hres
      have hnot_in : sets[idx].toFinset ∉ F₀ := by
        have hF0_b' := hF0_b
        simp only [isF0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          List.any_eq_true] at hF0_b'
        rcases hF0_b' with (hran | ⟨hpos, hsd⟩) | ⟨fz, hfz_mem, hfz_le⟩
        · apply not_mem_of_raney_forced_zero hSh₀ hN₀ sets[idx] hs_len hs_pw
          have hall := (isRaneyCoords_iff (sets[idx].map Fin.val) 0).1 hran
          intro m hm
          have h := hall m (by simpa using hm)
          simpa using h
        · intro hin
          have hinF : sets[idx].toFinset.map Fin.castSuccEmb ∈ F := by
            rw [hF₀_def] at hin; exact (Finset.mem_filter.1 hin).2
          apply not_mem_of_selfDisj_avoider hSh (hAv hpos) sets[idx] hs_len hs_pw ?_ hinF
          have hall := (isSelfDisjCoords_iff (sets[idx].map Fin.val) avoidJ 0).1 hsd
          intro m hm
          have h := hall m (by simpa using hm)
          simpa using h
        · exact hFZ fz hfz_mem sets[idx] (List.getElem_mem hidx) hfz_le
      have hx0 : xAt idx = 0 := by
        dsimp only [xAt]; rw [hgetD]; simp [hnot_in]
      rcases ih (by omega) ok0 def0 cred0 hres with ⟨hok, hle⟩
      refine ⟨hok, ?_⟩
      rw [hrange_succ, hrange_succ, hrange_succ, hx0]
      simp only [Nat.mul_zero, Nat.add_zero]
      dsimp only [checkColsGo]
      rw [hcs_eq, ← hisF0_def, ite_eq_left_of_eq_true _ _ (eq_true hF0_b)]
      exact hle
    · -- Not forced zero: split on `isF1`!
      rw [ite_eq_right_of_eq_false _ _ (eq_false hF0_b)] at hres
      set isF1 : Bool := forcedOnes.any (fun fo => listCoordLe (sets[idx].map Fin.val) fo) with hisF1_def
      by_cases hF1_b : isF1 = true
      · -- Forced one column: prove `xAt idx = 1`!
        rw [ite_eq_left_of_eq_true _ _ (eq_true hF1_b)] at hres
        have hin : sets[idx].toFinset ∈ F₀ := by
          have hF1_b' := hF1_b
          simp only [isF1, List.any_eq_true] at hF1_b'
          rcases hF1_b' with ⟨fo, hfo_mem, hfo_le⟩
          exact hFO fo hfo_mem sets[idx] (List.getElem_mem hidx) hfo_le
        have hx1 : xAt idx = 1 := by
          dsimp only [xAt]; rw [hgetD]; simp [hin]
        rcases ih (by omega) ok0 (def0 + (D * (metaTree.get idx).wt + rhsTree.get idx))
          (cred0 + lhsTree.get idx) hres with ⟨hok, hle⟩
        refine ⟨hok, ?_⟩
        rw [hrange_succ, hrange_succ, hrange_succ, hx1, Nat.mul_one, Nat.mul_one, Nat.mul_one]
        dsimp only [checkColsGo]
        rw [hcs_eq, ← hisF0_def, ite_eq_right_of_eq_false _ _ (eq_false hF0_b),
          ← hisF1_def, ite_eq_left_of_eq_true _ _ (eq_true hF1_b)]
        rw [hwt_eq] at hle ⊢
        rw [Nat.mul_add]
        omega
      · -- Free column: check `D * wt + rhs ≤ lhs`!
        rw [ite_eq_right_of_eq_false _ _ (eq_false hF1_b)] at hres
        rcases ih (by omega) (ok0 && decide (D * (metaTree.get idx).wt + rhsTree.get idx ≤ lhsTree.get idx))
          def0 cred0 hres with ⟨hok_and, hle⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_and
        rcases hok_and with ⟨hok0, hcol_le⟩
        rw [hwt_eq] at hcol_le
        have hcol_mul : (D * wtAt idx + rhsTree.get idx) * xAt idx ≤ lhsTree.get idx * xAt idx :=
          Nat.mul_le_mul_right (xAt idx) hcol_le
        rw [Nat.add_mul, Nat.mul_assoc] at hcol_mul
        refine ⟨hok0, ?_⟩
        rw [hrange_succ, hrange_succ, hrange_succ]
        dsimp only [checkColsGo]
        rw [hcs_eq, ← hisF0_def, ite_eq_right_of_eq_false _ _ (eq_false hF0_b),
          ← hisF1_def, ite_eq_right_of_eq_false _ _ (eq_false hF1_b)]
        rw [Nat.mul_add]
        omega

/-- **Main Soundness Theorem (`card_le_of_scaledBoardCert`):**
If `checkScaledBoardCert r T cert = true`, then any left-shifted `r`-uniform `NoThreeMatching`
family `F` on `Fin (3r + 1)` satisfying the branch hypotheses (`hAv`, `hFO`, `hFZ`) satisfies
`F.card ≤ T`. -/
theorem card_le_of_scaledBoardCert {r T : ℕ} (cert : ScaledBoardCert r)
    (hcert : checkScaledBoardCert r T cert = true)
    (F : Finset (Finset (Fin (3 * r + 1))))
    (hSh : IsShifted F) (hU : IsUniform r F) (hN : NoThreeMatching F)
    (hAv : 0 < cert.avoidJ → ¬ HasDisjointAvoiders cert.avoidJ F)
    (hFO : ∀ fo ∈ cert.forcedOnes, ∀ s ∈ chooseLists (List.finRange (3 * r)) r,
      listCoordLe (s.map Fin.val) fo = true → s.toFinset.map Fin.castSuccEmb ∈ F)
    (hFZ : ∀ fz ∈ cert.forcedZeros, ∀ s ∈ chooseLists (List.finRange (3 * r)) r,
      listCoordLe fz (s.map Fin.val) = true → s.toFinset.map Fin.castSuccEmb ∉ F) :
    F.card ≤ T := by
  unfold checkScaledBoardCert at hcert
  dsimp only at hcert
  set sets := chooseLists (List.finRange (3 * r)) r with hsets_def
  set nSets := sets.length
  by_cases hguard : (decide (1 ≤ r) && decide (1 ≤ cert.scaleD) && decide (nSets ≤ 8192)) = false
  · rw [hguard] at hcert; simp at hcert
  · have hguard_t : (decide (1 ≤ r) && decide (1 ≤ cert.scaleD) && decide (nSets ≤ 8192)) = true := by
      cases h : (decide (1 ≤ r) && decide (1 ≤ cert.scaleD) && decide (nSets ≤ 8192))
      · exact absurd h hguard
      · rfl
    rw [hguard_t] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard_t
    rcases hguard_t with ⟨⟨hr, hD_pos⟩, hnSets_le⟩
    set metaTree := T5.ofList ⟨[], 0, 0⟩ (sets.map (mkSetMeta r))
    set lhs1 := cert.ubTerms.foldl (fun acc t => acc.addAt t.1 t.2) (T5.const 0)
    set lhs2 := cert.covTerms.foldl (fun acc t => acc.addAt t.2.1 t.2.2) lhs1
    set lhs3 := cert.partTerms.foldl
      (fun acc t => ((acc.addAt t.1 t.2.2.2).addAt t.2.1 t.2.2.2).addAt t.2.2.1 t.2.2.2) lhs2
    set lhsTree := cert.pairTerms.foldl
      (fun acc t => (acc.addAt t.1 t.2.2).addAt t.2.1 t.2.2) lhs3
    set rhsTree := cert.covTerms.foldl (fun acc t => acc.addAt t.1 t.2.2) (T5.const 0)
    set colsRes := checkColsGo cert.scaleD cert.avoidJ cert.forcedOnes cert.forcedZeros
      metaTree lhsTree rhsTree nSets true 0 0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with ⟨⟨⟨⟨⟨hidx, hcov⟩, hpart⟩, hpair⟩, hcolsOk⟩, hobj_lt⟩
    rcases hidx with ⟨⟨⟨⟨hub_idx, hcov_idx⟩, hpart_idx⟩, hpair_av⟩, hpair_idx⟩
    -- Build `[3r]`-board trace `F₀`
    let emb : Fin (3 * r) ↪ Fin (3 * r + 1) := Fin.castSuccEmb
    let F₀ : Finset (Finset (Fin (3 * r))) :=
      ((Finset.univ : Finset (Fin (3 * r))).powersetCard r).filter (fun A => A.map emb ∈ F)
    have hSh₀ : IsShifted F₀ := by
      rw [isShifted_iff_mem_shiftSet]
      intro A hA u v huv hv hu
      simp only [F₀, Finset.mem_filter, Finset.mem_powersetCard_univ] at hA ⊢
      have hu_er : u ∉ A.erase v := fun h => hu (Finset.mem_of_mem_erase h)
      refine ⟨?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hu_er, Finset.card_erase_of_mem hv, hA.1]
        exact Nat.sub_add_cancel (hA.1 ▸ Finset.card_pos.2 ⟨v, hv⟩)
      · have hmap_eq : (insert u (A.erase v)).map emb =
            insert (emb u) ((A.map emb).erase (emb v)) := by
          ext y
          simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨x, rfl | ⟨hxv, hxA⟩, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨fun h => hxv (emb.injective h), x, hxA, rfl⟩
          · rintro (rfl | ⟨hyne, x, hxA, rfl⟩)
            · exact ⟨u, Or.inl rfl, rfl⟩
            · exact ⟨x, Or.inr ⟨fun h => hyne (h ▸ rfl), hxA⟩, rfl⟩
        rw [hmap_eq]
        exact (isShifted_iff_mem_shiftSet F).1 hSh (A.map emb) hA.2 (emb u) (emb v)
          huv (Finset.mem_map_of_mem emb hv) (by simpa [Finset.mem_map] using hu)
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
    let xAt (idx : ℕ) : ℕ := if (sets.getD idx []).toFinset ∈ F₀ then 1 else 0
    let wtAt (idx : ℕ) : ℕ := 1 + fastTopSuffixLen (3 * r) (sets.getD idx [])
    have hgetD_eq : ∀ idx (hi : idx < sets.length), sets.getD idx [] = sets[idx] := by
      intro idx hi; simp [List.getD, hi]
    have hxAt_zero_ge : ∀ idx, nSets ≤ idx → xAt idx = 0 := by
      intro idx hge
      have hget : sets.getD idx [] = [] := by
        simp only [List.getD, List.getElem?_eq_none (show sets.length ≤ idx from hge), Option.getD_none]
      have hempty_not : (∅ : Finset (Fin (3 * r))) ∉ F₀ := by
        intro hmem
        have hc := (Finset.mem_powersetCard_univ.1 (Finset.mem_filter.1 hmem).1)
        simp at hc; omega
      dsimp only [xAt]
      rw [hget, List.toFinset_nil]
      simp [hempty_not]
    have hmeta_get : ∀ i (hi : i < sets.length), metaTree.get i = mkSetMeta r sets[i] := by
      intro i hi
      dsimp only [metaTree]
      rw [T5.get_ofList _ _ (by simp only [List.length_map]; exact hnSets_le) (by simp [hi])]
      simp
    have hsets_nd : (sets.map List.toFinset).Nodup := by
      rw [List.nodup_map_iff_inj_on chooseLists_nodup]
      intro s₁ hs₁ s₂ hs₂ heq
      exact chooseLists_toFinset_inj hs₁ hs₂ heq
    have hsum_F0 : (∑ A ∈ F₀, (1 + (topSuffix A).card)) =
        ((List.range nSets).map (fun idx => wtAt idx * xAt idx)).sum := by
      have h1 : ((List.range nSets).map (fun idx => wtAt idx * xAt idx)).sum =
          (sets.map (fun s => (1 + fastTopSuffixLen (3 * r) s) *
            (if s.toFinset ∈ F₀ then 1 else 0))).sum := by
        congr 1
        apply List.ext_getElem (by simp [nSets])
        intro idx h1 _
        simp only [List.getElem_map, List.getElem_range]
        have hidx : idx < sets.length := by simpa [nSets] using h1
        dsimp only [wtAt, xAt]
        rw [hgetD_eq idx hidx]
      rw [h1]
      have h2 : sets.map (fun s => (1 + fastTopSuffixLen (3 * r) s) *
            (if s.toFinset ∈ F₀ then 1 else 0)) =
          (sets.map List.toFinset).map (fun sf =>
            if sf ∈ F₀ then 1 + (topSuffix sf).card else 0) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro s hs
        have hs_pw : List.Pairwise (· < ·) s := pairwise_lt_of_mem_chooseLists_finRange hs
        rw [Function.comp_apply, fastTopSuffixLen_eq_card_topSuffix hr hs_pw]
        by_cases h : s.toFinset ∈ F₀ <;> simp [h]
      rw [h2, ← List.sum_toFinset _ hsets_nd, Finset.sum_ite_mem]
      have hinter : (sets.map List.toFinset).toFinset ∩ F₀ = F₀ := by
        rw [Finset.inter_eq_right]
        intro A hA
        rw [List.mem_toFinset]
        exact (mem_allRSetsList_iff A).2 (Finset.mem_filter.1 hA).1
      rw [hinter]
    -- Apply `checkColsGo_sound`
    have hFO' : ∀ fo ∈ cert.forcedOnes, ∀ s ∈ sets,
        listCoordLe (s.map Fin.val) fo = true → s.toFinset ∈ F₀ := by
      intro fo hfo s hs hle
      have hs_pw := pairwise_lt_of_mem_chooseLists_finRange hs
      have hs_nd : s.Nodup := hs_pw.imp (fun h => ne_of_lt h)
      have hs_card : s.toFinset.card = r := by
        rw [List.toFinset_card_of_nodup hs_nd, mem_chooseLists_length hs]
      exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard_univ.2 hs_card, hFO fo hfo s hs hle⟩
    have hFZ' : ∀ fz ∈ cert.forcedZeros, ∀ s ∈ sets,
        listCoordLe fz (s.map Fin.val) = true → s.toFinset ∉ F₀ := by
      intro fz hfz s hs hle hin
      exact hFZ fz hfz s hs hle (Finset.mem_filter.1 hin).2
    have hcols_ineq := (checkColsGo_sound hr cert.scaleD cert.avoidJ cert.forcedOnes cert.forcedZeros
      metaTree lhsTree rhsTree sets hsets_def hnSets_le hmeta_get F hSh hN F₀ rfl hSh₀ hN₀
      hAv hFO' hFZ' nSets le_rfl true 0 0 hcolsOk).2
    dsimp only at hcols_ineq
    -- Rewrite range sums via `T5.sumW`
    have hrhs_range : ((List.range nSets).map (fun i => rhsTree.get i * xAt i)).sum =
        rhsTree.sumW xAt := by
      rw [T5.sumW_eq_sumFn, T5.sumFn_eq_range_of_zero hnSets_le]
      intro k hk _; rw [hxAt_zero_ge k hk, Nat.mul_zero]
    have hlhs_range : ((List.range nSets).map (fun i => lhsTree.get i * xAt i)).sum =
        lhsTree.sumW xAt := by
      rw [T5.sumW_eq_sumFn, T5.sumFn_eq_range_of_zero hnSets_le]
      intro k hk _; rw [hxAt_zero_ge k hk, Nat.mul_zero]
    -- Evaluate `rhsTree.sumW xAt` and `lhsTree.sumW xAt`
    have hub_lt8192 : ∀ t ∈ cert.ubTerms, t.1 < 8192 := fun t ht =>
      lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.1 hub_idx t ht)) hnSets_le
    have hcov_lt1 : ∀ t ∈ cert.covTerms, t.1 < 8192 := fun t ht => by
      have h := List.all_eq_true.1 hcov_idx t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact lt_of_lt_of_le h.1 hnSets_le
    have hcov_lt2 : ∀ t ∈ cert.covTerms, t.2.1 < 8192 := fun t ht => by
      have h := List.all_eq_true.1 hcov_idx t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact lt_of_lt_of_le h.2 hnSets_le
    have hpart_lt1 : ∀ t ∈ cert.partTerms, t.1 < 8192 := fun t ht => by
      have h := List.all_eq_true.1 hpart_idx t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact lt_of_lt_of_le h.1.1 hnSets_le
    have hpart_lt2 : ∀ t ∈ cert.partTerms, t.2.1 < 8192 := fun t ht => by
      have h := List.all_eq_true.1 hpart_idx t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact lt_of_lt_of_le h.1.2 hnSets_le
    have hpart_lt3 : ∀ t ∈ cert.partTerms, t.2.2.1 < 8192 := fun t ht => by
      have h := List.all_eq_true.1 hpart_idx t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact lt_of_lt_of_le h.2 hnSets_le
    have hpair_lt1 : ∀ t ∈ cert.pairTerms, t.1 < 8192 := fun t ht => by
      have h := List.all_eq_true.1 hpair_idx t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact lt_of_lt_of_le h.1 hnSets_le
    have hpair_lt2 : ∀ t ∈ cert.pairTerms, t.2.1 < 8192 := fun t ht => by
      have h := List.all_eq_true.1 hpair_idx t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact lt_of_lt_of_le h.2 hnSets_le
    have hrhs_eval : rhsTree.sumW xAt = (cert.covTerms.map (fun t => t.2.2 * xAt t.1)).sum := by
      dsimp only [rhsTree]
      rw [foldl_addAt_sumW cert.covTerms Prod.fst (fun t => t.2.2) hcov_lt1, T5.sumW_const_zero,
        Nat.zero_add]
    have hlhs_eval : lhsTree.sumW xAt =
        (cert.ubTerms.map (fun t => t.2 * xAt t.1)).sum +
        (cert.covTerms.map (fun t => t.2.2 * xAt t.2.1)).sum +
        (cert.partTerms.map (fun t => t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1))).sum +
        (cert.pairTerms.map (fun t => t.2.2 * (xAt t.1 + xAt t.2.1))).sum := by
      dsimp only [lhsTree, lhs3, lhs2, lhs1]
      rw [foldl_addAt2_sumW cert.pairTerms Prod.fst (fun t => t.2.1) (fun t => t.2.2) hpair_lt1 hpair_lt2,
        foldl_addAt3_sumW cert.partTerms Prod.fst (fun t => t.2.1) (fun t => t.2.2.1)
          (fun t => t.2.2.2) hpart_lt1 hpart_lt2 hpart_lt3,
        foldl_addAt_sumW cert.covTerms (fun t => t.2.1) (fun t => t.2.2) hcov_lt2,
        foldl_addAt_sumW cert.ubTerms Prod.fst Prod.snd hub_lt8192,
        T5.sumW_const_zero, Nat.zero_add]
    -- Bound each of the 4 sums!
    have hub_le : (cert.ubTerms.map (fun t => t.2 * xAt t.1)).sum ≤
        (cert.ubTerms.map Prod.snd).sum := by
      have : ∀ ts : List (ℕ × ℕ),
          (ts.map (fun t => t.2 * xAt t.1)).sum ≤ (ts.map Prod.snd).sum := by
        intro ts; induction ts with
        | nil => simp
        | cons t tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hxle : xAt t.1 ≤ 1 := by dsimp [xAt]; split <;> omega
          have hw : t.2 * xAt t.1 ≤ t.2 := by simpa using Nat.mul_le_mul_left t.2 hxle
          omega
      exact this _
    have hcov_le : (cert.covTerms.map (fun t => t.2.2 * xAt t.2.1)).sum ≤
        (cert.covTerms.map (fun t => t.2.2 * xAt t.1)).sum := by
      suffices h : ∀ ts : List (ℕ × ℕ × ℕ), (∀ t ∈ ts, t ∈ cert.covTerms) →
          (ts.map (fun t => t.2.2 * xAt t.2.1)).sum ≤ (ts.map (fun t => t.2.2 * xAt t.1)).sum by
        exact h cert.covTerms (fun _ h => h)
      intro ts; induction ts with
      | nil => intro _; simp
      | cons t tl ih =>
        intro hmem; simp only [List.map_cons, List.sum_cons]
        have ht_in := hmem t List.mem_cons_self
        have hidx_uv := List.all_eq_true.1 hcov_idx t ht_in
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hidx_uv
        rcases hidx_uv with ⟨hu_lt, hv_lt⟩
        have hcov_uv := List.all_eq_true.1 hcov t ht_in
        rw [hmeta_get t.1 hu_lt, hmeta_get t.2.1 hv_lt] at hcov_uv
        dsimp only [mkSetMeta] at hcov_uv
        rcases (listCoordLe_iff _ _).1 hcov_uv with ⟨_, hall_le⟩
        have hxvu : xAt t.2.1 ≤ xAt t.1 := by
          dsimp only [xAt]
          rw [hgetD_eq t.2.1 hv_lt, hgetD_eq t.1 hu_lt]
          by_cases hxv : sets[t.2.1].toFinset ∈ F₀
          · have hu_mem : sets[t.1] ∈ chooseLists (List.finRange (3 * r)) r := List.getElem_mem hu_lt
            have hv_mem : sets[t.2.1] ∈ chooseLists (List.finRange (3 * r)) r := List.getElem_mem hv_lt
            have hxu : sets[t.1].toFinset ∈ F₀ := by
              refine mem_of_sorted_coord_le hSh₀ sets[t.1] sets[t.2.1]
                (mem_chooseLists_length hu_mem) (mem_chooseLists_length hv_mem)
                (pairwise_lt_of_mem_chooseLists_finRange hu_mem)
                (pairwise_lt_of_mem_chooseLists_finRange hv_mem) ?_ hxv
              intro k hk1 hk2
              have h := hall_le k (by simpa using hk1) (by simpa using hk2)
              simpa using h
            simp only [hxv, hxu, ↓reduceIte, le_refl]
          · simp only [hxv, ↓reduceIte, Nat.zero_le]
        have hw : t.2.2 * xAt t.2.1 ≤ t.2.2 * xAt t.1 := Nat.mul_le_mul_left t.2.2 hxvu
        have htl := ih (fun u hu => hmem u (List.mem_cons_of_mem _ hu))
        omega
    have hpart_le : (cert.partTerms.map (fun t => t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1))).sum ≤
        (cert.partTerms.map (fun t => 2 * t.2.2.2)).sum := by
      suffices h : ∀ ts : List (ℕ × ℕ × ℕ × ℕ), (∀ t ∈ ts, t ∈ cert.partTerms) →
          (ts.map (fun t => t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1))).sum ≤
          (ts.map (fun t => 2 * t.2.2.2)).sum by
        exact h cert.partTerms (fun _ h => h)
      intro ts; induction ts with
      | nil => intro _; simp
      | cons t tl ih =>
        intro hmem; simp only [List.map_cons, List.sum_cons]
        have ht_in := hmem t List.mem_cons_self
        have hidx_p := List.all_eq_true.1 hpart_idx t ht_in
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hidx_p
        rcases hidx_p with ⟨⟨ha_lt, hb_lt⟩, hc_lt⟩
        have hp_ok := List.all_eq_true.1 hpart t ht_in
        rw [hmeta_get t.1 ha_lt, hmeta_get t.2.1 hb_lt, hmeta_get t.2.2.1 hc_lt] at hp_ok
        dsimp only [mkSetMeta] at hp_ok
        simp only [Bool.and_eq_true, beq_iff_eq] at hp_ok
        rcases hp_ok with ⟨⟨hab, hac⟩, hbc⟩
        have hsum2 : xAt t.1 + xAt t.2.1 + xAt t.2.2.1 ≤ 2 := by
          by_cases ha : (sets.getD t.1 []).toFinset ∈ F₀ <;>
            by_cases hb : (sets.getD t.2.1 []).toFinset ∈ F₀ <;>
            by_cases hc : (sets.getD t.2.2.1 []).toFinset ∈ F₀
          · exfalso
            rw [hgetD_eq t.1 ha_lt] at ha
            rw [hgetD_eq t.2.1 hb_lt] at hb
            rw [hgetD_eq t.2.2.1 hc_lt] at hc
            exact hN₀ ⟨_, ha, _, hb, _, hc,
              disjoint_toFinset_of_bitmask_and_eq_zero hab,
              disjoint_toFinset_of_bitmask_and_eq_zero hac,
              disjoint_toFinset_of_bitmask_and_eq_zero hbc⟩
          all_goals
            dsimp only [xAt]
            simp only [ha, hb, hc, ↓reduceIte]
            omega
        have hw : t.2.2.2 * (xAt t.1 + xAt t.2.1 + xAt t.2.2.1) ≤ 2 * t.2.2.2 := by
          have := Nat.mul_le_mul_left t.2.2.2 hsum2; linarith
        have htl := ih (fun u hu => hmem u (List.mem_cons_of_mem _ hu))
        omega
    have hpair_le : (cert.pairTerms.map (fun t => t.2.2 * (xAt t.1 + xAt t.2.1))).sum ≤
        (cert.pairTerms.map (fun t => t.2.2)).sum := by
      suffices h : ∀ ts : List (ℕ × ℕ × ℕ), (∀ t ∈ ts, t ∈ cert.pairTerms) →
          (ts.map (fun t => t.2.2 * (xAt t.1 + xAt t.2.1))).sum ≤
          (ts.map (fun t => t.2.2)).sum by
        exact h cert.pairTerms (fun _ h => h)
      intro ts; induction ts with
      | nil => intro _; simp
      | cons t tl ih =>
        intro hmem; simp only [List.map_cons, List.sum_cons]
        have ht_in := hmem t List.mem_cons_self
        have hpos_av : 0 < cert.avoidJ := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hpair_av
          rcases hpair_av with hempty | hpos
          · cases hpt : cert.pairTerms with
            | nil => rw [hpt] at ht_in; cases ht_in
            | cons _ _ => rw [hpt] at hempty; simp at hempty
          · exact hpos
        have hidx_p := List.all_eq_true.1 hpair_idx t ht_in
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hidx_p
        rcases hidx_p with ⟨ha_lt, hb_lt⟩
        have hp_ok := List.all_eq_true.1 hpair t ht_in
        rw [hmeta_get t.1 ha_lt, hmeta_get t.2.1 hb_lt] at hp_ok
        dsimp only [mkSetMeta] at hp_ok
        simp only [Bool.and_eq_true, beq_iff_eq] at hp_ok
        rcases hp_ok with ⟨⟨hava, havb⟩, hab⟩
        have hsum1 : xAt t.1 + xAt t.2.1 ≤ 1 := by
          by_cases ha : (sets.getD t.1 []).toFinset ∈ F₀ <;>
            by_cases hb : (sets.getD t.2.1 []).toFinset ∈ F₀
          · exfalso
            rw [hgetD_eq t.1 ha_lt] at ha
            rw [hgetD_eq t.2.1 hb_lt] at hb
            have haF : sets[t.1].toFinset.map emb ∈ F := (Finset.mem_filter.1 ha).2
            have hbF : sets[t.2.1].toFinset.map emb ∈ F := (Finset.mem_filter.1 hb).2
            have hdab : Disjoint (sets[t.1].toFinset.map emb) (sets[t.2.1].toFinset.map emb) :=
              (Finset.disjoint_map emb).2 (disjoint_toFinset_of_bitmask_and_eq_zero hab)
            have hava' : ∀ y ∈ sets[t.1].toFinset.map emb, cert.avoidJ ≤ y.val := by
              intro y hy
              rcases Finset.mem_map.1 hy with ⟨x, hx, rfl⟩
              have hx_mem : x.val ∈ sets[t.1].map Fin.val :=
                List.mem_map_of_mem (List.mem_toFinset.1 hx)
              exact of_decide_eq_true (List.all_eq_true.1 hava x.val hx_mem)
            have havb' : ∀ y ∈ sets[t.2.1].toFinset.map emb, cert.avoidJ ≤ y.val := by
              intro y hy
              rcases Finset.mem_map.1 hy with ⟨x, hx, rfl⟩
              have hx_mem : x.val ∈ sets[t.2.1].map Fin.val :=
                List.mem_map_of_mem (List.mem_toFinset.1 hx)
              exact of_decide_eq_true (List.all_eq_true.1 havb x.val hx_mem)
            exact hAv hpos_av ⟨_, haF, _, hbF, hdab, hava', havb'⟩
          all_goals
            dsimp only [xAt]
            simp only [ha, hb, ↓reduceIte]
            omega
        have hw : t.2.2 * (xAt t.1 + xAt t.2.1) ≤ t.2.2 := by
          simpa using Nat.mul_le_mul_left t.2.2 hsum1
        have htl := ih (fun u hu => hmem u (List.mem_cons_of_mem _ hu))
        omega
    -- Combine all bounds to get `scaleD * F.card < scaleD * (T + 1)`!
    rw [hrhs_range, hlhs_range, hrhs_eval, hlhs_eval] at hcols_ineq
    have hD_sum_lt : cert.scaleD * ((List.range nSets).map (fun i => wtAt i * xAt i)).sum <
        cert.scaleD * (T + 1) := by
      have h1 : cert.scaleD * ((List.range nSets).map (fun i => wtAt i * xAt i)).sum + colsRes.2.2 ≤
          ((cert.ubTerms.map Prod.snd).sum + (cert.partTerms.map (fun t => 2 * t.2.2.2)).sum +
            (cert.pairTerms.map (fun t => t.2.2)).sum) + colsRes.2.1 := by
        linarith
      linarith
    have hsum_le_T : ((List.range nSets).map (fun i => wtAt i * xAt i)).sum ≤ T := by
      have hlt : ((List.range nSets).map (fun i => wtAt i * xAt i)).sum < T + 1 :=
        Nat.lt_of_mul_lt_mul_left hD_sum_lt
      omega
    exact le_trans hboard (hsum_F0.symm ▸ hsum_le_T)

/-! ## 5. Compressed `J ≥ 2` Avoider Partition & Branch Membership Helpers -/

/-- For any `r ≥ 2` and left-shifted `r`-uniform `NoThreeMatching` family `F` on `Fin (3r + 1)`
with `HasDisjointAvoiders 2 F`, compressing the two disjoint `{0, 1}`-avoiders onto
`{2, …, 2r + 1}` produces disjoint `r`-subsets `B', C' ∈ F` with `B' ∪ C' = {2, …, 2r + 1}` and
`2 ∈ B'`. -/
theorem exists_compressed_avoiders_2 {r : ℕ} (hr : 2 ≤ r)
    {F : Finset (Finset (Fin (3 * r + 1)))}
    (hSh : IsShifted F) (hU : IsUniform r F) (hJ2 : HasDisjointAvoiders 2 F) :
    ∃ B' C' : Finset (Fin (3 * r + 1)),
      B' ∈ F ∧ C' ∈ F ∧ B'.card = r ∧ C'.card = r ∧ Disjoint B' C' ∧
      (∀ x : Fin (3 * r + 1), x ∈ B' ∪ C' ↔ 2 ≤ x.val ∧ x.val < 2 * r + 2) ∧
      (⟨2, by omega⟩ : Fin (3 * r + 1)) ∈ B' := by
  have hdown := (isShifted_iff_gale_downward F).1 hSh
  rcases hJ2 with ⟨B, hBF, C, hCF, hdBC, havB, havC⟩
  have hB_card : B.card = r := hU B hBF
  have hC_card : C.card = r := hU C hCF
  let U := B ∪ C
  have hU_card : U.card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdBC, hB_card, hC_card]; omega
  let embU : Fin (2 * r) ↪o Fin (3 * r + 1) := U.orderEmbOfFin hU_card
  have hembU_ge : ∀ k : Fin (2 * r), 2 + k.val ≤ (embU k).val := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      have hmem : embU ⟨0, hk⟩ ∈ U := Finset.orderEmbOfFin_mem U hU_card ⟨0, hk⟩
      rcases Finset.mem_union.1 hmem with h | h
      · simpa using havB _ h
      · simpa using havC _ h
    | succ k ih =>
      have hk_lt : k < 2 * r := by omega
      have hprev : 2 + k ≤ (embU ⟨k, hk_lt⟩).val := ih hk_lt
      have hlt : (embU ⟨k, hk_lt⟩).val < (embU ⟨k + 1, hk⟩).val :=
        embU.strictMono (Fin.mk_lt_of_lt_val (show k < k + 1 by omega))
      change 2 + (k + 1) ≤ (embU ⟨k + 1, hk⟩).val
      omega
  let compEmb : Fin (2 * r) ↪ Fin (3 * r + 1) :=
    ⟨fun k => ⟨2 + k.val, by have := k.isLt; omega⟩,
     fun k₁ k₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
  let KB : Finset (Fin (2 * r)) := Finset.univ.filter (fun k => embU k ∈ B)
  let KC : Finset (Fin (2 * r)) := Finset.univ.filter (fun k => embU k ∈ C)
  let B0 : Finset (Fin (3 * r + 1)) := KB.map compEmb
  let C0 : Finset (Fin (3 * r + 1)) := KC.map compEmb
  have hKB_map : KB.map embU.toEmbedding = B := by
    ext x
    simp only [KB, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hxB
      have hxR : x ∈ Set.range embU := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_union_left C hxB
      rcases hxR with ⟨k, rfl⟩; exact ⟨k, hxB, rfl⟩
  have hKC_map : KC.map embU.toEmbedding = C := by
    ext x
    simp only [KC, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hxC
      have hxR : x ∈ Set.range embU := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_union_right B hxC
      rcases hxR with ⟨k, rfl⟩; exact ⟨k, hxC, rfl⟩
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
    change 2 + k.val < m; omega
  have hB0_in : B0 ∈ F := hdown B0 B hBF (hKB_map ▸ hGale_comp KB)
  have hC0_in : C0 ∈ F := hdown C0 C hCF (hKC_map ▸ hGale_comp KC)
  have hB0_card : B0.card = r := hU B0 hB0_in
  have hC0_card : C0.card = r := hU C0 hC0_in
  have hd0 : Disjoint B0 C0 := (Finset.disjoint_map compEmb).2 <|
    Finset.disjoint_left.2 fun k hkB hkC => by
      simp only [KB, KC, Finset.mem_filter] at hkB hkC
      exact Finset.disjoint_left.1 hdBC hkB.2 hkC.2
  have hunion : ∀ x : Fin (3 * r + 1), x ∈ B0 ∪ C0 ↔ 2 ≤ x.val ∧ x.val < 2 * r + 2 := by
    intro x
    simp only [B0, C0, KB, KC, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩)
      · have hk := k.isLt; exact ⟨show 2 ≤ 2 + k.val by omega, show 2 + k.val < 2 * r + 2 by omega⟩
      · have hk := k.isLt; exact ⟨show 2 ≤ 2 + k.val by omega, show 2 + k.val < 2 * r + 2 by omega⟩
    · rintro ⟨hx1, hx2⟩
      let k : Fin (2 * r) := ⟨x.val - 2, by omega⟩
      have hck : compEmb k = x := Fin.ext (show 2 + (x.val - 2) = x.val by omega)
      have hmemU : embU k ∈ U := Finset.orderEmbOfFin_mem U hU_card k
      rcases Finset.mem_union.1 hmemU with h | h
      · exact Or.inl ⟨k, h, hck⟩
      · exact Or.inr ⟨k, h, hck⟩
  have h2_mem : (⟨2, by omega⟩ : Fin (3 * r + 1)) ∈ B0 ∪ C0 :=
    (hunion ⟨2, by omega⟩).2 ⟨le_rfl, show 2 < 2 * r + 2 by omega⟩
  rcases Finset.mem_union.1 h2_mem with h2B | h2C
  · exact ⟨B0, C0, hB0_in, hC0_in, hB0_card, hC0_card, hd0, hunion, h2B⟩
  · exact ⟨C0, B0, hC0_in, hB0_in, hC0_card, hB0_card, hd0.symm,
      fun x => by rw [Finset.union_comm]; exact hunion x, h2C⟩

/-- **Forced-Zero Generator for `J ≥ 2`:**
If `F` is shifted, `r`-uniform (`r ≥ 2`), `NoThreeMatching` on `Fin (3r + 1)` with
`HasDisjointAvoiders 2 F`, then NO `s ∈ chooseLists (List.finRange (3r)) r` satisfying
`[0, 1, 2r + 2, …, 3r - 1] ≤_coord s` can have `s.toFinset.map Fin.castSuccEmb ∈ F`. -/
theorem not_mem_of_j2_top_tail {r : ℕ} (hr : 2 ≤ r)
    {F : Finset (Finset (Fin (3 * r + 1)))}
    (hSh : IsShifted F) (hU : IsUniform r F) (hN : NoThreeMatching F)
    (hJ2 : HasDisjointAvoiders 2 F)
    {s : List (Fin (3 * r))} (hs : s ∈ chooseLists (List.finRange (3 * r)) r)
    (hle : listCoordLe ([0, 1] ++ (List.range (r - 2)).map (fun k => 2 * r + 2 + k))
      (s.map Fin.val) = true) :
    s.toFinset.map Fin.castSuccEmb ∉ F := by
  intro hsF
  rcases exists_compressed_avoiders_2 hr hSh hU hJ2 with
    ⟨B', C', hBF, hCF, _, _, hdBC, hunion, _⟩
  let fzList : List (Fin (3 * r + 1)) :=
    [⟨0, by omega⟩, ⟨1, by omega⟩] ++
      (List.range (r - 2)).attach.map (fun ⟨k, hk⟩ =>
        ⟨2 * r + 2 + k, by have := List.mem_range.1 hk; omega⟩)
  have hfz_len : fzList.length = r := by simp [fzList]; omega
  have hfz_map : fzList.map Fin.val =
      [0, 1] ++ (List.range (r - 2)).map (fun k => 2 * r + 2 + k) := by
    simp [fzList, List.map_map, Function.comp_def]
  have hfz_pw : List.Pairwise (· < ·) fzList := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have hget : ∀ i (hi : i < fzList.length),
        (fzList[i]).val = if i = 0 then 0 else if i = 1 then 1 else 2 * r + i := by
      intro i hi
      have h1 : (fzList[i]).val = (fzList.map Fin.val)[i]'(by simpa using hi) :=
        (List.getElem_map Fin.val).symm
      rw [h1]
      have h2 : (fzList.map Fin.val)[i]'(by simpa using hi) =
          ([0, 1] ++ (List.range (r - 2)).map (fun k => 2 * r + 2 + k))[i]'(by rw [← hfz_map]; simpa using hi) := by
        congr 1
      rw [h2]
      cases i with
      | zero => simp
      | succ i' =>
        cases i' with
        | zero => simp
        | succ i'' =>
          have hgoal : ([0, 1] ++ (List.range (r - 2)).map (fun k => 2 * r + 2 + k))[i'' + 1 + 1]'(by rw [← hfz_map]; simpa using hi) =
              2 * r + 2 + i'' := by
            change ((List.range (r - 2)).map (fun k => 2 * r + 2 + k))[i'']'(by
              have := hfz_len; simp [hfz_len] at hi ⊢; omega) = 2 * r + 2 + i''
            simp
          rw [hgoal]
          have hne0 : i'' + 1 + 1 ≠ 0 := by omega
          have hne1 : i'' + 1 + 1 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceIte]
          omega
    change (fzList[a]).val < (fzList[b]).val
    rw [hget a ha, hget b hb]
    split_ifs <;> omega
  let s' : List (Fin (3 * r + 1)) := s.map Fin.castSuccEmb
  have hs'_len : s'.length = r := by simp [s', mem_chooseLists_length hs]
  have hs'_pw : List.Pairwise (· < ·) s' :=
    (pairwise_lt_of_mem_chooseLists_finRange hs).map Fin.castSuccEmb (fun _ _ h => h)
  have hs'_toFinset : s'.toFinset = s.toFinset.map Fin.castSuccEmb := by
    ext y; simp [s']
  have hcoord_le : ∀ k (h1 : k < fzList.length) (h2 : k < s'.length), fzList[k] ≤ s'[k] := by
    rcases (listCoordLe_iff _ _).1 hle with ⟨_, hall⟩
    intro k h1 h2
    have hk1 : k < ([0, 1] ++ (List.range (r - 2)).map (fun j => 2 * r + 2 + j)).length := by
      rw [← hfz_map]; simpa using h1
    have hk2 : k < (s.map Fin.val).length := by simpa [s'] using h2
    have h := hall k hk1 hk2
    have hL : ([0, 1] ++ (List.range (r - 2)).map (fun j => 2 * r + 2 + j))[k]'hk1 =
        (fzList[k]'h1).val := by
      have : (fzList.map Fin.val)[k]'(by simpa using h1) = (fzList[k]'h1).val := List.getElem_map _
      rw [← this]; simp [hfz_map]
    have hR : (s.map Fin.val)[k]'hk2 = (s'[k]'h2).val := by
      simp [s']
    rw [hL, hR] at h
    exact h
  have hfz_in_F : fzList.toFinset ∈ F :=
    mem_of_sorted_coord_le hSh fzList s' hfz_len hs'_len hfz_pw hs'_pw hcoord_le
      (hs'_toFinset.symm ▸ hsF)
  have hfz_disj_union : Disjoint fzList.toFinset (B' ∪ C') := by
    rw [Finset.disjoint_left]
    intro x hxf hxu
    have hbounds := (hunion x).1 hxu
    rw [List.mem_toFinset] at hxf
    have hx_val : x.val ∈ fzList.map Fin.val := List.mem_map_of_mem hxf
    rw [hfz_map] at hx_val
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_map,
      List.mem_range] at hx_val
    rcases hx_val with h0 | h1 | ⟨k, hk, hkv⟩ <;> omega
  exact hN ⟨fzList.toFinset, hfz_in_F, B', hBF, C', hCF,
    Finset.disjoint_of_subset_right Finset.subset_union_left hfz_disj_union,
    Finset.disjoint_of_subset_right Finset.subset_union_right hfz_disj_union,
    hdBC⟩

/-- Helper for forced-one branch generators: if `S ∈ F` is an `r`-subset of `Fin (3r + 1)` and `fo`
is a sorted `r`-list of indices in `[0, 3r)` whose elements satisfy `fo[k] ≤ S_sorted[k]`
(proved cleanly via `∀ m, (fo.filter (· < m)).length ≥ prefixCount S m`, i.e., `GaleLe`),
then every `s ∈ chooseLists (List.finRange (3r)) r` with `s ≤_coord fo` lies in `F`. -/
theorem mem_of_forcedOne_gale {r : ℕ}
    {F : Finset (Finset (Fin (3 * r + 1)))} (hSh : IsShifted F) (hU : IsUniform r F)
    {S : Finset (Fin (3 * r + 1))} (hSF : S ∈ F)
    {fo : List ℕ} (hfo_len : fo.length = r)
    (hpref : ∀ m : ℕ, prefixCount S m ≤ (fo.filter (fun x => decide (x < m))).length)
    {s : List (Fin (3 * r))} (hs : s ∈ chooseLists (List.finRange (3 * r)) r)
    (hle : listCoordLe (s.map Fin.val) fo = true) :
    s.toFinset.map Fin.castSuccEmb ∈ F := by
  have hdown := (isShifted_iff_gale_downward F).1 hSh
  let s' : Finset (Fin (3 * r + 1)) := s.toFinset.map Fin.castSuccEmb
  have hs_pw := pairwise_lt_of_mem_chooseLists_finRange hs
  have hs_len : s.length = r := mem_chooseLists_length hs
  have hs_nd : s.Nodup := hs_pw.imp (fun h => ne_of_lt h)
  have hs'_card : s'.card = r := by
    rw [Finset.card_map, List.toFinset_card_of_nodup hs_nd, hs_len]
  apply hdown s' S hSF
  rw [galeLe_iff_prefixCount]
  refine ⟨by rw [hs'_card, hU S hSF], fun m => ?_⟩
  apply le_trans (hpref m)
  rcases (listCoordLe_iff _ _).1 hle with ⟨_, hall⟩
  -- `(fo.filter (< m)).length ≤ prefixCount s' m` because `s[k].val ≤ fo[k]`!
  have hpc_s' : prefixCount s' m = ((s.map Fin.val).filter (fun x => decide (x < m))).length := by
    unfold prefixCount
    have hmap : s'.filter (fun y => y.val < m) =
        (s.filter (fun x => decide (x.val < m))).toFinset.map Fin.castSuccEmb := by
      ext y
      simp only [s', Finset.mem_filter, Finset.mem_map, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hxm⟩; exact ⟨x, ⟨hx, hxm⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxm⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hxm⟩
    rw [hmap, Finset.card_map, List.toFinset_card_of_nodup (hs_nd.filter _)]
    rw [List.filter_map, List.length_map]
    rfl
  rw [hpc_s']
  -- Pointwise comparison on lists of equal length `r`!
  have hfilt_le : ∀ (xs ys : List ℕ), xs.length = ys.length →
      (∀ k (h1 : k < xs.length) (h2 : k < ys.length), xs[k] ≤ ys[k]) →
      (ys.filter (fun x => decide (x < m))).length ≤ (xs.filter (fun x => decide (x < m))).length := by
    intro xs ys
    induction xs generalizing ys with
    | nil =>
      intro hlen _
      cases ys with
      | nil => simp
      | cons _ _ => simp at hlen
    | cons x xs ih =>
      intro hlen hle_xy
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        have hxle : x ≤ y := hle_xy 0 (by simp) (by simp)
        have htl := ih ys (by simpa using hlen) (fun k h1 h2 => hle_xy (k + 1) (by simpa using h1) (by simpa using h2))
        simp only [List.filter_cons]
        by_cases hy : y < m
        · have hx : x < m := by omega
          simp [hy, hx]; omega
        · by_cases hx : x < m <;> simp [hy, hx] <;> omega
  exact hfilt_le (s.map Fin.val) fo (by simp [hs_len, hfo_len]) hall

end ErdosMatching5.DualCertFast

