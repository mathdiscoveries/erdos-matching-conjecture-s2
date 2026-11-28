/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Erdős Matching Conjecture, `s = 2` (Erdős Problem #1020) — Challenge Statements

Standalone, Mathlib-only specification of all 14 main theorems and the two
unconditional diagonal bounds (`D(4) = 385` and `D(5) = 2,366`) proved in
`ErdosMatching5` (`Solution.lean`).

Every definition is a pure expression (zero `by` tactic blocks in any `def`).
-/

@[expose] public section

open scoped BigOperators

namespace ErdosMatching5

/-- `F` is an `r`-uniform hypergraph on `Fin n`. -/
def IsUniform (r : ℕ) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, A.card = r

/-- `F` contains three pairwise disjoint edges (`ν(F) ≥ 3`). -/
def HasThreeMatching {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C

/-- `F` has no three pairwise disjoint edges (`ν(F) ≤ 2`). -/
def NoThreeMatching {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ¬ HasThreeMatching F

/-- The complete `2`-star centred at `{0, 1}`: all `r`-subsets of `Fin n` meeting `{0, 1}`. -/
def starTwoFamily (n r : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun A => ∃ x ∈ A, x.val < 2)

/-- Frankl's family `A_l(n, r)`: all `r`-subsets of `Fin n` with at least `l` vertices in
`{0, …, 3l - 2}`. -/
def franklA (n r l : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).filter
    (fun A => l ≤ (A.filter (fun x => x.val < 3 * l - 1)).card)

/-- Replacing vertex `j` by `i` when `j ∈ A` and `i ∉ A`. -/
def shiftSet {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A

/-- Single-edge `(i, j)`-shift keeping `A` if `shiftSet i j A` is already in `F`. -/
def shiftMember {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Finset (Fin n) :=
  if shiftSet i j A ∈ F then A else shiftSet i j A

/-- Frankl `(i, j)`-compression of a hypergraph `F`. -/
def shift {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.image (shiftMember i j F)

/-- `F` is left-shifted (invariant under every `(i, j)`-shift with `i < j`). -/
def IsShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ i j : Fin n, i.val < j.val → shift i j F = F

/-- Diagonal Erdős Matching Conjecture `D(r)` on `3r + 1` vertices for `s = 2`. -/
def DiagHolds (r : ℕ) : Prop :=
  ∀ F : Finset (Finset (Fin (3 * r + 1))),
    IsUniform r F → NoThreeMatching F →
    F.card ≤ Nat.choose (3 * r + 1) r - Nat.choose (3 * r - 1) r

/-- Prefix count `c_E(m) = |{x ∈ E : x < m}|`. -/
def prefixCount {n : ℕ} (E : Finset (Fin n)) (m : ℕ) : ℕ :=
  (E.filter (fun x => x.val < m)).card

/-- `F` contains two disjoint edges avoiding `{0, …, j - 1}`. -/
def HasDisjointAvoiders {n : ℕ} (j : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∃ B ∈ F, ∃ C ∈ F, Disjoint B C ∧ (∀ x ∈ B, j ≤ x.val) ∧ (∀ x ∈ C, j ≤ x.val)

instance decidableHasDisjointAvoiders {n : ℕ} (j : ℕ) (F : Finset (Finset (Fin n))) :
    Decidable (HasDisjointAvoiders j F) :=
  inferInstanceAs (Decidable (∃ B ∈ F, ∃ C ∈ F, Disjoint B C ∧ (∀ x ∈ B, j ≤ x.val) ∧ (∀ x ∈ C, j ≤ x.val)))

/-- Largest `j < r` with two disjoint `[j]`-avoiders in `F`, or `-1` if none exists. -/
def jInvariant {n : ℕ} (r : ℕ) (F : Finset (Finset (Fin n))) : ℤ :=
  let S := (Finset.range r).filter (fun j => HasDisjointAvoiders j F)
  if hS : S.Nonempty then ((S.max' hS : ℕ) : ℤ) else -1

/-- First part `M_1` of the shifted counterexample family `H_{r, j}`. -/
def hybridM1Down (r j : ℕ) : Finset (Finset (Fin (3 * r + 1))) :=
  ((Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r).filter
    (fun E => j ≤ prefixCount E (3 * j - 1) ∧ j + 1 ≤ prefixCount E (r + 2 * j + 1))

/-- Second part `M_2` of the shifted counterexample family `H_{r, j}`. -/
def hybridM2Down (r j : ℕ) : Finset (Finset (Fin (3 * r + 1))) :=
  ((Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r).filter
    (fun E => r ≤ prefixCount E (r + 2 * j + 1))

/-- The shifted 2-generator counterexample family `H_{r, j} = M_1 ∪ M_2`. -/
def hybridH (r j : ℕ) : Finset (Finset (Fin (3 * r + 1))) :=
  hybridM1Down r j ∪ hybridM2Down r j

/-- The complete `2`-star centred at `{p, q}`. -/
def starTwoOn (n r : ℕ) (p q : Fin n) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun E => p ∈ E ∨ q ∈ E)

/-- `F` is a complete `2`-star on some pair of distinct vertices `p ≠ q`. -/
def IsStarTwo (n r : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∃ p q : Fin n, p ≠ q ∧ F = starTwoOn n r p q

/-- Exact Hilton–Milner family `H^(r)(n, 2; p, q, E₀)`. -/
def hiltonMilnerTwo (n r : ℕ) (p q : Fin n) (E₀ : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).filter
    (fun E => p ∈ E ∨ (q ∈ E ∧ ¬ Disjoint E E₀) ∨ E = E₀)

/-- Raney zero family `Z_r`: `r`-subsets `E` of `Fin (3r + 1)` with `3 * c_E(m) ≤ m` for all `m`. -/
def raneyZeroFamily (r : ℕ) : Finset (Finset (Fin (3 * r + 1))) :=
  ((Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r).filter
    (fun E => ∀ m : Fin (3 * r + 2), 3 * prefixCount E m.val ≤ m.val)

/-- Raney–star rational weight `ŷ_E`. -/
def raneyStarWeight (r : ℕ) (E : Finset (Fin (3 * r + 1))) : ℚ :=
  if (⟨0, Nat.zero_lt_succ (3 * r)⟩ : Fin (3 * r + 1)) ∈ E then 1
  else if E ∈ raneyZeroFamily r then 0
  else (1 : ℚ) / 2

/-- Unfiltered linear-ramp rational weight on `Fin (3r + 1)`. -/
def rawLinearRamp (r : ℕ) (E : Finset (Fin (3 * r + 1))) : ℚ :=
  if prefixCount E (2 * r + 2) ≤ 2 then 0
  else ((prefixCount E (2 * r + 2) - 2 : ℕ) : ℚ) / (r - 2 : ℚ)

/-- Raney-filtered linear-ramp rational weight `y*_E`. -/
def linearRampWeight (r : ℕ) (E : Finset (Fin (3 * r + 1))) : ℚ :=
  if E ∈ raneyZeroFamily r then 0 else rawLinearRamp r E

/-! ## Unconditional diagonal bounds and main theorems -/

namespace Diag4Cert

/-- Unconditional `D(4) = 385` in pure-kernel Lean 4 (`Diag4Cert`). -/
theorem diagHolds_4_unconditional : DiagHolds 4 := by
  sorry

end Diag4Cert

namespace UnconditionalR5

/-- Unconditional `D(5) = 2,366` in pure-kernel Lean 4 (`UnconditionalR5`). -/
theorem diagHolds_5_unconditional : DiagHolds 5 := by
  sorry

/-- Theorem 1 (`thm:r5-all-n`): unconditional `r = 5` Erdős Matching Conjecture (`s = 2`) for all `n ≥ 14`. -/
theorem erdos_1020_r5_s2_all_n_unconditional {n : ℕ} (hn : 14 ≤ n) :
    (∀ F : Finset (Finset (Fin n)), IsUniform 5 F → NoThreeMatching F →
      F.card ≤ max 2002 (Nat.choose n 5 - Nat.choose (n - 2) 5)) ∧
    (∃ F : Finset (Finset (Fin n)), IsUniform 5 F ∧ NoThreeMatching F ∧
      F.card = max 2002 (Nat.choose n 5 - Nat.choose (n - 2) 5)) := by
  sorry

/-- Theorem 2 (`thm:uniq-r5`): unconditional unshifted `2`-star uniqueness for `r = 5` and all `n ≥ 16`. -/
theorem uniqueness_unshifted_starTwo_ge_16_5_unconditional {n : ℕ} (hn : 16 ≤ n)
    (F : Finset (Finset (Fin n))) (hU : IsUniform 5 F) (hN : NoThreeMatching F) :
    F.card = Nat.choose n 5 - Nat.choose (n - 2) 5 ↔ IsStarTwo n 5 F := by
  sorry

/-- Theorem 4 (`thm:small-r`): unconditional Erdős Matching Conjecture (`s = 2`) for all `1 ≤ r ≤ 5` and `n ≥ 3r - 1`. -/
theorem erdos_1020_s2_r_le_5_all_n_unconditional {r n : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (hn : 3 * r - 1 ≤ n)
    (F : Finset (Finset (Fin n))) (hU : IsUniform r F) (hN : NoThreeMatching F) :
    F.card ≤ max (Nat.choose (3 * r - 1) r) (Nat.choose n r - Nat.choose (n - 2) r) := by
  sorry

end UnconditionalR5

/-- Theorem 3 (`thm:r5-n15`): exact `m(15, 5, 2) = 2,002`. -/
theorem erdos_1020_r5_s2_n15 :
    (∀ F : Finset (Finset (Fin 15)), IsUniform 5 F → NoThreeMatching F → F.card ≤ 2002) ∧
    (∃ F : Finset (Finset (Fin 15)), IsUniform 5 F ∧ NoThreeMatching F ∧ F.card = 2002) := by
  sorry

/-- Theorem 5 (`thm:uniq-r2`): unshifted `2`-star uniqueness for `r = 2` and `n ≥ 7`. -/
theorem uniqueness_unshifted_starTwo_ge_7_2 {n : ℕ} (hn : 7 ≤ n)
    (F : Finset (Finset (Fin n))) (hU : IsUniform 2 F) (hN : NoThreeMatching F) :
    F.card = Nat.choose n 2 - Nat.choose (n - 2) 2 ↔ IsStarTwo n 2 F := by
  sorry

/-- Theorem 6 (`thm:uniq-r3`): unshifted `2`-star uniqueness for `r = 3` and `n ≥ 10`. -/
theorem uniqueness_unshifted_starTwo_ge_10_3 {n : ℕ} (hn : 10 ≤ n)
    (F : Finset (Finset (Fin n))) (hU : IsUniform 3 F) (hN : NoThreeMatching F) :
    F.card = Nat.choose n 3 - Nat.choose (n - 2) 3 ↔ IsStarTwo n 3 F := by
  sorry

/-- Theorem 7 (`thm:katona`): unshifted Katona-cycle bound on `[3r + 1]` for `r ≥ 2`. -/
theorem theorem_K_unshifted {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (hU : IsUniform r F) (hN : NoThreeMatching F)
    (p q : Fin (3 * r + 1)) (hpq : p ≠ q)
    (hpwi : ∀ E₁ ∈ F, ∀ E₂ ∈ F, p ∉ E₁ → q ∉ E₁ → p ∉ E₂ → q ∉ E₂ → ¬ Disjoint E₁ E₂) :
    F.card ≤ (starTwoFamily (3 * r + 1) r).card := by
  sorry

/-- Theorem 8 (`thm:hm-gap`): unshifted Hilton–Milner gap on `[3r + 1]` for `r ≥ 2`. -/
theorem as6_hilton_milner_gap {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (hU : IsUniform r F) (hN : NoThreeMatching F)
    (p q : Fin (3 * r + 1)) (hpq : p ≠ q)
    (havoid : (F.filter (fun E => p ∉ E ∧ q ∉ E)).Nonempty) :
    F.card + Nat.choose (2 * r - 1) (r - 1) ≤
      (starTwoFamily (3 * r + 1) r).card + (F.filter (fun E => p ∉ E ∧ q ∉ E)).card := by
  sorry

/-- Theorem 9 (`thm:hm-sep`): Hilton–Milner separation `|H_{r, 1}| < |H^(r)(3r + 1, 2)|` for `r ≥ 4`. -/
theorem hiltonMilnerTwo_diag_gt_hybridH1 {r : ℕ} (hr : 4 ≤ r)
    {p q : Fin (3 * r + 1)} (hpq : p ≠ q) {E₀ : Finset (Fin (3 * r + 1))}
    (hE₀ : E₀.card = r) (hp : p ∉ E₀) (hq : q ∉ E₀) :
    (hybridH r 1).card < (hiltonMilnerTwo (3 * r + 1) r p q E₀).card := by
  sorry

/-- Theorem 10 (`thm:refute-j2`): refutation of Conjecture H at `j = 2` for all `r ≥ 8`. -/
theorem refutation_conjecture_H_ge_8 {r : ℕ} (hr : 8 ≤ r) :
    IsShifted (hybridH r 2) ∧
    IsUniform r (hybridH r 2) ∧
    NoThreeMatching (hybridH r 2) ∧
    jInvariant r (hybridH r 2) = 2 ∧
    (franklA (3 * r + 1) r 3).card < (hybridH r 2).card ∧
    (hybridH r 2).card < (franklA (3 * r + 1) r 2).card ∧
    (hybridH r 2).card < (starTwoFamily (3 * r + 1) r).card := by
  sorry

/-- Theorem 11 (`thm:refute-j1`): refutation of Conjecture H at `j = 1` for all `r ≥ 6`. -/
theorem refutation_conjecture_H_j1_ge_6 {r : ℕ} (hr : 6 ≤ r) :
    IsShifted (hybridH r 1) ∧
    IsUniform r (hybridH r 1) ∧
    NoThreeMatching (hybridH r 1) ∧
    jInvariant r (hybridH r 1) = 1 ∧
    (franklA (3 * r + 1) r 2).card < (hybridH r 1).card ∧
    (hybridH r 1).card < (starTwoFamily (3 * r + 1) r).card := by
  sorry

/-- Theorem 12 (`thm:slice`): shifted slice bound `|F| < |A_1|` when `J_r ≥ r - 2` (`r ≥ 5`). -/
theorem as6_j_ge_r_sub_2_lt_starTwo {r : ℕ} (hr : 5 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1))))
    (hSh : IsShifted F) (hU : IsUniform r F) (hN : NoThreeMatching F)
    (hJ : HasDisjointAvoiders (r - 2) F) :
    F.card < (starTwoFamily (3 * r + 1) r).card := by
  sorry

/-- Theorem 13 (`thm:lp-kr`): Raney–star LP barrier total exceeds `|A_1|` for all `r ≥ 4`. -/
theorem raneyStarWeight_gt_starTwo {r : ℕ} (hr : 4 ≤ r) :
    ((starTwoFamily (3 * r + 1) r).card : ℚ) <
      ∑ E ∈ (Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r, raneyStarWeight r E := by
  sorry

/-- Theorem 14 (`thm:lp-ramp`): linear-ramp LP barrier total exceeds `|A_1|` for all `r ≥ 7`. -/
theorem linearRampWeight_gt_starTwo {r : ℕ} (hr : 7 ≤ r) :
    ((starTwoFamily (3 * r + 1) r).card : ℚ) <
      ∑ E ∈ (Finset.univ : Finset (Fin (3 * r + 1))).powersetCard r, linearRampWeight r E := by
  sorry

end ErdosMatching5
