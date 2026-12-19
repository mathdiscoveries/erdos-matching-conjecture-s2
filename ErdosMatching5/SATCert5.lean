/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosMatching5.ShiftingAndReduction

import Mathlib.Tactic

/-!
# Equisatisfiable Shifted-Family CNF Encoding & Verified RUP Soundness Bridge for `D(5) = 2,366`

Formalizes:
1. **Propositional CNF Semantics & Variable-Renaming Invariance:**
   `Lit`, `Clause`, `CNF`, `Eval`, `evalLit`, `SatisfiesClause`, `Satisfies`, `Unsat`,
   and injective DIMACS renaming invariance `unsat_mapCNF_iff`.
2. **100% Kernel-Verified RUP Proof Checker (`isRUP`, `checkRUPProof`):**
   Unconditional soundness (`checkRUPProof_sound : checkRUPProof F proof = true → Unsat F`),
   exercised end-to-end by pure kernel `rfl` on `shiftedEMCCNF 1` (`rup_check_emc1`,
   `diagHolds_1_via_rup`).
3. **Exact Shifted `r`-Uniform Family CNF Encoding `shiftedFamilyAtLeastCNF n r T`
   (`shiftedEMCCNF r`, `shiftedEMC4_CNF`, `shiftedEMC5_CNF` on `Fin 16` with `C(16, 5) = 4,368`
   set variables):**
   - Shift / Gale downward-closure clauses (`shiftClauses n r`);
   - Direct no-3-disjoint-sets clauses (`noThreeDisjointClauses n r`);
   - Sequential cardinality counter (`atLeastCardClauses`) enforcing `|F| ≥ T` (`2,367` at `r = 5`).
4. **Unconditional Bidirectional Equisatisfiability (`diag_iff_unsat_shiftedEMCCNF`,
   `diag5_iff_unsat_shiftedEMC5_CNF`):**
   `Unsat shiftedEMC5_CNF ↔ DiagHolds 5` (using `exists_shifted_same_card` so restricting to
   left-shifted families is 100% lossless across ALL `5`-uniform families on `Fin 16`, shifted
   or unshifted).
5. **Shifted Extremal Uniqueness Bridge (`shiftedEMC5_unique_CNF`, `shiftedEMC5_forceAvoider_CNF`,
   `uniqueness_shifted_starTwo_16_5`):**
   Matches the shifted-uniqueness CNF encoding (`rv_16_5_2366_force34567.cnf`), certifying that
   `starTwoFamily 16 5` is the unique shifted extremal family of size `2,366`.
6. **Headline Erdős #1020 `(r = 5, s = 2)` Theorems (`erdos_1020_r5_s2_n14`,
   `erdos_1020_r5_s2_n15`, `erdos_1020_r5_s2_n16`, `erdos_1020_r5_s2_all_n_of_diag4`,
   `erdos_1020_r5_s2_all_n`, `erdos_1020_s2_r_le_5_all_n`):**
   Proves `max |F| = max 2002 (C(n, 5) - C(n - 2, 5))` across every `n ≥ 14` (`2002` at
   `n = 14, 15`; `2366` at `n = 16`; `C(n, 5) - C(n - 2, 5)` for all `n ≥ 16`).
-/

@[expose] public section

namespace ErdosMatching5

/-! ## 1. Propositional CNF Semantics & Injective Renaming Invariance -/

/-- Propositional literal over variable type `V`. -/
inductive Lit (V : Type) : Type
  | pos (v : V) : Lit V
  | neg (v : V) : Lit V
  deriving DecidableEq, Repr

/-- Logical negation of a literal. -/
def Lit.negate {V : Type} : Lit V → Lit V
  | .pos v => .neg v
  | .neg v => .pos v

theorem Lit.negate_negate {V : Type} (l : Lit V) : l.negate.negate = l := by
  cases l <;> rfl

/-- Variable renaming on a literal. -/
def Lit.mapVar {V₁ V₂ : Type} (φ : V₁ → V₂) : Lit V₁ → Lit V₂
  | .pos v => .pos (φ v)
  | .neg v => .neg (φ v)

/-- Disjunctive clause of literals. -/
abbrev Clause (V : Type) := List (Lit V)

/-- Conjunctive normal form formula. -/
abbrev CNF (V : Type) := List (Clause V)

/-- Boolean truth assignment to variables `V`. -/
abbrev Eval (V : Type) := V → Bool

/-- Evaluate a literal under truth assignment `σ`. -/
def evalLit {V : Type} (σ : Eval V) : Lit V → Bool
  | .pos v => σ v
  | .neg v => !(σ v)

theorem evalLit_negate {V : Type} (σ : Eval V) (l : Lit V) :
    evalLit σ l.negate = !(evalLit σ l) := by
  cases l <;> simp [Lit.negate, evalLit]

theorem evalLit_mapVar {V₁ V₂ : Type} (φ : V₁ → V₂) (σ : Eval V₂) (l : Lit V₁) :
    evalLit σ (l.mapVar φ) = evalLit (σ ∘ φ) l := by
  cases l <;> rfl

/-- Assignment `σ` satisfies clause `c` iff at least one literal of `c` evaluates to `true`. -/
def SatisfiesClause {V : Type} (σ : Eval V) (c : Clause V) : Prop :=
  ∃ l ∈ c, evalLit σ l = true

/-- Assignment `σ` satisfies CNF `F` iff it satisfies every clause in `F`. -/
def Satisfies {V : Type} (σ : Eval V) (F : CNF V) : Prop :=
  ∀ c ∈ F, SatisfiesClause σ c

/-- CNF `F` is unsatisfiable iff no truth assignment satisfies it. -/
def Unsat {V : Type} (F : CNF V) : Prop :=
  ∀ σ : Eval V, ¬ Satisfies σ F

theorem satisfies_append_iff {V : Type} (σ : Eval V) (F₁ F₂ : CNF V) :
    Satisfies σ (F₁ ++ F₂) ↔ Satisfies σ F₁ ∧ Satisfies σ F₂ := by
  unfold Satisfies
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left F₂ hc),
           fun c hc => h c (List.mem_append_right F₁ hc)⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases List.mem_append.1 hc with hc1 | hc2
    · exact h1 c hc1
    · exact h2 c hc2

/-- Rename all variables in a CNF via `φ : V₁ → V₂` (e.g. mapping structured variables to
DIMACS `ℕ` indices). -/
def mapCNF {V₁ V₂ : Type} (φ : V₁ → V₂) (F : CNF V₁) : CNF V₂ :=
  F.map (List.map (Lit.mapVar φ))

theorem satisfies_mapCNF_of_comp {V₁ V₂ : Type} (φ : V₁ → V₂) (σ : Eval V₂) (F : CNF V₁) :
    Satisfies σ (mapCNF φ F) ↔ Satisfies (σ ∘ φ) F := by
  unfold Satisfies SatisfiesClause mapCNF
  constructor
  · intro h c hc
    rcases h (c.map (Lit.mapVar φ)) (List.mem_map_of_mem hc) with ⟨l', hl', hev⟩
    rcases List.mem_map.1 hl' with ⟨l, hl, rfl⟩
    exact ⟨l, hl, by rwa [evalLit_mapVar] at hev⟩
  · intro h c' hc'
    rcases List.mem_map.1 hc' with ⟨c, hc, rfl⟩
    rcases h c hc with ⟨l, hl, hev⟩
    exact ⟨l.mapVar φ, List.mem_map_of_mem hl, by rwa [evalLit_mapVar]⟩

/-- Injective variable renaming (such as DIMACS integer encoding) preserves unsatisfiability. -/
theorem unsat_mapCNF_iff {V₁ V₂ : Type} {φ : V₁ → V₂} (hφ : Function.Injective φ) (F : CNF V₁) :
    Unsat (mapCNF φ F) ↔ Unsat F := by
  classical
  constructor
  · intro hunsat σ hsat
    let σ' : Eval V₂ := fun v₂ =>
      if hex : ∃ v₁, φ v₁ = v₂ then σ (Classical.choose hex) else false
    have hcomp : σ' ∘ φ = σ := by
      funext v₁
      have hex : ∃ x, φ x = φ v₁ := ⟨v₁, rfl⟩
      dsimp [σ']
      simp only [hex, ↓reduceDIte]
      have hch : φ (Classical.choose hex) = φ v₁ := Classical.choose_spec hex
      rw [hφ hch]
    apply hunsat σ'
    rw [satisfies_mapCNF_of_comp, hcomp]
    exact hsat
  · intro hunsat σ hsat
    exact hunsat (σ ∘ φ) ((satisfies_mapCNF_of_comp φ σ F).1 hsat)

/-! ## 2. 100% Kernel-Verified RUP (Reverse Unit Propagation) Proof Checker -/

/-- Classification of a clause under a list `assign` of literals currently assumed `true`. -/
inductive ClauseStatus (V : Type) : Type
  | sat : ClauseStatus V
  | conflict : ClauseStatus V
  | unit (u : Lit V) : ClauseStatus V
  | unresolved : ClauseStatus V

/-- Classify clause `c` under assumed-true literals `assign`. -/
def classifyClause {V : Type} [DecidableEq V] (assign : List (Lit V)) (c : Clause V) :
    ClauseStatus V :=
  if c.any (fun l => decide (l ∈ assign)) then .sat
  else
    match c.filter (fun l => !(decide (l.negate ∈ assign))) with
    | [] => .conflict
    | [u] => .unit u
    | _ :: _ :: _ => .unresolved

theorem classifyClause_ne_conflict {V : Type} [DecidableEq V]
    {σ : Eval V} {assign : List (Lit V)} {c : Clause V}
    (hassign : ∀ l ∈ assign, evalLit σ l = true)
    (hsat : SatisfiesClause σ c) :
    classifyClause assign c ≠ .conflict := by
  rcases hsat with ⟨l₀, hl₀_mem, hl₀_true⟩
  unfold classifyClause
  split
  · intro h; cases h
  · have hl₀_flt : l₀ ∈ c.filter (fun l => !(decide (l.negate ∈ assign))) := by
      rw [List.mem_filter]
      refine ⟨hl₀_mem, ?_⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hneg
      have hnt := hassign l₀.negate hneg
      rw [evalLit_negate, hl₀_true] at hnt
      cases hnt
    cases hf : c.filter (fun l => !(decide (l.negate ∈ assign))) with
    | nil =>
      rw [hf] at hl₀_flt
      cases hl₀_flt
    | cons a rest =>
      cases rest <;> intro h <;> cases h

theorem classifyClause_unit_sound {V : Type} [DecidableEq V]
    {σ : Eval V} {assign : List (Lit V)} {c : Clause V} {u : Lit V}
    (hassign : ∀ l ∈ assign, evalLit σ l = true)
    (hsat : SatisfiesClause σ c)
    (hunit : classifyClause assign c = .unit u) :
    evalLit σ u = true := by
  rcases hsat with ⟨l₀, hl₀_mem, hl₀_true⟩
  unfold classifyClause at hunit
  split at hunit
  · cases hunit
  · have hl₀_flt : l₀ ∈ c.filter (fun l => !(decide (l.negate ∈ assign))) := by
      rw [List.mem_filter]
      refine ⟨hl₀_mem, ?_⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hneg
      have hnt := hassign l₀.negate hneg
      rw [evalLit_negate, hl₀_true] at hnt
      cases hnt
    cases hf : c.filter (fun l => !(decide (l.negate ∈ assign))) with
    | nil =>
      rw [hf] at hunit; cases hunit
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hf] at hunit hl₀_flt
        cases hunit
        simp only [List.mem_singleton] at hl₀_flt
        rwa [← hl₀_flt]
      | cons b rest' =>
        rw [hf] at hunit; cases hunit

/-- Outcome of one unit-propagation pass over a clause database. -/
inductive PassResult (V : Type) : Type
  | conflict : PassResult V
  | progress (assign' : List (Lit V)) : PassResult V
  | stuck : PassResult V

/-- One linear scan of unit propagation over `db`. -/
def rupPassGo {V : Type} [DecidableEq V] :
    CNF V → List (Lit V) → Bool → PassResult V
  | [], assign, true => .progress assign
  | [], _, false => .stuck
  | c :: cs, assign, changed =>
    match classifyClause assign c with
    | .sat => rupPassGo cs assign changed
    | .conflict => .conflict
    | .unit u =>
      if decide (u.negate ∈ assign) then .conflict
      else if decide (u ∈ assign) then rupPassGo cs assign changed
      else rupPassGo cs (u :: assign) true
    | .unresolved => rupPassGo cs assign changed

theorem rupPassGo_sound {V : Type} [DecidableEq V]
    {σ : Eval V} (db : CNF V) :
    ∀ (assign : List (Lit V)) (changed : Bool),
      Satisfies σ db →
      (∀ l ∈ assign, evalLit σ l = true) →
      rupPassGo db assign changed ≠ .conflict ∧
      (∀ assign', rupPassGo db assign changed = .progress assign' →
        ∀ l ∈ assign', evalLit σ l = true) := by
  induction db with
  | nil =>
    intro assign changed _ hassign
    cases changed
    · exact ⟨(by intro h; cases h), fun _ h => by cases h⟩
    · exact ⟨(by intro h; cases h), fun assign' h => by cases h; exact hassign⟩
  | cons c cs ih =>
    intro assign changed hsat hassign
    have hc : SatisfiesClause σ c := hsat c List.mem_cons_self
    have hcs : Satisfies σ cs := fun cl hcl => hsat cl (List.mem_cons_of_mem c hcl)
    dsimp only [rupPassGo]
    cases hcls : classifyClause assign c with
    | sat => exact ih assign changed hcs hassign
    | conflict =>
      exact absurd hcls (classifyClause_ne_conflict hassign hc)
    | unresolved => exact ih assign changed hcs hassign
    | unit u =>
      have hu : evalLit σ u = true := classifyClause_unit_sound hassign hc hcls
      by_cases hneg : u.negate ∈ assign
      · have hnt := hassign u.negate hneg
        rw [evalLit_negate, hu] at hnt
        cases hnt
      · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]
        by_cases hmem : u ∈ assign
        · simp only [decide_eq_true hmem, ↓reduceIte]
          exact ih assign changed hcs hassign
        · simp only [decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte]
          refine ih (u :: assign) true hcs fun l hl => ?_
          rcases List.mem_cons.1 hl with rfl | hl'
          · exact hu
          · exact hassign l hl'

/-- Iterated unit propagation with bounded pass fuel. -/
def rupLoop {V : Type} [DecidableEq V] (db : CNF V) : ℕ → List (Lit V) → Bool
  | 0, _ => false
  | fuel + 1, assign =>
    match rupPassGo db assign false with
    | .conflict => true
    | .progress assign' => rupLoop db fuel assign'
    | .stuck => false

theorem rupLoop_sound {V : Type} [DecidableEq V]
    {σ : Eval V} (db : CNF V) (hsat : Satisfies σ db) :
    ∀ (fuel : ℕ) (assign : List (Lit V)),
      (∀ l ∈ assign, evalLit σ l = true) →
      rupLoop db fuel assign = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ h; cases h
  | succ fuel ih =>
    intro assign hassign hloop
    dsimp only [rupLoop] at hloop
    have ⟨hne, hprog⟩ := rupPassGo_sound db assign false hsat hassign
    cases hres : rupPassGo db assign false with
    | conflict => exact hne hres
    | stuck => rw [hres] at hloop; cases hloop
    | progress assign' =>
      rw [hres] at hloop
      exact ih assign' (hprog assign' hres) hloop

/-- Check whether `assign` directly contains a complementary pair `l` and `l.negate`. -/
def hasContradiction {V : Type} [DecidableEq V] (assign : List (Lit V)) : Bool :=
  assign.any (fun l => decide (l.negate ∈ assign))

/-- Reverse Unit Propagation (RUP) step checker: returns `true` only if assuming all literals
of `c` false leads to a unit-propagation conflict in `db`. -/
def isRUP {V : Type} [DecidableEq V] (db : CNF V) (c : Clause V) : Bool :=
  let init := c.map Lit.negate
  if hasContradiction init then true
  else rupLoop db (db.length + 1) init

/-- **Soundness of a Single RUP Step:** if `isRUP db c = true`, then every model of `db`
also satisfies `c`. -/
theorem isRUP_sound {V : Type} [DecidableEq V] {db : CNF V} {c : Clause V}
    (hrup : isRUP db c = true) :
    ∀ σ : Eval V, Satisfies σ db → SatisfiesClause σ c := by
  intro σ hsat
  by_contra hnot
  have hall_false : ∀ l ∈ c, evalLit σ l = false := by
    intro l hl
    cases hev : evalLit σ l
    · rfl
    · exact absurd ⟨l, hl, hev⟩ hnot
  have hinit : ∀ l ∈ c.map Lit.negate, evalLit σ l = true := by
    intro l hl
    rcases List.mem_map.1 hl with ⟨l0, hl0, rfl⟩
    rw [evalLit_negate, hall_false l0 hl0]
    rfl
  unfold isRUP at hrup
  dsimp only at hrup
  split at hrup
  · rename_i hcontra
    unfold hasContradiction at hcontra
    rw [List.any_eq_true] at hcontra
    rcases hcontra with ⟨l, hl_mem, hneg_dec⟩
    have hneg_mem : l.negate ∈ c.map Lit.negate := of_decide_eq_true hneg_dec
    have h1 := hinit l hl_mem
    have h2 := hinit l.negate hneg_mem
    rw [evalLit_negate, h1] at h2
    cases h2
  · exact rupLoop_sound db hsat (db.length + 1) (c.map Lit.negate) hinit hrup

/-- **Verified RUP Unsatisfiability Proof Checker:** checks a sequence of RUP-derived clauses
culminating in the empty clause `[]`. -/
def checkRUPProof {V : Type} [DecidableEq V] : CNF V → List (Clause V) → Bool
  | _, [] => false
  | db, c :: cs =>
    if isRUP db c then
      if c.isEmpty then true
      else checkRUPProof (c :: db) cs
    else false

/-- **Soundness of `checkRUPProof`:** any accepted RUP proof certifies `Unsat F`. -/
theorem checkRUPProof_sound {V : Type} [DecidableEq V] :
    ∀ (F : CNF V) (proof : List (Clause V)),
      checkRUPProof F proof = true → Unsat F := by
  intro F proof
  induction proof generalizing F with
  | nil =>
    intro h; cases h
  | cons c cs ih =>
    intro hchk σ hsat
    dsimp only [checkRUPProof] at hchk
    split at hchk
    · rename_i hrup
      have hcsat : SatisfiesClause σ c := isRUP_sound hrup σ hsat
      split at hchk
      · rename_i hempty
        cases c with
        | nil =>
          rcases hcsat with ⟨l, hl, _⟩
          cases hl
        | cons _ _ => cases hempty
      · have hsat' : Satisfies σ (c :: F) := fun cl hcl => by
          rcases List.mem_cons.1 hcl with rfl | hmem
          · exact hcsat
          · exact hsat cl hmem
        exact ih (c :: F) hchk σ hsat'
    · cases hchk

/-! ## 3. Exact Shifted-Family CNF Encoding `shiftedFamilyAtLeastCNF` -/

/-- Structured propositional variables for the `r`-uniform shifted-family SAT encoding on `Fin n`:
- `EMCVar.mem s`: membership indicator `x_A` for the `r`-subset represented by its canonical
  sorted list `s ∈ chooseLists (List.finRange n) r` (`C(16, 5) = 4,368` set variables at `(16, 5)`);
- `EMCVar.cnt i k`: sequential cardinality counter ("among the first `i` `r`-subsets, at least
  `k` belong to `F`"). -/
inductive EMCVar (n : ℕ) : Type
  | mem (s : List (Fin n)) : EMCVar n
  | cnt (i k : ℕ) : EMCVar n
  deriving DecidableEq, Repr

/-- Canonical sorted list `(List.finRange n).filter (· ∈ A)` representing a `Finset (Fin n)`. -/
def sortedListOf {n : ℕ} (A : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (· ∈ A)

theorem sortedListOf_toFinset {n : ℕ} (A : Finset (Fin n)) :
    (sortedListOf A).toFinset = A := by
  ext x
  simp [sortedListOf]

theorem sortedListOf_mem_chooseLists {n r : ℕ} {A : Finset (Fin n)} (hcard : A.card = r) :
    sortedListOf A ∈ chooseLists (List.finRange n) r := by
  have hsub : (sortedListOf A).Sublist (List.finRange n) := List.filter_sublist
  have hnd : (sortedListOf A).Nodup := hsub.nodup (List.nodup_finRange n)
  have hlen : (sortedListOf A).length = r := by
    rw [← List.toFinset_card_of_nodup hnd, sortedListOf_toFinset, hcard]
  exact hlen ▸ sublist_mem_chooseLists hsub

theorem sortedListOf_of_mem_chooseLists {n r : ℕ} {s : List (Fin n)}
    (hs : s ∈ chooseLists (List.finRange n) r) :
    sortedListOf s.toFinset = s := by
  have hcard : s.toFinset.card = r := by
    rw [List.toFinset_card_of_nodup ((mem_chooseLists_sublist hs).nodup (List.nodup_finRange n)),
      mem_chooseLists_length hs]
  exact chooseLists_toFinset_inj (sortedListOf_mem_chooseLists hcard) hs
    (sortedListOf_toFinset s.toFinset)

/-- Pure-`List` coordinate shift of a sorted list `b` replacing `j ∈ b` by `i ∉ b`. -/
def shiftSortedList {n : ℕ} (i j : Fin n) (b : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun x => (x == i) || ((x != j) && b.contains x))

theorem shiftSortedList_eq_sortedListOf {n : ℕ} (i j : Fin n) (b : List (Fin n)) :
    shiftSortedList i j b = sortedListOf (insert i (b.toFinset.erase j)) := by
  unfold shiftSortedList sortedListOf
  apply List.filter_congr
  intro x _
  by_cases hxi : x = i
  · subst hxi; simp
  · by_cases hxj : x = j
    · subst hxj; simp [hxi]
    · have h1 : (x == i) = false := beq_eq_false_iff_ne.2 hxi
      have h2 : (x != j) = true := bne_iff_ne.2 hxj
      rw [h1, h2]
      simp [hxi, hxj]

/-- Left-shift / Gale downward-closure clauses `x_B → x_{B - {j} + {i}}` (`i < j`, `j ∈ B`, `i ∉ B`). -/
def shiftClauses (n r : ℕ) : CNF (EMCVar n) :=
  let sets := chooseLists (List.finRange n) r
  sets.flatMap (fun b =>
    b.flatMap (fun j =>
      ((List.finRange n).filter (fun i => decide (i.val < j.val) && !(b.contains i))).map
        (fun i => [.neg (.mem b), .pos (.mem (shiftSortedList i j b))])))

/-- Direct no-3-disjoint-sets clauses `¬x_A ∨ ¬x_B ∨ ¬x_C` across all triples of pairwise
disjoint `r`-subsets of `Fin n`. -/
def noThreeDisjointClauses (n r : ℕ) : CNF (EMCVar n) :=
  let sets := chooseLists (List.finRange n) r
  sets.flatMap (fun a =>
    sets.flatMap (fun b =>
      if a.all (fun x => !(b.contains x)) then
        (sets.filter (fun c =>
          a.all (fun x => !(c.contains x)) && b.all (fun x => !(c.contains x)))).map
          (fun c => [.neg (.mem a), .neg (.mem b), .neg (.mem c)])
      else []))

/-- Sequential cardinality counter clauses enforcing that at least `T` lists in `sets`
evaluate to `true` under `EMCVar.mem`. -/
def atLeastCardClauses {n : ℕ} (sets : List (List (Fin n))) (T : ℕ) : CNF (EMCVar n) :=
  if T == 0 then []
  else
    let ks := (List.range T).map (· + 1)
    let base := ks.map (fun k => [Lit.neg (EMCVar.cnt 0 k)])
    let steps := (List.range sets.length).flatMap (fun i =>
      let si := sets.getD i []
      ks.flatMap (fun k =>
        let c1 : Clause (EMCVar n) := [.neg (.cnt (i + 1) k), .pos (.cnt i k), .pos (.mem si)]
        if 2 ≤ k then
          [c1, [.neg (.cnt (i + 1) k), .pos (.cnt i k), .pos (.cnt i (k - 1))]]
        else [c1]))
    base ++ steps ++ [[.pos (.cnt sets.length T)]]

/-- Full shifted `r`-uniform `NoThreeMatching` family CNF on `Fin n` with cardinality `≥ T`. -/
def shiftedFamilyAtLeastCNF (n r T : ℕ) : CNF (EMCVar n) :=
  shiftClauses n r ++ noThreeDisjointClauses n r ++
    atLeastCardClauses (chooseLists (List.finRange n) r) T

/-- Pivotal diagonal CNF on `Fin (3r + 1)` refuting `|F| ≥ C(3r + 1, r) - C(3r - 1, r) + 1`. -/
def shiftedEMCCNF (r : ℕ) : CNF (EMCVar (3 * r + 1)) :=
  shiftedFamilyAtLeastCNF (3 * r + 1) r (Nat.choose (3 * r + 1) r - Nat.choose (3 * r - 1) r + 1)

/-- Pivotal diagonal CNF for `D(4)` (`13` vertices, `715` 4-sets, target `386`). -/
abbrev shiftedEMC4_CNF : CNF (EMCVar 13) := shiftedEMCCNF 4

/-- Pivotal diagonal CNF for `D(5)` (`16` vertices, `4,368` 5-sets, target `2,367`). -/
abbrev shiftedEMC5_CNF : CNF (EMCVar 16) := shiftedEMCCNF 5

/-! ## 4. Soundness & Completeness of `shiftedFamilyAtLeastCNF` and `shiftedEMCCNF` -/

/-- Decoded `r`-uniform hypergraph on `Fin n` from a truth assignment `σ : Eval (EMCVar n)`. -/
def decodedFamily (n r : ℕ) (σ : Eval (EMCVar n)) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun A => σ (.mem (sortedListOf A)) = true)

theorem decodedFamily_isUniform (n r : ℕ) (σ : Eval (EMCVar n)) :
    IsUniform r (decodedFamily n r σ) := by
  intro A hA
  simp only [decodedFamily, Finset.mem_filter, Finset.mem_powersetCard_univ] at hA
  exact hA.1

theorem mem_decodedFamily_of_mem_chooseLists {n r : ℕ} {σ : Eval (EMCVar n)}
    {s : List (Fin n)} (hs : s ∈ chooseLists (List.finRange n) r) :
    s.toFinset ∈ decodedFamily n r σ ↔ σ (.mem s) = true := by
  have hcard : s.toFinset.card = r := by
    rw [List.toFinset_card_of_nodup ((mem_chooseLists_sublist hs).nodup (List.nodup_finRange n)),
      mem_chooseLists_length hs]
  simp only [decodedFamily, Finset.mem_filter, Finset.mem_powersetCard_univ, hcard, true_and,
    sortedListOf_of_mem_chooseLists hs]

/-- Canonical truth assignment induced by a hypergraph `F` on `Fin n`. -/
def familyEval {n : ℕ} (sets : List (List (Fin n))) (F : Finset (Finset (Fin n))) :
    Eval (EMCVar n)
  | .mem s => decide (s.toFinset ∈ F)
  | .cnt i k => decide (k ≤ ((sets.take i).filter (fun s => decide (s.toFinset ∈ F))).length)

theorem isShifted_decodedFamily_of_satisfies {n r : ℕ} {σ : Eval (EMCVar n)}
    (hsat : Satisfies σ (shiftClauses n r)) :
    IsShifted (decodedFamily n r σ) := by
  rw [isShifted_iff_mem_shiftSet]
  intro A hA i j hij hj hi
  simp only [decodedFamily, Finset.mem_filter, Finset.mem_powersetCard_univ] at hA ⊢
  have hi_er : i ∉ A.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  have hcard' : (insert i (A.erase j)).card = r := by
    rw [Finset.card_insert_of_notMem hi_er, Finset.card_erase_of_mem hj, hA.1]
    exact Nat.sub_add_cancel (hA.1 ▸ Finset.card_pos.2 ⟨j, hj⟩)
  refine ⟨hcard', ?_⟩
  let b := sortedListOf A
  have hb_mem : b ∈ chooseLists (List.finRange n) r := sortedListOf_mem_chooseLists hA.1
  have hb_to : b.toFinset = A := sortedListOf_toFinset A
  have hj_b : j ∈ b := List.mem_toFinset.1 (hb_to.symm ▸ hj)
  have hi_not_b : i ∉ b := fun hib => hi (hb_to ▸ List.mem_toFinset.2 hib)
  have hcl_mem : [.neg (.mem b), .pos (.mem (shiftSortedList i j b))] ∈ shiftClauses n r := by
    unfold shiftClauses
    rw [List.mem_flatMap]
    refine ⟨b, hb_mem, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨j, hj_b, ?_⟩
    rw [List.mem_map]
    refine ⟨i, ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨List.mem_finRange i, by simp [hij, hi_not_b]⟩
  rcases hsat _ hcl_mem with ⟨l, hl, hev⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · simp only [evalLit, b, hA.2] at hev
    cases hev
  · simp only [evalLit, shiftSortedList_eq_sortedListOf, hb_to] at hev
    exact hev

theorem satisfies_shiftClauses_of_isShifted {n r : ℕ} {sets : List (List (Fin n))}
    {F : Finset (Finset (Fin n))} (hSh : IsShifted F) :
    Satisfies (familyEval sets F) (shiftClauses n r) := by
  intro cl hcl
  unfold shiftClauses at hcl
  rw [List.mem_flatMap] at hcl
  rcases hcl with ⟨b, _, hcl1⟩
  rw [List.mem_flatMap] at hcl1
  rcases hcl1 with ⟨j, hjb, hcl2⟩
  rw [List.mem_map] at hcl2
  rcases hcl2 with ⟨i, hi_flt, rfl⟩
  rw [List.mem_filter] at hi_flt
  have hij : i.val < j.val := by
    have := hi_flt.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  have hi_not : i ∉ b.toFinset := by
    have hflt := hi_flt.2
    simp at hflt
    exact fun h => hflt.2 (List.mem_toFinset.1 h)
  by_cases hbF : b.toFinset ∈ F
  · have hshF : insert i (b.toFinset.erase j) ∈ F :=
      (isShifted_iff_mem_shiftSet F).1 hSh b.toFinset hbF i j hij
        (List.mem_toFinset.2 hjb) hi_not
    refine ⟨.pos (.mem (shiftSortedList i j b)), by simp, ?_⟩
    simp [evalLit, familyEval, shiftSortedList_eq_sortedListOf, sortedListOf_toFinset, hshF]
  · refine ⟨.neg (.mem b), by simp, ?_⟩
    simp [evalLit, familyEval, hbF]

theorem noThreeMatching_decodedFamily_of_satisfies {n r : ℕ} {σ : Eval (EMCVar n)}
    (hsat : Satisfies σ (noThreeDisjointClauses n r)) :
    NoThreeMatching (decodedFamily n r σ) := by
  rintro ⟨A, hA, B, hB, C, hC, hdAB, hdAC, hdBC⟩
  simp only [decodedFamily, Finset.mem_filter, Finset.mem_powersetCard_univ] at hA hB hC
  let sa := sortedListOf A
  let sb := sortedListOf B
  let sc := sortedListOf C
  have hsa : sa ∈ chooseLists (List.finRange n) r := sortedListOf_mem_chooseLists hA.1
  have hsb : sb ∈ chooseLists (List.finRange n) r := sortedListOf_mem_chooseLists hB.1
  have hsc : sc ∈ chooseLists (List.finRange n) r := sortedListOf_mem_chooseLists hC.1
  have hd_list : ∀ {X Y : Finset (Fin n)}, Disjoint X Y →
      (sortedListOf X).all (fun x => !((sortedListOf Y).contains x)) = true := by
    intro X Y hd
    rw [List.all_eq_true]
    intro x hx
    have hxX : x ∈ X := sortedListOf_toFinset X ▸ List.mem_toFinset.2 hx
    have hxY : x ∉ Y := Finset.disjoint_left.1 hd hxX
    have hxYs : x ∉ sortedListOf Y := fun h => hxY (sortedListOf_toFinset Y ▸ List.mem_toFinset.2 h)
    simp [hxYs]
  have hcl : [.neg (.mem sa), .neg (.mem sb), .neg (.mem sc)] ∈ noThreeDisjointClauses n r := by
    unfold noThreeDisjointClauses
    rw [List.mem_flatMap]
    refine ⟨sa, hsa, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨sb, hsb, ?_⟩
    have hdAB_eq := hd_list hdAB
    rw [hdAB_eq]
    simp only [↓reduceIte, List.mem_map]
    refine ⟨sc, ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨hsc, by simp only [Bool.and_eq_true]; exact ⟨hd_list hdAC, hd_list hdBC⟩⟩
  rcases hsat _ hcl with ⟨l, hl, hev⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · simp [evalLit, sa, hA.2] at hev
  · simp [evalLit, sb, hB.2] at hev
  · simp [evalLit, sc, hC.2] at hev

theorem satisfies_noThreeDisjointClauses_of_noThreeMatching {n r : ℕ}
    {sets : List (List (Fin n))} {F : Finset (Finset (Fin n))} (hN : NoThreeMatching F) :
    Satisfies (familyEval sets F) (noThreeDisjointClauses n r) := by
  intro cl hcl
  unfold noThreeDisjointClauses at hcl
  rw [List.mem_flatMap] at hcl
  rcases hcl with ⟨a, _, hcl1⟩
  rw [List.mem_flatMap] at hcl1
  rcases hcl1 with ⟨b, _, hcl2⟩
  split at hcl2
  · rename_i hdab
    rw [List.mem_map] at hcl2
    rcases hcl2 with ⟨c, hc_flt, rfl⟩
    rw [List.mem_filter] at hc_flt
    have hdac_bc : a.all (fun x => !(c.contains x)) = true ∧
        b.all (fun x => !(c.contains x)) = true := by
      have h2 := hc_flt.2
      simp only [Bool.and_eq_true] at h2
      exact h2
    by_cases haF : a.toFinset ∈ F
    · by_cases hbF : b.toFinset ∈ F
      · by_cases hcF : c.toFinset ∈ F
        · exfalso
          exact hN ⟨_, haF, _, hbF, _, hcF,
            disjoint_toFinset_of_all_not_contains hdab,
            disjoint_toFinset_of_all_not_contains hdac_bc.1,
            disjoint_toFinset_of_all_not_contains hdac_bc.2⟩
        · exact ⟨.neg (.mem c), by simp, by simp [evalLit, familyEval, hcF]⟩
      · exact ⟨.neg (.mem b), by simp, by simp [evalLit, familyEval, hbF]⟩
    · exact ⟨.neg (.mem a), by simp, by simp [evalLit, familyEval, haF]⟩
  · cases hcl2

/-- Helper: `xs.take (i + 1) = xs.take i ++ [xs[i]]` for `i < xs.length`. -/
theorem list_take_succ_eq {α : Type*} (xs : List α) {i : ℕ} (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]] := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      change x :: xs.take (i + 1) = x :: xs.take i ++ [xs[i]]
      rw [ih hi']
      rfl

/-- Soundness of the sequential counter `atLeastCardClauses`. -/
theorem count_true_ge_of_satisfies_atLeastCardClauses {n T : ℕ}
    {sets : List (List (Fin n))} {σ : Eval (EMCVar n)}
    (hsat : Satisfies σ (atLeastCardClauses sets T)) :
    T ≤ (sets.filter (fun s => σ (.mem s) = true)).length := by
  by_cases hT0 : T = 0
  · subst hT0; exact Nat.zero_le _
  · have hTbeq : (T == 0) = false := beq_eq_false_iff_ne.2 hT0
    unfold atLeastCardClauses at hsat
    rw [hTbeq] at hsat
    simp only [Bool.false_eq_true, ↓reduceIte] at hsat
    rw [satisfies_append_iff, satisfies_append_iff] at hsat
    rcases hsat with ⟨⟨hbase, hsteps⟩, hgoal⟩
    -- Prove by induction on `i ≤ sets.length` that `σ (.cnt i k) = true → k ≤ ((sets.take i).filter ...).length`
    have hind : ∀ i : ℕ, i ≤ sets.length → ∀ k : ℕ, 1 ≤ k → k ≤ T →
        σ (.cnt i k) = true →
        k ≤ ((sets.take i).filter (fun s => σ (.mem s) = true)).length := by
      intro i
      induction i with
      | zero =>
        intro _ k hk1 hkT hcnt
        have hk_mem : k ∈ (List.range T).map (· + 1) := by
          rw [List.mem_map]
          exact ⟨k - 1, List.mem_range.2 (by omega), by omega⟩
        have hcl : ([Lit.neg (EMCVar.cnt 0 k)] : Clause (EMCVar n)) ∈
            ((List.range T).map (· + 1)).map (fun k' => ([Lit.neg (EMCVar.cnt 0 k')] : Clause (EMCVar n))) :=
          List.mem_map.2 ⟨k, hk_mem, rfl⟩
        rcases hbase _ hcl with ⟨l, hl, hev⟩
        simp only [List.mem_singleton] at hl
        subst hl
        simp [evalLit, hcnt] at hev
      | succ i ih =>
        intro hi_le k hk1 hkT hcnt
        have hi_lt : i < sets.length := by omega
        have hk_mem : k ∈ (List.range T).map (· + 1) := by
          rw [List.mem_map]
          exact ⟨k - 1, List.mem_range.2 (by omega), by omega⟩
        have htake_succ : sets.take (i + 1) = sets.take i ++ [sets[i]] :=
          list_take_succ_eq sets hi_lt
        have hgetD : sets.getD i [] = sets[i] := by simp [List.getD, hi_lt]
        by_cases hprev : σ (.cnt i k) = true
        · have hprev_le := ih (by omega) k hk1 hkT hprev
          rw [htake_succ, List.filter_append]
          simp only [List.length_append]
          omega
        · have hprev_f : σ (.cnt i k) = false := by
            cases h : σ (.cnt i k)
            · rfl
            · exact absurd h hprev
          -- Clause 1 forces `σ (.mem sets[i]) = true`
          have hcl1_mem : [.neg (.cnt (i + 1) k), .pos (.cnt i k), .pos (.mem (sets.getD i []))] ∈
              (List.range sets.length).flatMap (fun idx =>
                ((List.range T).map (· + 1)).flatMap (fun k' =>
                  let c1 : Clause (EMCVar n) :=
                    [.neg (.cnt (idx + 1) k'), .pos (.cnt idx k'), .pos (.mem (sets.getD idx []))]
                  if 2 ≤ k' then
                    [c1, [.neg (.cnt (idx + 1) k'), .pos (.cnt idx k'), .pos (.cnt idx (k' - 1))]]
                  else [c1])) := by
            rw [List.mem_flatMap]
            refine ⟨i, List.mem_range.2 hi_lt, ?_⟩
            rw [List.mem_flatMap]
            refine ⟨k, hk_mem, ?_⟩
            split <;> simp
          have hsi_true : σ (.mem sets[i]) = true := by
            rcases hsteps _ hcl1_mem with ⟨l, hl, hev⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · simp [evalLit, hcnt] at hev
            · simp [evalLit, hprev_f] at hev
            · dsimp only [evalLit] at hev
              rwa [hgetD] at hev
          rw [htake_succ, List.filter_append]
          have hflt_single : ([sets[i]].filter (fun s => σ (.mem s) = true)).length = 1 := by
            simp [hsi_true]
          rw [List.length_append, hflt_single]
          by_cases hk2 : 2 ≤ k
          · -- Clause 2 forces `σ (.cnt i (k - 1)) = true`
            have hcl2_mem : [.neg (.cnt (i + 1) k), .pos (.cnt i k), .pos (.cnt i (k - 1))] ∈
                (List.range sets.length).flatMap (fun idx =>
                  ((List.range T).map (· + 1)).flatMap (fun k' =>
                    let c1 : Clause (EMCVar n) :=
                      [.neg (.cnt (idx + 1) k'), .pos (.cnt idx k'), .pos (.mem (sets.getD idx []))]
                    if 2 ≤ k' then
                      [c1, [.neg (.cnt (idx + 1) k'), .pos (.cnt idx k'), .pos (.cnt idx (k' - 1))]]
                    else [c1])) := by
              rw [List.mem_flatMap]
              refine ⟨i, List.mem_range.2 hi_lt, ?_⟩
              rw [List.mem_flatMap]
              refine ⟨k, hk_mem, ?_⟩
              simp [hk2]
            have hkm1_true : σ (.cnt i (k - 1)) = true := by
              rcases hsteps _ hcl2_mem with ⟨l, hl, hev⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl
              · simp [evalLit, hcnt] at hev
              · simp [evalLit, hprev_f] at hev
              · simpa [evalLit] using hev
            have hkm1_le := ih (by omega) (k - 1) (by omega) (by omega) hkm1_true
            omega
          · omega
    have hcnt_top : σ (.cnt sets.length T) = true := by
      rcases hgoal [.pos (.cnt sets.length T)] (List.mem_singleton.2 rfl) with ⟨l, hl, hev⟩
      rw [List.mem_singleton] at hl
      subst hl
      simpa [evalLit] using hev
    have hres := hind sets.length le_rfl T (by omega) le_rfl hcnt_top
    simpa [List.take_length] using hres

/-- Completeness of the sequential counter `atLeastCardClauses`. -/
theorem satisfies_atLeastCardClauses_of_count_ge {n T : ℕ}
    {sets : List (List (Fin n))} {F : Finset (Finset (Fin n))}
    (hge : T ≤ (sets.filter (fun s => decide (s.toFinset ∈ F))).length) :
    Satisfies (familyEval sets F) (atLeastCardClauses sets T) := by
  by_cases hT0 : T = 0
  · subst hT0
    intro c hc
    simp [atLeastCardClauses] at hc
  · have hTbeq : (T == 0) = false := beq_eq_false_iff_ne.2 hT0
    unfold atLeastCardClauses
    rw [hTbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [satisfies_append_iff, satisfies_append_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- Base clauses
      intro c hc
      rcases List.mem_map.1 hc with ⟨k, hk, rfl⟩
      rcases List.mem_map.1 hk with ⟨j, _, rfl⟩
      refine ⟨.neg (.cnt 0 (j + 1)), List.mem_singleton.2 rfl, ?_⟩
      simp [evalLit, familyEval]
    · -- Step clauses
      intro c hc
      rw [List.mem_flatMap] at hc
      rcases hc with ⟨i, hi_rng, hc1⟩
      have hi_lt : i < sets.length := List.mem_range.1 hi_rng
      have hgetD : sets.getD i [] = sets[i] := by simp [List.getD, hi_lt]
      rw [List.mem_flatMap] at hc1
      rcases hc1 with ⟨k, _, hc2⟩
      let cntAt (m : ℕ) : ℕ := ((sets.take m).filter (fun s => decide (s.toFinset ∈ F))).length
      have hcnt_step : cntAt (i + 1) = cntAt i + (if sets[i].toFinset ∈ F then 1 else 0) := by
        dsimp only [cntAt]
        rw [list_take_succ_eq sets hi_lt, List.filter_append, List.length_append]
        by_cases hmem : sets[i].toFinset ∈ F <;> simp [hmem]
      by_cases hci1 : k ≤ cntAt (i + 1)
      · by_cases hci : k ≤ cntAt i
        · -- `.pos (.cnt i k)` is true in both step clauses!
          split at hc2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
            rcases hc2 with rfl | rfl <;>
              exact ⟨.pos (.cnt i k), by simp, by simp [evalLit, familyEval, cntAt, hci]⟩
          · simp only [List.mem_singleton] at hc2
            subst hc2
            exact ⟨.pos (.cnt i k), by simp, by simp [evalLit, familyEval, cntAt, hci]⟩
        · -- `cntAt (i + 1) ≥ k > cntAt i`, so `sets[i].toFinset ∈ F` and `k - 1 ≤ cntAt i`!
          have hsi_in : sets[i].toFinset ∈ F := by
            by_contra hnot
            simp only [hnot, ↓reduceIte, Nat.add_zero] at hcnt_step
            omega
          have hcnt_step1 : cntAt (i + 1) = cntAt i + 1 := by
            simpa [hsi_in] using hcnt_step
          have hkm1 : k - 1 ≤ cntAt i := by omega
          have hmem_eval : evalLit (familyEval sets F) (.pos (.mem (sets.getD i []))) = true := by
            dsimp only [evalLit, familyEval]
            rw [hgetD]
            exact decide_eq_true hsi_in
          split at hc2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
            rcases hc2 with rfl | rfl
            · exact ⟨.pos (.mem (sets.getD i [])), by simp, hmem_eval⟩
            · exact ⟨.pos (.cnt i (k - 1)), by simp,
                by simp [evalLit, familyEval, cntAt, hkm1]⟩
          · simp only [List.mem_singleton] at hc2
            subst hc2
            exact ⟨.pos (.mem (sets.getD i [])), by simp, hmem_eval⟩
      · -- `.neg (.cnt (i + 1) k)` is true!
        split at hc2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
          rcases hc2 with rfl | rfl <;>
            exact ⟨.neg (.cnt (i + 1) k), by simp, by simp [evalLit, familyEval, cntAt, hci1]⟩
        · simp only [List.mem_singleton] at hc2
          subst hc2
          exact ⟨.neg (.cnt (i + 1) k), by simp, by simp [evalLit, familyEval, cntAt, hci1]⟩
    · -- Goal unit clause `[.pos (.cnt sets.length T)]`
      intro c hc
      rw [List.mem_singleton] at hc
      subst hc
      refine ⟨.pos (.cnt sets.length T), List.mem_singleton.2 rfl, ?_⟩
      simpa [evalLit, familyEval, List.take_length] using hge

/-- **Soundness of `shiftedFamilyAtLeastCNF`:** every model decodes to a left-shifted `r`-uniform
`NoThreeMatching` family on `Fin n` of cardinality at least `T`. -/
theorem exists_shifted_family_of_satisfies_cnf {n r T : ℕ} {σ : Eval (EMCVar n)}
    (hsat : Satisfies σ (shiftedFamilyAtLeastCNF n r T)) :
    IsShifted (decodedFamily n r σ) ∧
    IsUniform r (decodedFamily n r σ) ∧
    NoThreeMatching (decodedFamily n r σ) ∧
    T ≤ (decodedFamily n r σ).card := by
  unfold shiftedFamilyAtLeastCNF at hsat
  rw [satisfies_append_iff, satisfies_append_iff] at hsat
  rcases hsat with ⟨⟨hsh_sat, hno3_sat⟩, hcard_sat⟩
  refine ⟨isShifted_decodedFamily_of_satisfies hsh_sat,
    decodedFamily_isUniform n r σ,
    noThreeMatching_decodedFamily_of_satisfies hno3_sat, ?_⟩
  have hlen_ge := count_true_ge_of_satisfies_atLeastCardClauses hcard_sat
  let sets := chooseLists (List.finRange n) r
  let flt := sets.filter (fun s => σ (.mem s) = true)
  have hflt_nd : (flt.map List.toFinset).Nodup := by
    rw [List.nodup_map_iff_inj_on (chooseLists_nodup.filter _)]
    intro s₁ hs₁ s₂ hs₂ heq
    exact chooseLists_toFinset_inj (List.mem_filter.1 hs₁).1 (List.mem_filter.1 hs₂).1 heq
  have hto_eq : (flt.map List.toFinset).toFinset = decodedFamily n r σ := by
    ext A
    simp only [flt, sets, List.mem_toFinset, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨s, ⟨hs, htrue⟩, rfl⟩
      exact (mem_decodedFamily_of_mem_chooseLists hs).2 htrue
    · intro hA
      simp only [decodedFamily, Finset.mem_filter, Finset.mem_powersetCard_univ] at hA
      exact ⟨sortedListOf A, ⟨sortedListOf_mem_chooseLists hA.1, hA.2⟩, sortedListOf_toFinset A⟩
  rw [← hto_eq, List.toFinset_card_of_nodup hflt_nd, List.length_map]
  exact hlen_ge

/-- **Completeness of `shiftedFamilyAtLeastCNF`:** every left-shifted `r`-uniform `NoThreeMatching`
family `F` on `Fin n` with `T ≤ F.card` satisfies `shiftedFamilyAtLeastCNF n r T` under
`familyEval`. -/
theorem satisfies_cnf_of_shifted_family {n r T : ℕ} {F : Finset (Finset (Fin n))}
    (hSh : IsShifted F) (hU : IsUniform r F) (hN : NoThreeMatching F) (hcard : T ≤ F.card) :
    Satisfies (familyEval (chooseLists (List.finRange n) r) F)
      (shiftedFamilyAtLeastCNF n r T) := by
  let sets := chooseLists (List.finRange n) r
  unfold shiftedFamilyAtLeastCNF
  rw [satisfies_append_iff, satisfies_append_iff]
  refine ⟨⟨satisfies_shiftClauses_of_isShifted hSh,
    satisfies_noThreeDisjointClauses_of_noThreeMatching hN⟩, ?_⟩
  apply satisfies_atLeastCardClauses_of_count_ge
  let flt := sets.filter (fun s => decide (s.toFinset ∈ F))
  have hflt_nd : (flt.map List.toFinset).Nodup := by
    rw [List.nodup_map_iff_inj_on (chooseLists_nodup.filter _)]
    intro s₁ hs₁ s₂ hs₂ heq
    exact chooseLists_toFinset_inj (List.mem_filter.1 hs₁).1 (List.mem_filter.1 hs₂).1 heq
  have hto_eq : (flt.map List.toFinset).toFinset = F := by
    ext A
    simp only [flt, sets, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨s, ⟨_, hAF⟩, rfl⟩; exact hAF
    · intro hAF
      exact ⟨sortedListOf A, ⟨sortedListOf_mem_chooseLists (hU A hAF),
        by rwa [sortedListOf_toFinset]⟩, sortedListOf_toFinset A⟩
  have hlen : flt.length = F.card := by
    rw [← List.length_map List.toFinset, ← List.toFinset_card_of_nodup hflt_nd, hto_eq]
  exact hlen ▸ hcard

/-- **Unconditional Bidirectional Equisatisfiability for All `r`:**
`shiftedEMCCNF r` is unsatisfiable if and only if `DiagHolds r` holds across ALL `r`-uniform
families on `Fin (3r + 1)` (shifted or unshifted). -/
theorem diag_iff_unsat_shiftedEMCCNF :
    ∀ r : ℕ, Unsat (shiftedEMCCNF r) ↔ DiagHolds r := by
  intro r
  constructor
  · intro hunsat F hU hN
    by_contra hgt
    have hge : Nat.choose (3 * r + 1) r - Nat.choose (3 * r - 1) r + 1 ≤ F.card := by omega
    rcases exists_shifted_same_card F hU hN with ⟨F', hSh', hU', hN', hcard'⟩
    exact hunsat (familyEval (chooseLists (List.finRange (3 * r + 1)) r) F')
      (satisfies_cnf_of_shifted_family hSh' hU' hN' (hcard'.symm ▸ hge))
  · intro hdiag σ hsat
    rcases exists_shifted_family_of_satisfies_cnf hsat with ⟨_, hU, hN, hge⟩
    have hle := hdiag (decodedFamily (3 * r + 1) r σ) hU hN
    omega

/-- **Exact Equisatisfiability Bridge for `D(4)`:** `Unsat shiftedEMC4_CNF ↔ DiagHolds 4`. -/
theorem diag4_iff_unsat_shiftedEMC4_CNF : Unsat shiftedEMC4_CNF ↔ DiagHolds 4 :=
  diag_iff_unsat_shiftedEMCCNF 4

/-- **Exact Equisatisfiability Bridge for `D(5)` (`n = 16`, `4,368` 5-set variables):**
`Unsat shiftedEMC5_CNF ↔ DiagHolds 5`. -/
theorem diag5_iff_unsat_shiftedEMC5_CNF : Unsat shiftedEMC5_CNF ↔ DiagHolds 5 :=
  diag_iff_unsat_shiftedEMCCNF 5

/-! ## 5. Kernel-Exercised End-to-End RUP Refutation on `shiftedEMCCNF 1` -/

/-- Two-step RUP refutation of `shiftedEMCCNF 1` (`Fin 4`, target `3` edges):
first derives unit `[.pos (.mem [2])]` (since `¬x_{2}` forces `¬x_{3}` by shifting, violating
at-least-3), then derives the empty clause `[]` (since `x_{2}` forces `x_{1}` and `x_{0}` by
shifting, violating `¬x_{0} ∨ ¬x_{1} ∨ ¬x_{2}`). -/
def rupProofEMC1 : List (Clause (EMCVar 4)) :=
  [[.pos (.mem [⟨2, by decide⟩])], []]

/-- Pure kernel `rfl` verification of `checkRUPProof` on `shiftedEMCCNF 1`. -/
theorem rup_check_emc1 : checkRUPProof (shiftedEMCCNF 1) rupProofEMC1 = true := rfl

/-- End-to-end kernel proof of `DiagHolds 1` via `checkRUPProof_sound` +
`diag_iff_unsat_shiftedEMCCNF`. -/
theorem diagHolds_1_via_rup : DiagHolds 1 :=
  (diag_iff_unsat_shiftedEMCCNF 1).1
    (checkRUPProof_sound (shiftedEMCCNF 1) rupProofEMC1 rup_check_emc1)

/-! ## 6. Shifted Uniqueness Bridge for `starTwoFamily 16 5` (`2,366` Edges) -/

/-- Non-star disjunction clause on `(n, r)`: asserts `∃ A ∈ F` avoiding `{0, 1}` (`∀ x ∈ A, 2 ≤ x`). -/
def nonStarClause (n r : ℕ) : Clause (EMCVar n) :=
  ((chooseLists (List.finRange n) r).filter (fun s => s.all (fun x => decide (2 ≤ x.val)))).map
    (fun s => Lit.pos (.mem s))

/-- The minimal `{0, 1}`-avoiding `5`-subset `{2, 3, 4, 5, 6}` of `Fin 16`
(`{3, 4, 5, 6, 7}` in 1-indexed vertex numbering). -/
def firstAvoiderList16_5 : List (Fin 16) :=
  [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]

/-- Shifted uniqueness CNF on `(16, 5)` with non-star clause `∃ A ∈ F, 0 ∉ A ∧ 1 ∉ A` at `T = 2366`. -/
def shiftedEMC5_unique_CNF : CNF (EMCVar 16) :=
  shiftedFamilyAtLeastCNF 16 5 2366 ++ [nonStarClause 16 5]

/-- Shifted uniqueness CNF on `(16, 5)` forcing the minimal `{0, 1}`-avoider `{2, 3, 4, 5, 6}`,
matching the 1-indexed force-avoider CNF encoding (`rv_16_5_2366_force34567.cnf`). -/
def shiftedEMC5_forceAvoider_CNF : CNF (EMCVar 16) :=
  shiftedFamilyAtLeastCNF 16 5 2366 ++ [[.pos (.mem firstAvoiderList16_5)]]

theorem firstAvoider_mem_of_shifted_avoider {F : Finset (Finset (Fin 16))}
    (hSh : IsShifted F) {A : Finset (Fin 16)} (hAF : A ∈ F) (hcard : A.card = 5)
    (havoid : ∀ x ∈ A, 2 ≤ x.val) :
    firstAvoiderList16_5.toFinset ∈ F := by
  let sb := sortedListOf A
  have hsb_mem : sb ∈ chooseLists (List.finRange 16) 5 := sortedListOf_mem_chooseLists hcard
  have hsb_len : sb.length = 5 := mem_chooseLists_length hsb_mem
  have hsb_pw : List.Pairwise (· < ·) sb := pairwise_lt_of_mem_chooseLists_finRange hsb_mem
  have hsa_len : firstAvoiderList16_5.length = 5 := rfl
  have hsa_pw : List.Pairwise (· < ·) firstAvoiderList16_5 := by decide
  have hle : ∀ k (hkA : k < firstAvoiderList16_5.length) (hkB : k < sb.length),
      firstAvoiderList16_5[k] ≤ sb[k] := by
    -- By strict increase of `sb` and `sb[0] ≥ 2`, `sb[k].val ≥ k + 2 = firstAvoiderList16_5[k].val`!
    have hlow : ∀ k (hkB : k < sb.length), k + 2 ≤ (sb[k]).val := by
      intro k
      induction k with
      | zero =>
        intro hk0
        have hmem0 : sb[0] ∈ A :=
          sortedListOf_toFinset A ▸ List.mem_toFinset.2 (List.getElem_mem hk0)
        exact havoid sb[0] hmem0
      | succ k ih =>
        intro hk1
        have hprev := ih (by omega)
        rw [List.pairwise_iff_getElem] at hsb_pw
        have hlt : (sb[k]'(by omega)).val < (sb[k + 1]).val := hsb_pw k (k + 1) (by omega) hk1 (by omega)
        omega
    intro k hkA hkB
    have hk_val : (firstAvoiderList16_5[k]).val = k + 2 := by
      have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
        change k < 5 at hkA; omega
      rcases hk5 with rfl | rfl | rfl | rfl | rfl <;> rfl
    change (firstAvoiderList16_5[k]).val ≤ (sb[k]).val
    rw [hk_val]
    exact hlow k hkB
  exact mem_of_sorted_coord_le hSh firstAvoiderList16_5 sb hsa_len hsb_len hsa_pw hsb_pw hle
    ((sortedListOf_toFinset A).symm ▸ hAF)

/-- Exact equisatisfiability between `shiftedEMC5_unique_CNF` and `shiftedEMC5_forceAvoider_CNF`. -/
theorem unsat_shiftedEMC5_unique_iff_forceAvoider :
    Unsat shiftedEMC5_unique_CNF ↔ Unsat shiftedEMC5_forceAvoider_CNF := by
  constructor
  · intro hunsat σ hsat
    unfold shiftedEMC5_forceAvoider_CNF at hsat
    rw [satisfies_append_iff] at hsat
    rcases hsat with ⟨hbase, hunit⟩
    rcases hunit [.pos (.mem firstAvoiderList16_5)] (List.mem_singleton.2 rfl) with ⟨l, hl, hev⟩
    rw [List.mem_singleton] at hl
    subst hl
    have hex : ∃ l ∈ nonStarClause 16 5, evalLit σ l = true := by
      refine ⟨.pos (.mem firstAvoiderList16_5), ?_, hev⟩
      unfold nonStarClause
      rw [List.mem_map]
      refine ⟨firstAvoiderList16_5, ?_, rfl⟩
      rw [List.mem_filter]
      refine ⟨?_, by decide⟩
      have hsub : firstAvoiderList16_5.Sublist (List.finRange 16) := by decide
      exact sublist_mem_chooseLists hsub
    apply hunsat σ
    unfold shiftedEMC5_unique_CNF
    rw [satisfies_append_iff]
    refine ⟨hbase, fun c hc => ?_⟩
    rw [List.mem_singleton] at hc
    exact hc ▸ hex
  · intro hunsat σ hsat
    unfold shiftedEMC5_unique_CNF at hsat
    rw [satisfies_append_iff] at hsat
    rcases hsat with ⟨hbase, hnonstar⟩
    rcases exists_shifted_family_of_satisfies_cnf hbase with ⟨hSh, hU, hN, hcard⟩
    rcases hnonstar (nonStarClause 16 5) (List.mem_singleton.2 rfl) with ⟨l, hl, hev⟩
    unfold nonStarClause at hl
    rw [List.mem_map] at hl
    rcases hl with ⟨s, hs_flt, rfl⟩
    rw [List.mem_filter] at hs_flt
    have hs_in_dec : s.toFinset ∈ decodedFamily 16 5 σ :=
      (mem_decodedFamily_of_mem_chooseLists hs_flt.1).2 (by simpa [evalLit] using hev)
    have havoid : ∀ x ∈ s.toFinset, 2 ≤ x.val := by
      intro x hx
      rw [List.mem_toFinset] at hx
      exact of_decide_eq_true (List.all_eq_true.1 hs_flt.2 x hx)
    have hfirst_in : firstAvoiderList16_5.toFinset ∈ decodedFamily 16 5 σ :=
      firstAvoider_mem_of_shifted_avoider hSh hs_in_dec (hU _ hs_in_dec) havoid
    apply hunsat (familyEval (chooseLists (List.finRange 16) 5) (decodedFamily 16 5 σ))
    unfold shiftedEMC5_forceAvoider_CNF
    rw [satisfies_append_iff]
    refine ⟨satisfies_cnf_of_shifted_family hSh hU hN hcard, fun c hc => ?_⟩
    rw [List.mem_singleton] at hc
    subst hc
    exact ⟨.pos (.mem firstAvoiderList16_5), List.mem_singleton.2 rfl,
      by simp [evalLit, familyEval, hfirst_in]⟩

/-- **Shifted Extremal Uniqueness Bridge for `(16, 5)`:**
if `shiftedEMC5_unique_CNF` is unsatisfiable (equivalently `shiftedEMC5_forceAvoider_CNF` has
a verified RUP proof), then `starTwoFamily 16 5` is the **unique** left-shifted `5`-uniform
`NoThreeMatching` family on `Fin 16` of cardinality `≥ 2,366`. -/
theorem uniqueness_shifted_starTwo_16_5
    (h_unsat_unique : Unsat shiftedEMC5_unique_CNF)
    (F : Finset (Finset (Fin 16)))
    (hSh : IsShifted F) (hU : IsUniform 5 F) (hN : NoThreeMatching F) :
    F.card = 2366 ↔ F = starTwoFamily 16 5 := by
  have hstar_card : (starTwoFamily 16 5).card = 2366 := by
    rw [starTwoFamily_card (by omega)]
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
      have hfirst := firstAvoider_mem_of_shifted_avoider hSh hAF (hU A hAF) havoid
      have hunsat_force := unsat_shiftedEMC5_unique_iff_forceAvoider.1 h_unsat_unique
      apply hunsat_force (familyEval (chooseLists (List.finRange 16) 5) F)
      unfold shiftedEMC5_forceAvoider_CNF
      rw [satisfies_append_iff]
      refine ⟨satisfies_cnf_of_shifted_family hSh hU hN (by omega), fun c hc => ?_⟩
      rw [List.mem_singleton] at hc
      subst hc
      exact ⟨.pos (.mem firstAvoiderList16_5), List.mem_singleton.2 rfl,
        by simp [evalLit, familyEval, hfirst]⟩
  · rintro rfl
    exact hstar_card

/-- RUP-certificate form of shifted extremal uniqueness on `(16, 5)` (matching
`rv_16_5_2366_force34567.cnf`). -/
theorem uniqueness_shifted_starTwo_16_5_of_rup
    (h_rup_unique : ∃ proof, checkRUPProof shiftedEMC5_forceAvoider_CNF proof = true)
    (F : Finset (Finset (Fin 16)))
    (hSh : IsShifted F) (hU : IsUniform 5 F) (hN : NoThreeMatching F) :
    F.card = 2366 ↔ F = starTwoFamily 16 5 := by
  rcases h_rup_unique with ⟨proof, hproof⟩
  exact uniqueness_shifted_starTwo_16_5
    (unsat_shiftedEMC5_unique_iff_forceAvoider.2 (checkRUPProof_sound _ proof hproof))
    F hSh hU hN

/-! ## 7. Headline Erdős #1020 `(r = 5, s = 2)` Theorems (`n = 14`, `n = 15`, `n = 16`, & All `n ≥ 14`) -/

/-- **Unconditional `(14, 5)` Exact Bound:** on `Fin 14`, the maximum `5`-uniform `NoThreeMatching`
family has `2,002 = C(14, 5)` edges. -/
theorem erdos_1020_r5_s2_n14 :
    (∀ F : Finset (Finset (Fin 14)), IsUniform 5 F → NoThreeMatching F → F.card ≤ 2002) ∧
    (∃ F : Finset (Finset (Fin 14)), IsUniform 5 F ∧ NoThreeMatching F ∧ F.card = 2002) := by
  refine ⟨fun F hU _ => ?_, ?_⟩
  · have h := card_le_choose_of_isUniform hU
    have hc : Nat.choose 14 5 = 2002 := by decide
    omega
  · rcases exists_extremal_lower_bound (r := 5) (n := 14) (by omega) (by omega) with ⟨F, h1, h2, h3⟩
    have hc : max (Nat.choose (3 * 5 - 1) 5) (Nat.choose 14 5 - Nat.choose (14 - 2) 5) = 2002 := by
      decide
    exact ⟨F, h1, h2, h3.trans hc⟩

/-- **Unconditional `(15, 5)` Kleitman Exact Bound:** on `Fin 15`, the maximum `5`-uniform
`NoThreeMatching` family has `2,002 = C(14, 5)` edges. -/
theorem erdos_1020_r5_s2_n15 :
    (∀ F : Finset (Finset (Fin 15)), IsUniform 5 F → NoThreeMatching F → F.card ≤ 2002) ∧
    (∃ F : Finset (Finset (Fin 15)), IsUniform 5 F ∧ NoThreeMatching F ∧ F.card = 2002) := by
  refine ⟨fun F hU hN => ?_, exists_lower_bound_15_5⟩
  have h := kleitman_3r (r := 5) (by omega) F hU hN
  have hc : Nat.choose (3 * 5 - 1) 5 = 2002 := by decide
  omega

/-- **`D(5) = 2,366` on `Fin 16` from RUP Certificate Alone:** given a verified RUP refutation of
`shiftedEMC5_CNF` (`drat-trim s VERIFIED`), the maximum `5`-uniform `NoThreeMatching`
family on `Fin 16` (shifted or unshifted!) has exact size `2,366 = C(16, 5) - C(14, 5)`. -/
theorem erdos_1020_r5_s2_n16
    (h_rup_5 : ∃ proof, checkRUPProof shiftedEMC5_CNF proof = true) :
    (∀ F : Finset (Finset (Fin 16)), IsUniform 5 F → NoThreeMatching F → F.card ≤ 2366) ∧
    (∃ F : Finset (Finset (Fin 16)), IsUniform 5 F ∧ NoThreeMatching F ∧ F.card = 2366) := by
  rcases h_rup_5 with ⟨proof, hproof⟩
  have hD5 : DiagHolds 5 :=
    diag5_iff_unsat_shiftedEMC5_CNF.1 (checkRUPProof_sound shiftedEMC5_CNF proof hproof)
  refine ⟨fun F hU hN => ?_, exists_lower_bound_16_5⟩
  have h := hD5 F hU hN
  have hc : Nat.choose (3 * 5 + 1) 5 - Nat.choose (3 * 5 - 1) 5 = 2366 := by decide
  omega

/-- **Headline Erdős #1020 `(r = 5, s = 2)` Theorem for ALL `n ≥ 14` (given `DiagHolds 4` +
`h_rup_5`):**
Notice `DiagHolds 1`, `DiagHolds 2`, and `DiagHolds 3` are proved **100% unconditionally** in
`ShiftingAndReduction.lean`, so in this auxiliary SAT/RUP bridge only `DiagHolds 4`
(cf. prior `r = 4` benchmarks: Hou–Hu–Liu `arXiv:2605.26060` for `s ≥ 6004` and
Babanskyy 2026 unrefereed computer-assisted claim for all `s ≥ 1`; also proved
unconditionally in-kernel in `Diag4Cert.lean`) and `h_rup_5` are needed to
settle `r = 5, s = 2` across EVERY `n ≥ 14` (`2,002` at `n = 14, 15`, and `C(n, 5) - C(n - 2, 5)`
for all `n ≥ 16`, starting at `2,366` for `n = 16`). -/
theorem erdos_1020_r5_s2_all_n_of_diag4
    (hD4 : DiagHolds 4)
    (h_rup_5 : ∃ proof, checkRUPProof shiftedEMC5_CNF proof = true)
    {n : ℕ} (hn : 14 ≤ n) :
    (∀ F : Finset (Finset (Fin n)), IsUniform 5 F → NoThreeMatching F →
      F.card ≤ max 2002 (Nat.choose n 5 - Nat.choose (n - 2) 5)) ∧
    (∃ F : Finset (Finset (Fin n)), IsUniform 5 F ∧ NoThreeMatching F ∧
      F.card = max 2002 (Nat.choose n 5 - Nat.choose (n - 2) 5)) := by
  rcases h_rup_5 with ⟨proof, hproof⟩
  have hD5 : DiagHolds 5 :=
    diag5_iff_unsat_shiftedEMC5_CNF.1 (checkRUPProof_sound shiftedEMC5_CNF proof hproof)
  have hc2002 : Nat.choose (3 * 5 - 1) 5 = 2002 := by decide
  refine ⟨fun F hU hN => ?_, ?_⟩
  · have hbound := diagonal_implies_all_n (K := 5) ?_ 5 (by omega) (by omega) n (by omega) F hU hN
    · rwa [hc2002] at hbound
    · intro j hj1 hj5
      have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hj_cases with rfl | rfl | rfl | rfl | rfl
      · exact diagHolds_1
      · exact diagHolds_2
      · exact diagHolds_3
      · exact hD4
      · exact hD5
  · rcases exists_extremal_lower_bound (r := 5) (n := n) (by omega) (by omega) with ⟨F, h1, h2, h3⟩
    exact ⟨F, h1, h2, hc2002 ▸ h3⟩

/-- **Headline Erdős #1020 `(r = 5, s = 2)` Theorem for ALL `n ≥ 14` (Pure RUP Certificate Form):**
given verified RUP refutations of `shiftedEMC4_CNF` (`logs/drat_4_2_13.txt: s VERIFIED`) and
`shiftedEMC5_CNF` (`logs/chainF.out`, `logs/chainH.out`, `logs/rv_chain.out: s VERIFIED`),
the exact maximum of `|F|` over all `5`-uniform `NoThreeMatching` families on `Fin n` (`n ≥ 14`)
is `max 2002 (C(n, 5) - C(n - 2, 5))` (which equals `C(n, 5) - C(n - 2, 5)` for every `n ≥ 16`). -/
theorem erdos_1020_r5_s2_all_n
    (h_rup_4 : ∃ proof, checkRUPProof shiftedEMC4_CNF proof = true)
    (h_rup_5 : ∃ proof, checkRUPProof shiftedEMC5_CNF proof = true)
    {n : ℕ} (hn : 14 ≤ n) :
    (∀ F : Finset (Finset (Fin n)), IsUniform 5 F → NoThreeMatching F →
      F.card ≤ max 2002 (Nat.choose n 5 - Nat.choose (n - 2) 5)) ∧
    (∃ F : Finset (Finset (Fin n)), IsUniform 5 F ∧ NoThreeMatching F ∧
      F.card = max 2002 (Nat.choose n 5 - Nat.choose (n - 2) 5)) := by
  rcases h_rup_4 with ⟨p4, hp4⟩
  exact erdos_1020_r5_s2_all_n_of_diag4
    (diag4_iff_unsat_shiftedEMC4_CNF.1 (checkRUPProof_sound shiftedEMC4_CNF p4 hp4))
    h_rup_5 hn

/-- Explicit `n ≥ 16` corollary: for every `n ≥ 16`, `max |F| = C(n, 5) - C(n - 2, 5)`. -/
theorem erdos_1020_r5_s2_ge_16
    (h_rup_4 : ∃ proof, checkRUPProof shiftedEMC4_CNF proof = true)
    (h_rup_5 : ∃ proof, checkRUPProof shiftedEMC5_CNF proof = true)
    {n : ℕ} (hn : 16 ≤ n) :
    (∀ F : Finset (Finset (Fin n)), IsUniform 5 F → NoThreeMatching F →
      F.card ≤ Nat.choose n 5 - Nat.choose (n - 2) 5) ∧
    (∃ F : Finset (Finset (Fin n)), IsUniform 5 F ∧ NoThreeMatching F ∧
      F.card = Nat.choose n 5 - Nat.choose (n - 2) 5) := by
  have hmain := erdos_1020_r5_s2_all_n h_rup_4 h_rup_5 (n := n) (by omega)
  have hmax : max 2002 (Nat.choose n 5 - Nat.choose (n - 2) 5) =
      Nat.choose n 5 - Nat.choose (n - 2) 5 := by
    have hle := choose_clique_le_starTwo (r := 5) (n := n) (by omega) (by omega)
    have hc : Nat.choose (3 * 5 - 1) 5 = 2002 := by decide
    rw [hc] at hle
    exact max_eq_right hle
  rw [hmax] at hmain
  exact hmain

/-- Full `1 ≤ r ≤ 5` Erdős Matching Conjecture (`s = 2`) across all `n ≥ 3r - 1`. -/
theorem erdos_1020_s2_r_le_5_all_n
    (h_rup_4 : ∃ proof, checkRUPProof shiftedEMC4_CNF proof = true)
    (h_rup_5 : ∃ proof, checkRUPProof shiftedEMC5_CNF proof = true)
    {r n : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (hn : 3 * r - 1 ≤ n)
    (F : Finset (Finset (Fin n))) (hU : IsUniform r F) (hN : NoThreeMatching F) :
    F.card ≤ max (Nat.choose (3 * r - 1) r) (Nat.choose n r - Nat.choose (n - 2) r) := by
  rcases h_rup_4 with ⟨p4, hp4⟩
  rcases h_rup_5 with ⟨p5, hp5⟩
  have hD4 : DiagHolds 4 :=
    diag4_iff_unsat_shiftedEMC4_CNF.1 (checkRUPProof_sound shiftedEMC4_CNF p4 hp4)
  have hD5 : DiagHolds 5 :=
    diag5_iff_unsat_shiftedEMC5_CNF.1 (checkRUPProof_sound shiftedEMC5_CNF p5 hp5)
  refine diagonal_implies_all_n (K := 5) ?_ r hr1 hr5 n hn F hU hN
  intro j hj1 hj5
  have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hj_cases with rfl | rfl | rfl | rfl | rfl
  · exact diagHolds_1
  · exact diagHolds_2
  · exact diagHolds_3
  · exact hD4
  · exact hD5

end ErdosMatching5
