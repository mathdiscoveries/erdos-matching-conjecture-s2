# Erdős Matching Conjecture, $s = 2$ (Erdős #1020): Unconditional $D(5) = 2{,}366$, All-$r$ Bounds, and a Conjecture H Refutation

Unconditional pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization of **all 14 of 14 main results** (**11 of 11** abstract claims, **334** axiom-audited public declarations in `ErdosMatching5.VerifyDraft4`, **16** compared theorems in Palomar Comparator, `0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only, **zero external SAT/DRAT certificates**).

- **Companion result page and Draft 4 preprint:** https://mathdiscoveries.org/results/erdos-matching-conjecture-s2
- **Author:** Tyler B. Hughes. AI systems generated and checked this work.
- **Review status:** Unrefereed. No human mathematician has yet refereed the proof.

## Main formalized results (`Challenge.lean` / `Solution.lean`, 16 compared theorems)

1. **Unconditional diagonal bounds $D(4) = 385$ and $D(5) = 2{,}366$** (`Diag4Cert.diagHolds_4_unconditional`, `UnconditionalR5.diagHolds_5_unconditional`), discharged inside the pure Lean 4 kernel via 13 compact `rfl`-checked scaled integer LP dual certificates on a depth-4 radix-8 tree (`DualCertFast.lean`).
2. **Unconditional $r = 5$ for all $n \ge 14$** (`UnconditionalR5.erdos_1020_r5_s2_all_n_unconditional`) and **all $1 \le r \le 5$, $n \ge 3r - 1$** (`UnconditionalR5.erdos_1020_s2_r_le_5_all_n_unconditional`), plus exact $m(15, 5, 2) = 2{,}002$ (`erdos_1020_r5_s2_n15`).
3. **Unconditional unshifted complete 2-star uniqueness** for $r = 2$ ($n \ge 7$), $r = 3$ ($n \ge 10$), and $r = 5$ ($n \ge 16$, proved via the uniform all-$r$ odd-cycle cover-3 theorem in `StrictCoverThree.lean` and `dualCertR5J1B`).
4. **All-$r$ structural bounds on $[3r + 1]$:** Katona-cycle bound (`theorem_K_unshifted`), Hilton–Milner gap (`as6_hilton_milner_gap`) and separation (`hiltonMilnerTwo_diag_gt_hybridH1`), and slice bound for $r \ge 5$ (`as6_j_ge_r_sub_2_lt_starTwo`).
5. **Conjecture H refutations & LP barriers:** `refutation_conjecture_H_ge_8` ($j = 2, r \ge 8$), `refutation_conjecture_H_j1_ge_6` ($j = 1, r \ge 6$), `raneyStarWeight_gt_starTwo` ($r \ge 4$), and `linearRampWeight_gt_starTwo` ($r \ge 7$).

## Building and verifying locally

```sh
lake build Challenge Solution ErdosMatching5.VerifyDraft4
lake env lean ErdosMatching5/VerifyDraft4.lean
```

All 334 declarations in `ErdosMatching5/VerifyDraft4.lean` depend exclusively on subsets of `[propext, Classical.choice, Quot.sound]`.

## Prior Work and Antecedents

- **Pál Erdős**, *"A problem on independent r-tuples"* ([https://users.renyi.hu/~p_erdos/1965-01.pdf](https://users.renyi.hu/~p_erdos/1965-01.pdf)) — Original formulation of the Erdos Matching Conjecture.
- **Peter Frankl**, *"On the maximum number of edges in a hypergraph with given matching number"* ([arXiv:1205.6847](https://arxiv.org/abs/1205.6847)) — Read in full (arXiv:1205.6847). Link reduction to diagonal bounds D(r) and proof for r = 3.
- **Peter Frankl**, *"Improved bounds for Erdős' matching conjecture"* ([https://users.renyi.hu/~pfrankl/j103.pdf](https://users.renyi.hu/~pfrankl/j103.pdf)) — Read in full. Large-n threshold n >= (2s + 1)r - s (giving n >= 23 for r = 5, s = 2).
- **J. Hou, C. Hu, X. Liu**, *"The Erdős matching conjecture for 4-uniform hypergraphs"* ([arXiv:2605.26060](https://arxiv.org/abs/2605.26060)) — Hou, Hu, and Liu (2026, arXiv:2605.26060) settle the Erdős matching conjecture for 4-uniform hypergraphs for s >= 6004 (cited in ErdosMatching5/SATCert5.lean as a prior r = 4 benchmark).
