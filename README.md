# Erdős Matching Conjecture, $s = 2$ (Erdős #1020): Unconditional $D(5) = 2{,}366$, All-$r$ Bounds, and a Conjecture H Refutation

Unconditional pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization of **all 14 of 14 main results** (**11 of 11** abstract claims, **334** declarations explicitly listed in `ErdosMatching5/VerifyDraft4.lean` and `ErdosMatching5/Verify.lean`, **62** separately checked sanity tests in `ErdosMatching5/Sanity.lean`, and **16** compared theorems in `Challenge.lean` / `Solution.lean`, **zero external SAT/DRAT certificates** (not pinned in this repository)). `Solution.lean` and the audited `ErdosMatching5` library contain `0 sorry`, `0 native_decide`, and standard axioms `propext`, `Classical.choice`, and `Quot.sound` only, while `Challenge.lean` holds the 16 intentional Palomar Comparator `sorry` placeholders (configured for Palomar Comparator verification of `Solution.lean` against `Challenge.lean` after submission).

- **Companion result page and Draft 4 preprint:** https://mathdiscoveries.org/results/erdos-matching-conjecture-s2
- **Author:** Tyler B. Hughes. AI systems generated and checked this work.
- **Review status:** Unrefereed. No human mathematician has yet refereed the proof.

## Main formalized results (`Challenge.lean` / `Solution.lean`, 16 compared theorems)

1. **Unconditional diagonal bounds $D(4) = 385$ and $D(5) = 2{,}366$** (`Diag4Cert.diagHolds_4_unconditional`, `UnconditionalR5.diagHolds_5_unconditional`), discharged inside the pure Lean 4 kernel via **12** compact `rfl`-checked scaled integer LP dual certificates on a depth-4 radix-8 tree (`DualCertFast.lean`: **1** certificate `dualCertR4J2` for $D(4) = 385$ and **11** certificates in `Diag5CertJ2P1..6` / `UnconditionalR5` for $D(5) = 2{,}366$).
2. **Unconditional $r = 5$ for all $n \ge 14$** (`UnconditionalR5.erdos_1020_r5_s2_all_n_unconditional`) and **all $1 \le r \le 5$, $n \ge 3r - 1$** (`UnconditionalR5.erdos_1020_s2_r_le_5_all_n_unconditional`), plus the formalized $r = 5$ instance $m(15, 5, 2) = 2{,}002$ (`erdos_1020_r5_s2_n15`, a direct specialization of Kleitman's 1968 classical $n = 3r$ bound `kleitman_3r`).
3. **Unconditional unshifted complete 2-star uniqueness** for $r = 2$ ($n \ge 7$), $r = 3$ ($n \ge 10$), and $r = 5$ ($n \ge 16$, proved via the uniform all-$r$ odd-cycle cover-3 theorem in `StrictCoverThree.lean` and the **13th** LP certificate `dualCertR5J1B`).
4. **All-$r$ structural bounds on $[3r + 1]$:** Katona-cycle bound (`theorem_K_unshifted`), Hilton–Milner gap (`as6_hilton_milner_gap`) and separation (`hiltonMilnerTwo_diag_gt_hybridH1`), and slice bound for $r \ge 5$ (`as6_j_ge_r_sub_2_lt_starTwo`).
5. **Conjecture H refutations & LP barriers:** `refutation_conjecture_H_ge_8` ($j = 2, r \ge 8$), `refutation_conjecture_H_j1_ge_6` ($j = 1, r \ge 6$), `raneyStarWeight_gt_starTwo` ($r \ge 4$), and `linearRampWeight_gt_starTwo` ($r \ge 7$).

## Building and verifying locally

```sh
lake build Challenge Solution ErdosMatching5.VerifyDraft4
lake env lean ErdosMatching5/VerifyDraft4.lean
```

All 334 declarations explicitly listed in `ErdosMatching5/VerifyDraft4.lean` (public theorems and lemmas; public definitions/structures are tracked separately in the verification receipt) depend exclusively on subsets of `[propext, Classical.choice, Quot.sound]`.
The 62 tests in `ErdosMatching5/Sanity.lean` are checked separately via `lake build ErdosMatching5.Sanity`.

## Prior Work, Established Benchmarks, and Contribution Scope

This package distinguishes **previously established mathematical benchmarks** (formalized here inside pure-kernel Lean 4) from **new formalizations and original results**:

- **Previously established classical & recent benchmarks:**
  - **Pál Erdős** (1965), *"A problem on independent r-tuples"* (`https://users.renyi.hu/~p_erdos/1965-01.pdf`) — Original formulation of the Erdős Matching Conjecture.
  - **Pál Erdős and Tibor Gallai** (1959), *"On maximal paths and circuits of graphs"* (`https://doi.org/10.1007/bf02024498`) — Established the graph case $r = 2$.
  - **Daniel J. Kleitman** (1968), *"Maximal number of subsets of a finite set no k of which are pairwise disjoint"* (`https://doi.org/10.1016/s0021-9800(68)80050-x`) — Classical $n = 3r$ matching bound (formalized here via partition averaging in `kleitman_3r`, with `erdos_1020_r5_s2_n15` giving its direct $r = 5$ specialization $m(15, 5, 2) = 2{,}002$ as a previously established benchmark rather than a new mathematical result).
  - **Peter Frankl** (2012/2017), *"On the maximum number of edges in a hypergraph with given matching number"* (`https://arxiv.org/abs/1205.6847`) — Proved the diagonal link reduction to $D(r)$ and settled $r = 3$ (including $D(3) = 64$) for all admissible $n$.
  - **Peter Frankl** (2013), *"Improved bounds for Erdős' matching conjecture"* (`https://doi.org/10.1016/j.jcta.2013.01.008`) — Proved the large-$n$ bound and equality case for $n \ge (2s + 1)r - s$ (giving $n \ge 23$ for $(r, s) = (5, 2)$).
  - **Tomasz Łuczak and Katarzyna Mieczkowska** (2014), *"On Erdős' extremal problem on matchings in hypergraphs"* (`https://arxiv.org/abs/1202.4196`) — Kneser-graph 2-coloring connectivity and shift-uniqueness lifting (Fact 4, Lemma 5).
  - **Béla Bollobás, David E. Daykin, and Pál Erdős** (1976, `https://doi.org/10.1093/qmath/27.1.25`) and **Peter Frankl and Andrey Kupavskii** (2019, `https://arxiv.org/abs/1607.06126`) — Hilton–Milner matching stability family $\mathcal{H}^{(r)}(n, 2)$.
  - **Gyula O. H. Katona** (1972, `https://doi.org/10.1016/0095-8956(72)90054-8`) and **George N. Raney** (1960, `https://doi.org/10.1090/s0002-9947-1960-0114765-9`) — Circle-averaging method and cyclic-shift lemma.
  - **$r = 4$ / $D(4) = 385$ prior benchmarks:** **Jianfeng Hou, Caiyun Hu, and Xizhi Liu** (2026, `https://arxiv.org/abs/2605.26060`) settled $4$-uniform hypergraphs for large $s \ge 6{,}004$ (excluding $s = 2$); **O. Babanskyy** (2026, unrefereed GitHub preprint `https://github.com/aconsciousfractal/Four-Uniform-Erdos-Matching-Conjecture`) gave a computer-assisted proof claiming the $4$-uniform conjecture for all $s \ge 1$ including $D(4) = 385$. Here $D(4) = 385$ is proved unconditionally inside the pure Lean 4 kernel via 1 `rfl`-checked LP dual certificate without external solver certificates.
  - **Additional background references:** **P. Hall** (1935, `https://doi.org/10.1112/jlms/s1-10.37.26`, SDR theorem); **P. Erdős, C. Ko, and R. Rado** (1961, `https://doi.org/10.1093/qmath/12.1.313`, $s = 1$ intersecting case); **D. Gale** (1968, `https://doi.org/10.1016/s0021-9800(68)80039-0`, coordinatewise order; abstract only); **C. Sinz** (2005, `https://doi.org/10.1007/11564751_73`, sequential counter CNF encoding); **H. Huang, P.-S. Loh, and B. Sudakov** (2012, `https://doi.org/10.1017/s096354831100068x`, `https://arxiv.org/abs/1107.5544`, shifting/rainbow matching threshold); **P. Frankl and A. Kupavskii** (2022, `https://doi.org/10.1016/j.jctb.2022.08.002`, large-$s$ concentration bound; abstract/metadata only); **R. R. Martin and B. Patkós** (2025, `https://doi.org/10.1556/012.2025.04330`, `https://arxiv.org/abs/2404.12971`, $s = 3$ diagonal density bound); **M. Cao, H. Liu, and H. Zhang** (2026, `https://arxiv.org/abs/2608.19118`, linear range for large $s$; abstract only); **C. Chi, S. Sun, and Y. Wang** (2026, `https://arxiv.org/abs/2610.16203`, large-$s$ tail-probability bound; abstract only); and **J. Han, X. Liu, and J. Wang** (2026, `https://github.com/xliu2022/xliu2022.github.io`, $r = 5$ large-$n$ certificate repository; README consulted).
- **New results & formalization scope in this package:** Unconditional pure-kernel Lean 4 proofs of $D(5) = 2{,}366$ (11 LP certificates), $m(n, 5, 2)$ for all $n \ge 14$, full unshifted complete 2-star uniqueness for $r = 5, n \ge 16$ (via the all-$r$ cover-3 odd-cycle theorem and 13th LP certificate `dualCertR5J1B`, alongside pure-kernel proofs for $r = 2, 3$), all-$r$ Katona-cycle, Hilton–Milner gap/separation, and $J \ge r - 2$ slice bounds, Conjecture H refutations ($j = 1, r \ge 6$ and $j = 2, r \ge 8$), and the Raney–Star ($r \ge 4$) and linear-ramp ($r \ge 7$) fractional LP barriers.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.

## Prior Work and Antecedents

- **D.-A. Bence-Muk** (2026), *"The Erdős Matching Conjecture for families with no three pairwise disjoint edges: the cases r = 4, 5 and 6"* ([arXiv:2612.17085](https://arxiv.org/abs/2612.17085))
- **D.-A. Bence-Muk** (2026), *"The Erdős Matching Conjecture for families with no three pairwise disjoint edges: the cases r = 4, 5 and 6"* ([arXiv:2612.18564](https://arxiv.org/abs/2612.18564))
