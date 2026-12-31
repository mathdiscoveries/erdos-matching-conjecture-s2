# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic zero-float recomputation for the s = 2 Erdos Matching Conjecture manuscript: the constants and table values it emits, the two small board duals (`dualCertR2`, `dualCertR3`), the rank-one RUP proof (`rupProofEMC1`) and the Lean receipt counts. | Sections 1, 4, 7 | 2 s |
| `paper/figures/make_discovery_architecture.py` | Figure 1: what was found, how it was found, and how each part is proved. | not named in the text | 2 s |
| `paper/figures/make_hero_graphic.py` | Page-1 hero banner: four horizontal panels at 1:1 print scale. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib.

These files belong to the edition 2026-12-31-v9 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v10 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt-draft4.json`: the record as the Lean package here holds it. SHA-256 of the original: `c0519611697fe06f21eab3a566bf2c8b92079ebc4ea0d549126054acf6cdd954`; of this copy: `3afa949d31427e413f1d5438ed41f90deaa23072f9e5003edd5e0ddc09515426`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `33ebc77f1769e9985a0d0f0035d1437090d36e6a376d1a8109a9f62bbbfdcd08`; of this copy: `65b66f44684c81065530d9ec1451f0aa01f1bf5bc7ab8a3fb9326fe05fc2aa6b`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
