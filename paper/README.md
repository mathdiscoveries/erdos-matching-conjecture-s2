# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic zero-float recomputation for the s = 2 Erdos Matching Conjecture manuscript: the constants and table values it emits, the two small board duals (`dualCertR2`, `dualCertR3`), the rank-one RUP proof (`rupProofEMC1`) and the Lean receipt counts. | Sections 1, 4, 7 | 2 s |
| `paper/figures/make_discovery_architecture.py` | Figure 1: what was found, how it was found, and how each part is proved. | not named in the text | 2 s |
| `paper/figures/make_hero_graphic.py` | Page-1 hero banner: four horizontal panels at 1:1 print scale. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

These files belong to the edition 2026-12-26-v9 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt-draft4.json`: the record as the Lean package here holds it. SHA-256 of the original: `c0519611697fe06f21eab3a566bf2c8b92079ebc4ea0d549126054acf6cdd954`; of this copy: `3afa949d31427e413f1d5438ed41f90deaa23072f9e5003edd5e0ddc09515426`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `33ebc77f1769e9985a0d0f0035d1437090d36e6a376d1a8109a9f62bbbfdcd08`; of this copy: `65b66f44684c81065530d9ec1451f0aa01f1bf5bc7ab8a3fb9326fe05fc2aa6b`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
