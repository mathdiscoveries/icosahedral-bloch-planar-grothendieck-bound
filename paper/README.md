# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation and verification script for icosahedral-bloch-planar-grothendieck-bound. | Sections 1, 6 | 2 s |
| `paper/figures/make_figures.py` | Generate publication-grade vector PDF figures (and hero.png) for draft3. | not named in the text | 4 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-21-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `cc423e34388614bd290449feab85df99eedbe61b7d0371dd795c687b682967a7`; of this copy: `b401fbb8fef13a9d15abdc457eadc7b9e5a55042f93e87cd9bea4446ae185677`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `c5fb168cea6eac51f610f95eaa5dc6f68fbe1f6ecfc764bfd16fc6cfd6627b57`; of this copy: `362362eedc175b8af51f2651e0b90c67c78bc67fe636a3d73b89884fad4da0f2`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `eb930f908f5ac2b28978030152e251e5b270416c2df1a30eddac3854d9bc9d9b`; of this copy: `470d14876363070b8dbb145f3ce13268080150ff41876dc2376baa0468cdce28`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `783da34807cbeb261dd7796c30fc4ab217ba802a3660ebae29a20bbcb69360b4`; of this copy: `b401fbb8fef13a9d15abdc457eadc7b9e5a55042f93e87cd9bea4446ae185677`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `5d75ce2043542642282b7ca32b9532c905b67c1a5ac36fecf905c7a3d2c35f8b`; of this copy: `30b78d89c66e3cc99fa2616b9d667d608f6e09cdfd85d5ad6d8231d33736d215`.
