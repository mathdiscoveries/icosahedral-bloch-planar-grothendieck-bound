# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation and verification script for icosahedral-bloch-planar-grothendieck-bound. | Sections 1, 6 | 2 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-26-v7 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `cc423e34388614bd290449feab85df99eedbe61b7d0371dd795c687b682967a7`; of this copy: `d1489894fb2061362f8cd3539d08094243df5098a1844d73df1f7b9e5218fdfe`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `c5fb168cea6eac51f610f95eaa5dc6f68fbe1f6ecfc764bfd16fc6cfd6627b57`; of this copy: `362362eedc175b8af51f2651e0b90c67c78bc67fe636a3d73b89884fad4da0f2`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `eb930f908f5ac2b28978030152e251e5b270416c2df1a30eddac3854d9bc9d9b`; of this copy: `470d14876363070b8dbb145f3ce13268080150ff41876dc2376baa0468cdce28`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `260c6a662858f37cb7e44d1da759d70dbfff51c04ee7a858b5c522f81fb76d4e`; of this copy: `d1489894fb2061362f8cd3539d08094243df5098a1844d73df1f7b9e5218fdfe`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals; a witness that the Lean receipt of this package lists as checked is marked `verified`; the original has `pending_replay` there. SHA-256 of the original: `66cf367a5bcffc58caa694a4c52f9745b3d88e508eb9c906eaec14b6dcd09521`; of this copy: `47cd3f704a665fd72c642ed1348ac4c39e72a19a02e83fca7ef48653230bc1aa`.
