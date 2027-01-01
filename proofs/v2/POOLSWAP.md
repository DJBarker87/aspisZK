# Pool Poseidon2 from solmath-fields (full-swap candidate)

This note records a candidate change to the V2 Pool program in which the Pool's own width-24 Poseidon2 permutation is replaced by the permutation from the `solmath-fields` crate (`crates/solmath-fields`, imported unmodified from the 31 December release). I built the candidate on V2-PIN-9, measured its compute cost against PIN-9 with the same harness, checked its hashes against the old permutation, re-emitted the Pool translation with the crate included, and re-proved the Pool permutation's specification from the crate's own Lean proof. The change is meant to be rebased onto V2-PIN-10 before it can become part of a pin.

## The change

In `programs/aspis-pool/src/pair_forest_w24.rs`, the body of `permute24_pool` now reduces each of its 24 lanes with `solmath_fields::M31::reduce` (the remainder modulo p = 2<sup>31</sup> − 1), calls `solmath_fields::poseidon2::permute`, and copies the 24 results back. The Pool's sbox, linear layers, round functions and round-constant imports are no longer used and are removed. The crate enters the Pool as a path dependency; the Pool's `Cargo.lock` gains one package entry, which lists the crate's three Plonky3 development dependencies because cargo records them for path packages and `--locked` refuses a lock without them. The whole edit is produced by `poolswap/overlay_poolswap.py` from the PIN-9 tree, so nothing else in the Pool, the verifier or the wallet changes.

## Crate re-check

On the build host, inside capped scopes, I re-ran the crate's own checks on a copy identical to the committed crate. The seven tests pass, including the differential tests of M31 arithmetic and of Poseidon2 against Plonky3 0.6.1. Re-running `proofs/translate.sh` produced a translation identical to the committed `proofs/lean/SolmathFields`, and `proofs/check.sh` checked every proof with no `sorry`; `permute_correct` and the field-operation theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The crate's benchmark gives the following costs per call.

| Operation | overflow-checks off | overflow-checks on |
|---|---:|---:|
| M31 multiply | 2.9 | 2.9 |
| M31 multiply (Plonky3) | 12.7 | 12.7 |
| QM31 multiply | 72.2 | 68.2 |
| Quintic multiply | 155.6 | 195.4 |
| Decic multiply | 690.4 | 730.8 |
| Poseidon2 width 24 | 11,744 | 11,744 |
| Poseidon2 width 24 (Plonky3) | 35,743 | 38,317 |

## Equality with the Aspis reference permutation

The crate's mathematical permutation (`SolmathFields.Correct.permutation`) is the same function as the Aspis reference `permute24` that `funds11/Poseidon24Ref.lean` uses for the Pool. I proved this as `V2.PoolSwap.PoseidonEquiv.solmath_permutation_eq_permute24`, which states that for every state the two permutations agree lane by lane. The proof compares the crate's round-constant and diagonal tables with the Aspis parameter tables entry by entry and then follows the rounds. The reference definitions are restated in that file with text identical to `Poseidon24Ref.lean`. `PoseidonEquivRef.lean` proves the restated and pinned definitions equal one layer at a time, because a single `rfl` on `permute24` runs out of recursion budget: the recursive round functions compile to different auxiliary constants. Compiled against the pinned PIN-9 `Poseidon24Ref.lean` and its Pool translation, it gives `solmath_permutation_eq_funds11_permute24` and `solmath_permutation_eq_blockState`, which connect the crate permutation to the reference block permutation of the payment statement. All of these theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Compute cost against PIN-9

The Pool ELF grows from 313,712 to 319,408 bytes and keeps its 28 frame diagnostics. I ran the V2 lifecycle matrix against both ELFs with the PIN-9 verifier and harness. The swap leaves every payment case unchanged (identical compute, proof and return data in all sixteen cases) because the payment path does not call `permute24_pool`. Deposits and checkpoints, which hash with it, become much cheaper.

| Instruction (peak over the matrix) | PIN-9 | Full swap | Change |
|---|---:|---:|---:|
| SOL deposit | 750,392 | 322,281 | −428,111 |
| SPL deposit, worst case (bump 241) | 758,282 | 330,127 | −428,155 |
| SPL deposit, bump 254 | 753,775 | 325,629 | −428,146 |
| Checkpoint, SOL | 266,944 | 142,076 | −124,868 |
| Checkpoint, SPL worst case | 269,992 | 145,126 | −124,866 |
| Pool initialisation | 129,555 | 129,555 | 0 |
| Payment (ASQ2) | 1,182,497 | 1,182,497 | 0 |

A differential test runs the PIN-9 permutation verbatim beside the new one on edge states, unit impulses, 10,000 random canonical states and 1,000 random non-canonical states, and compares the five Poseidon24 statement primitives and the global root; every output is identical.

## Translation and proofs

I re-emitted the Pool translation with the PIN-9 recipe plus `--include solmath_fields`. The extern templates are unchanged, so no crate function appears as an opaque declaration or axiom, and each of the 43 crate items in the new `AspisV2Pool.Funs` is token-identical to the crate's own translation (`poolswap/compare_crate_bodies.py`). Re-running the same recipe on the unmodified PIN-9 tree reproduces the pinned Pool translation except for twelve `Source:` comment line numbers, because `f5w24_types.rs` moved by one line after the pinned translation was made.

The crate's proof is reused by a namespace rename (`poolswap/gen_pool_proofs.py`) that produces `CratePool.lean` and `PoseidonEquivPool.lean` against the Pool translation. On top of them, `PoolPermute.permute24_pool_crate` proves that the new `permute24_pool` succeeds on every input array, returns lanes below p, and returns the crate permutation of the input read modulo p. The swap version of `funds11/Poseidon24Ref.lean` is generated from the pinned file by `poolswap/gen_poseidon24ref_swap.py`: it deletes the lemmas about the removed kernels and proves `permute24_pool_spec` with its PIN-9 statement unchanged from `permute24_pool_crate` and the equality theorem, so every later theorem in that file is checked against the new translation as it stands.

Every compile was a single module (`lake env lean`, one thread, 8 GiB cap, no swap) in a fresh object directory holding only the new Pool translation, the crate files and the files above. The other 908 modules in the closure of `Poseidon24Ref` were read from another job's compiled cone. I checked that cone's sources against the PIN-9 replay selection digests (all 914 modules match), and kept its own Pool and `funds11` objects off the load path. Peak memory stayed below 5 GB throughout.

| Module | Result | Axioms of its headline theorems |
|---|---|---|
| `AspisV2Pool` Types, Funs and both extern files (full swap) | compiles, no axiom or opaque declaration | none declared |
| `CratePool` (`permute_correct` on the Pool translation) | compiles | `propext`, `Classical.choice`, `Quot.sound` |
| `PoolPermute` (`permute24_pool_crate`) | compiles | the same three |
| `PoseidonEquiv`, `PoseidonEquivPool` | compile | the same three |
| `PoseidonEquivRef`, against the pinned PIN-9 `Poseidon24Ref` | compiles | the same three |
| `funds11.EmptyRoots24` (pinned source) on the new Pool | compiles | the same three |
| `funds11.Poseidon24Ref`, full swap | compiles | the same three for `permute24_pool_spec`, the node, leaf, salt, note commitment and global-root specifications and the three append invariants |

The new `permute24_pool_spec` has the PIN-9 statement word for word, so anything above it that uses only the statement is unaffected. The lemmas removed with the old kernels (`reduce_u64_spec`, `reduce_u62_spec`, `m31_mul_spec`, `sbox5_pool_spec`, and the linear-layer and round specifications) are not used by any other module in the PIN-9 replay selection.

## What remains before this can become a pin

The candidate has to be rebased onto V2-PIN-10, whose Pool also changes its field reduction, and the ELF, matrix and translation steps repeated there. The Pool code headline (`pool8_code` in `nkrefine/Single8Code.lean`) has a closure of 1,968 modules, 299 of which depend on the Pool translation. Re-checking them, and recording that headline's axioms, needs the main-candidate replay with the new Pool translation, followed by its axiom audit. The Pool negative suite and the compute-ceiling check have to be re-run on the swapped ELF. When the crate is published, the recipe should pin the crates.io version and its `Cargo.lock` checksum in place of the path dependency at the recorded commit.

## Where this comes from

Branch `v2-128-fields`, directory `docs/v2-128/poolswap`: the overlay, the generators, the host scripts (`host/`), the Lean files and the receipts (`receipts/`, including the run table with exit status, wall time and peak memory for every step). Toolchain as for PIN-9: Charon 0.1.315, Aeneas 0d21a9ec, Lean 4.36.0-rc2, Rust nightly-2026-09-17, platform-tools v1.57 (sBPF v3).

| Artifact | SHA-256 |
|---|---|
| Pool ELF, PIN-9 (reproduced) | `6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a` |
| Pool ELF, full swap | `73ee0cbe286f899f82e6b38a9bd13e212b0b68f20f66d5aa94b545935c3c455e` |
| `AspisV2Pool/Funs.lean`, full swap | `0e967624086558b716e27905b2f75705baac1a3045489ef0328fc374e69a0349` |
| `AspisV2Pool/Types.lean`, full swap | `f65a8e5dceabfb3abdd0b90db915e57772efbf5f166f9076462471fa722b4b37` |
| `funds11/Poseidon24Ref.lean`, full swap | `ab055fb647f072f6d5a6047152e81ba8b0b64f7b6b0f5da18b413f9a3fb7c7ef` |
