# Reproducing the Aspis V2 checks

The public reviewer script [`review-v2.sh`](review-v2.sh) runs the local integrity, deployed-ELF match, live Solana devnet receipt, proof, mutation, LiteSVM receipt, and manifest checks for Aspis V2 (`V2-PIN-5` on-chain and `V2-PIN-5R9` client). The script runs on macOS and Linux with stable Rust and Python 3.10 or newer, needs no Lean installation, no build host, no network access, and no secrets, and compiles a standalone native verifier ([`review/verify_v2/`](review/verify_v2/)) directly against `crates/aspis-core`, `crates/aspis-statement`, and `crates/aspis-r1-cost-probe` with zero external crates.

## Running the checks

Run the script from the repository root. Pass `--work DIR` to keep the Cargo build directory between invocations, or omit `--work` to use a temporary directory removed on exit.

```sh
bash docs/v2-128/review-v2.sh
bash docs/v2-128/review-v2.sh --sources
bash docs/v2-128/review-v2.sh --work /path/to/cache --sources
```

On macOS arm64 with Cargo `1.93.0`, Python `3.12.0`, and `-j2` (cold build, default mode), the recorded `review-v2.sh` output table is below.

```text
=== Summary (V2-PIN-5 / V2-PIN-5R9) ===
Check                                    Status      Time  Result
---------------------------------------- ------ ---------  ----------------------------------------
On-chain pin (pin_check5.sh)             PASS       0.15s  38 passed, 0 failed
Client pin (pin_check15.sh)              PASS       0.42s  10 passed, 0 failed
ELF hashes (pin5, pin15, devnet5)        PASS       0.05s  4 canonical ELFs + devnet5 ID-bound verifier match
Native verifier build (offline)          PASS      34.21s  offline release build (0 external crates)
Hashes, devnet5, receipts, mutations     PASS       0.32s  52 hashes, devnet5, receipts, 2 proofs, 80 mutations
--sources (Lean manifest & graph)        SKIP           -  -
Total                                    PASS      35.31s  commit cd51a5b652c
```

On the same run, `review/check.py` reported native host verification medians across `31` calls of `987 µs` for the transfer (`occ = 0`) and `736 µs` for the withdrawal (`occ = 1`), `80` rejected mutations (`24` statement and `56` proof), and `0.25 s` total native verifier runtime. On Linux with a user systemd session, `review-v2.sh` runs Cargo and Python inside a `systemd-run --user --scope` cgroup capped at `MemoryHigh=6G`, `MemoryMax=8G`, and `MemorySwapMax=0` (overridable via `MEMORY_HIGH` and `MEMORY_MAX`).

## What the default run checks

First, the script runs both version gates: [`pin_check5.sh`](pin_check5.sh) (`38/38` checks for the on-chain release) and [`pin_check15.sh`](pin_check15.sh) (`10/10` checks for the client release). Together, both gates verify the pinned base commit, historical manifests, SBF v3 ELF hashes, Charon and Aeneas Lean hashes, rank certificates, folded client source hashes, W3C Subresource Integrity enforcement on every worker and page WebAssembly load, extended browser-wrapper Lean receipts, and client build and runtime receipts.

Second, the script cross-checks the four pinned ELF hashes across [`pin5/pin5-elf.tsv`](pin5/pin5-elf.tsv), [`pin15/artifacts.tsv`](pin15/artifacts.tsv), and the bundled devnet receipt under [`review/verify_v2/devnet5/`](review/verify_v2/devnet5/): `aspis_r1_cost_probe_program.so` (`72256713...`, `1,761,064` bytes canonical; devnet ID-bound `99c17c09...`), `aspis_pool.so` (`48502802...`, `505,272` bytes), `aspis_registry.so` (`c0327271...`, `182,736` bytes), and `aspis_upload.so` (`aea11f3e...`, `22,152` bytes).

Next, the script compiles [`review/verify_v2/`](review/verify_v2/) offline with `--release --locked` and runs [`review/check.py`](review/check.py). The Python checker validates all `52` SHA-256 digests listed in [`review/SHA256SUMS`](review/SHA256SUMS), covering the recorded linked-chain binaries, the signed LiteSVM evidence files, the live devnet receipts and their bundled copies under `review/verify_v2/devnet5/`, the verifier and statement source files, root `Cargo.lock`, and the Lean replay manifests.

### Bundled live devnet receipt (`review/verify_v2/devnet5/`)

The subdirectory [`review/verify_v2/devnet5/`](review/verify_v2/devnet5/) holds byte-identical copies of [`DEVNET5.md`](DEVNET5.md), [`devnet5_evidence.json`](devnet5/devnet5_evidence.json), [`authorities_spl.json`](devnet5/authorities_spl.json), [`authorities_sol.json`](devnet5/authorities_sol.json), and the ELF match script [`check_id_binding.sh`](devnet5/check_id_binding.sh). `review/check.py` verifies byte equality against the originals, checks all four deployed program addresses on Solana devnet ([`aspis_registry`](https://explorer.solana.com/address/9YrmdX14pTYVCmdTbnFEF9bSpABYod2JNZ1Zo3RcijyP?cluster=devnet) `9YrmdX14pTYVCmdTbnFEF9bSpABYod2JNZ1Zo3RcijyP`, [`aspis_upload`](https://explorer.solana.com/address/DvVHkSfvYg8URQGEF8mhowRU22DVQNgJbD7LtCbQXC9y?cluster=devnet) `DvVHkSfvYg8URQGEF8mhowRU22DVQNgJbD7LtCbQXC9y`, [`aspis_pool`](https://explorer.solana.com/address/E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e?cluster=devnet) `E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e`, and [`aspis_r1_cost_probe_program`](https://explorer.solana.com/address/GqLmXAwZ8zkGCYdp1uWcoqwzphaZQnYQC9Rc7qLPtSfp?cluster=devnet) `GqLmXAwZ8zkGCYdp1uWcoqwzphaZQnYQC9Rc7qLPtSfp`), verifies that `check_id_binding.sh` embeds the pool, registry, and verifier addresses, checks frozen Registry V1 bindings and program hashes in both authority snapshots, validates the `8/8` live payment matrix (`solana-core 4.5.0`, `65,372`-byte proofs, `888`-byte return data, replay rejected, peak `1,263,744` CU on `SPL-withdrawal-fee37`, `+36,256` below `1,300,000`), validates the `12/12` on-chain negative rejections (`state_unchanged=true`), and checks exact lamport reconciliation (`0` diff, `0` open buffers).

### Recorded compute-unit and mutation receipts

After the hash and devnet checks, [`review/check.py`](review/check.py) validates every archived LiteSVM receipt against the strict `1,299,999`-CU limit (`1,300,000`-CU ceiling) and confirms every Pool ELF hash (`48502802...`), verifier ELF hash (`72256713...`), proof length (`65,372` bytes), proof digest, return-data hash, value-conservation equation, and negative or mutation count.

| Suite or phase | Peak CU (measured) | Headroom below `1,300,000` | Recorded result |
|---|---:|---:|---|
| `AS2I` pool init (worst probe) | `135,031` | `+1,164,969` | `10/10` probes |
| `AS2D` deposit (worst probe) | `762,865` | `+537,135` | SPL rollover `127`, prefunded |
| `AS2C` checkpoint (worst probe) | `272,224` | `+1,027,776` | prefunded max lanes and sequence |
| `ASQ2` genesis lifecycle matrix | `1,262,606` | `+37,394` | `8/8`, empty cache, replay unchanged |
| `ASQ2` standalone `f5w24_matrix` | `1,265,331` | `+34,669` | `8/8`, replay unchanged |
| `ASQ2` linked two-spend chain | `1,264,808` | `+35,192` | transfer `1,252,748`, withdrawal `1,264,808` |
| `ASQ2` worst-case CU probe | `1,274,148` | `+25,852` | `11/11` (`pool_rol127_wc_max_odd_prefunded`) |
| `V2-PIN-5R` wallet end-to-end | `1,268,398` | `+31,602` | `40` receipts, `176` txs, `0` leaks |
| `V2-PIN-5R` keeper checkpoints | `267,189` | `+1,032,811` | SOL and SPL, persisted HTTP `429`, `0` leaks |
| `V2-PIN-5R9` CLI wallet (`pin15`) | `1,260,682` | `+39,318` | SOL and SPL fee `37`, `6/6` negative checks |
| `V2-PIN-5R9` browser 1-thread / 8-thread (`pin15`) | `1,266,223` | `+33,777` | `1,263,294` / `1,266,223` CU, `0` leaks |
| Live devnet matrix (`solana-core 4.5.0`) | `1,263,744` | `+36,256` | `8/8` payments, `12/12` rejected attacks |

The negative and mutation receipts record `61/61` passes in `v2_record_negative_pin5.json`, `188/188` passes (`167` negative and `21` positive) in `v2_pin5_negative.json`, and `70/70` killed mutants (`11/11` `REF_M` and `3/3` forged proofs) in `v2_pin5_mutations.json`. In the committed linked-chain summary (`v2_pin5_chain_summary.json`), the descriptive `profile` text retains an older label while every ELF hash, binding, proof digest, and `ASPIS5F5` header matches `V2-PIN-5`; `review/check.py` validates the hashes and bindings directly.

Finally, [`review/verify_v2/src/main.rs`](review/verify_v2/src/main.rs) reads the two recorded linked-chain proofs and their `2,037`-byte statements from [`b3replay/chain-fixtures/`](b3replay/chain-fixtures/). The transfer spends deposit slot `0` (`occ = 0`, SHA-256 `8434fcae...`, `65,372` bytes), and the withdrawal spends the resulting change note in slot `1` (`occ = 1`, SHA-256 `ae8c6915...`, `65,372` bytes). The harness calls `aspis_r1_cost_probe::f5w24_one_tx::verify_unobserved` using a self-contained FIPS 180-4 SHA-256 backend, confirms both proofs pass, times `31` runs per proof, and checks rejection of `80` mutations (`40` per payment). Each payment tests `12` statement mutations (truncated statement, flipped magic, non-canonical `anchor_root` and afterstate root limbs equal to `P`, swapped statement, fee increment, `anchor_root` and `nullifier` increments, `output_lane` flip, `next_root` increment, `next_pair_index` increment, and `checkpoint_sequence` increment) and `28` proof mutations (truncated and extended length, `ASPIS5F4` downgrade header, variant tag and reserved header byte flips, semantic `c1_root`, `c2_root`, `mask_sum`, round-0 coefficient, and terminal-claim flips, out-of-domain endpoints, inactive evaluation, fold round `0`, folded root, fold round `1`, final evaluations, C1/C2/folded leaf openings, Merkle slots `0`/`1`/`2`, certificate, geometry first and last bytes, and non-canonical limbs equal to `P` in the out-of-domain endpoints and semantic `mask_sum`).

## Checking Lean sources with `--sources`

Passing `--sources` (or `--lean`) runs [`review/sources.py`](review/sources.py) offline without invoking Lean. The script runs `python3 -B docs/v2-128/replay/build_manifest.py --check`, verifies on-disk Lean source hashes and fixture pins in `SELECTION-V2.tsv`, checks headline declarations and acyclicity of the import graph in `HEADLINES.tsv`, and checks committed `#print axioms` logs against `ALLOWLIST.tsv`. Currently `review/sources.py` stops with a hash mismatch on `funds2.RuntimeRows24` (`docs/v2-128/funds2/RuntimeRows24.lean`: `4ca5e01e... != 90c0acf8...`) pending a replay manifest refresh after external unification.

## Scope

This bundle checks hashes, archived LiteSVM receipts, the bundled live devnet receipt, native host verification of two recorded 65,372-byte proofs, mutation rejection, and (with `--sources`) the Lean source manifest and import graph. Fresh Lean type checking, SBF ELF rebuilds (via `review/verify_v2/devnet5/check_id_binding.sh`), and live LiteSVM or Solana network execution run separately on a Linux build host. For the formal theorem status and the two remaining formal links in progress see [Coverage](COVERAGE-V2.md), and for every assumption used by the proofs see [Trust](TRUST-V2.md).

## Where this comes from

Base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` (`V2-PIN-5` on-chain, `V2-PIN-5R9` client). Entry point [`review-v2.sh`](review-v2.sh), supporting scripts and offline verifier under [`review/`](review/), bundled live devnet receipt under [`review/verify_v2/devnet5/`](review/verify_v2/devnet5/), recorded proofs under [`b3replay/chain-fixtures/`](b3replay/chain-fixtures/), client receipts under [`pin15/`](pin15/), and LiteSVM evidence under [`v2-pin5-evidence/`](v2-pin5-evidence/) and [`pin6/`](pin6/).
