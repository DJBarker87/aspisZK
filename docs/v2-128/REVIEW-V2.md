# Reproducing the Aspis V2 checks

The reviewer script [`review-v2.sh`](review-v2.sh) runs the local integrity, proof, mutation, receipt, and manifest checks for Aspis V2 on the relocated `V2-PIN-5R` workspace crates ([`V2-PIN-5R.md`](V2-PIN-5R.md)). The script works on macOS and Linux with stable Rust and Python 3.10 or newer, requires no Lean installation, no build host, no network access, and no secrets, and compiles a standalone native verifier ([`review/verify_v2/`](review/verify_v2/)) against `crates/aspis-core`, `crates/aspis-statement`, and `crates/aspis-r1-cost-probe` with zero external crates.

## Running the checks

Run the script from the repository root. Pass `--work DIR` to keep the Cargo build directory between invocations, or omit `--work` to use a temporary directory removed on exit.

```sh
bash docs/v2-128/review-v2.sh
bash docs/v2-128/review-v2.sh --sources
bash docs/v2-128/review-v2.sh --work /path/to/cache --sources
```

On macOS arm64 with Cargo `1.93.0`, Python `3.12.0`, and `-j2`, the measured wall times are below.

| Mode | Pin gates | Native build | Hashes, receipts, proofs, mutations | `--sources` | Total wall time |
|---|---:|---:|---:|---:|---:|
| Default (cold build) | `0.39 s` | `33.20 s` | `0.19 s` | skipped | `33.92 s` |
| With `--sources` (warm build) | `0.33 s` | `0.04 s` | `0.17 s` | `25.00 s` | `25.69 s` |

On Linux with a user systemd session, `review-v2.sh` runs Cargo and Python inside a `systemd-run --user --scope` cgroup capped at `MemoryHigh=6G`, `MemoryMax=8G`, and `MemorySwapMax=0` (overridable via `MEMORY_HIGH` and `MEMORY_MAX`).

## What the default run checks

First, the script runs [`pin_check5.sh`](pin_check5.sh) (`38/38` checks) and [`pin_check6.sh`](pin_check6.sh) (`21/21` checks) to verify the pinned base commit, historical manifests, SBF v3 ELF hashes, Charon and Aeneas Lean hashes, rank certificates, relocated crate list, and wallet artefact leak scans.

Next, the script compiles [`review/verify_v2/`](review/verify_v2/) offline with `--release --locked` and runs [`review/check.py`](review/check.py). The Python checker validates all `36` SHA-256 digests listed in [`review/SHA256SUMS`](review/SHA256SUMS), covering the recorded linked-chain binaries, the `V2-PIN-5` and `V2-PIN-5R` LiteSVM evidence files, the relocated verifier and statement source files, root `Cargo.lock`, and the Lean replay manifests.

After the hash check, [`review/check.py`](review/check.py) replays the recorded LiteSVM receipts against the strict `1,299,999`-CU limit (`1,300,000`-CU ceiling) and confirms every Pool ELF hash (`48502802...`), verifier ELF hash (`72256713...`), proof length (`65,372` bytes), proof digest, return-data artefact hash, value-conservation equation, and negative or mutation count.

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

The negative and mutation receipts record `61/61` passes in `v2_record_negative_pin5.json`, `188/188` passes (`167` negative and `21` positive) in `v2_pin5_negative.json`, and `70/70` killed mutants (`11/11` `REF_M` and `3/3` forged proofs) in `v2_pin5_mutations.json`. In the committed linked-chain summary (`v2_pin5_chain_summary.json`), the descriptive `profile` field retains an older `V2-PIN-4` label string while its ELF hashes, bindings, proof digests, and `ASPIS5F5` headers are `V2-PIN-5`, as documented in [`B3REPLAY.md`](B3REPLAY.md); the receipt checker validates the hashes and bindings directly.

Finally, [`review/verify_v2/src/main.rs`](review/verify_v2/src/main.rs) reads the two recorded `V2-PIN-5` linked-chain proofs and their `2,037`-byte statements from [`b3replay/chain-fixtures/`](b3replay/chain-fixtures/). The transfer spends deposit slot `0` (`occ = 0`, SHA-256 `8434fcae...`, `65,372` bytes), and the withdrawal spends the resulting change note in slot `1` (`occ = 1`, SHA-256 `ae8c6915...`, `65,372` bytes). The harness calls `aspis_r1_cost_probe::f5w24_one_tx::verify_unobserved` using a self-contained FIPS 180-4 SHA-256 backend, checks both proofs pass, measures a host median across `31` runs (`619`–`675 µs` for the transfer and `564`–`571 µs` for the withdrawal on macOS arm64, `0.11 s` total including all mutations), and rejects `80` mutations (`40` per payment). Each payment tests `12` statement mutations (truncated statement, flipped magic, non-canonical `anchor_root` and afterstate root limbs equal to `P`, swapped statement, fee increment, `anchor_root` and `nullifier` increments, `output_lane` flip, `next_root` increment, `next_pair_index` increment, and `checkpoint_sequence` increment) and `28` proof mutations (truncated and extended length, `ASPIS5F4` downgrade header, variant tag and reserved header byte flips, semantic `c1_root`, `c2_root`, `mask_sum`, round-0 coefficient, and terminal-claim flips, out-of-domain endpoints, inactive evaluation, fold round `0`, folded root, fold round `1`, final evaluations, C1/C2/folded leaf openings, Merkle slots `0`/`1`/`2`, certificate, geometry first and last bytes, and non-canonical limbs equal to `P` in the out-of-domain endpoints and semantic `mask_sum`).

## Checking Lean sources with `--sources`

Passing `--sources` (or `--lean`) runs [`review/sources.py`](review/sources.py) without invoking Lean. The script executes `python3 -B docs/v2-128/replay/build_manifest.py --check`, which validates `SELECTION-MODEL4.tsv`, `SELECTION-MODEL5.tsv`, and `SELECTION-V2.tsv` (`1,505` compiled modules and `310` headlines), then independently verifies every on-disk Lean source hash (`1,115` files), `11` library pins, and `3` elaboration-time binary fixtures, checks that every headline declaration appears in its listed file, walks the on-disk import graph of all `310` headlines across `96` modules (`1,103` direct nodes and `162` external imports, confirming acyclicity and zero unresolved imports), and checks the committed `#print axioms` logs (`287/310` headlines logged, `287/287` matching `ALLOWLIST.tsv`, zero violations).

## Scope and open obligations

This bundle verifies hashes, archived LiteSVM receipts, native host verification of two recorded `V2-PIN-5` proofs, mutation rejection, and the Lean source manifest and import graph. Fresh Lean type checking, SBF ELF rebuilds, and live LiteSVM or Solana network execution require the dedicated build host and sit outside this script.

Target not yet established for the complete `V2-PIN-5` security contract of more than `128` bits of classical attack-work security without grinding within `1,300,000` CU in one Solana transaction after proof staging. In particular, the Lean replay manifest under [`replay/`](replay/) currently pins `V2-PIN-2` and `V2-PIN-3` Aeneas emissions (`AspisV2.Funs=fe9969cc`, `AspisV2Prover.Funs=4dced9af`, `AspisV2Pool.Funs=19acebaa`) rather than the `V2-PIN-5` and `V2-PIN-5R` emissions (`323ccaad`, `6dd16b61`, `5b6689ea`). The remaining formal and runtime obligations, including re-porting the invalidated packages onto `V2-PIN-5`, closing the campaign soundness and prover distribution links, and proving SBF compiler and Solana runtime correspondence, are tracked in [`V2-PIN-5.md`](V2-PIN-5.md), [`V2-PIN-5R.md`](V2-PIN-5R.md), and [`B3REPLAY.md`](B3REPLAY.md).

## Where this comes from

Branch `v2-128-review`, based on `e3ab2647673` (merging `V2-PIN-5R` over base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`). Entry point [`review-v2.sh`](review-v2.sh), supporting scripts and offline verifier under [`review/`](review/), recorded proofs under [`b3replay/chain-fixtures/`](b3replay/chain-fixtures/), and recorded LiteSVM evidence under [`v2-pin5-evidence/`](v2-pin5-evidence/) and [`pin6/`](pin6/).
