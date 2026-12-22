# Aspis V2-PIN-5R5 client source pin

I folded the candidate client changes pinned in [XCLIENT](XCLIENT.md) and [candidate.sha256](xclient/candidate.sha256) directly into the repository sources so a plain checkout builds the translatable client and reruns the `AspisV2Client` extraction with no overlay step. Four Rust source files changed while `Cargo.toml`, `Cargo.lock`, the verifier and pool SBF v3 binaries, the `V2-PIN-5` Aeneas translations, the wallet services, and the historical overlay directories remain unchanged in behaviour and pinned hashes.

## Folded source changes

In `crates/aspis-statement/src/poseidon24.rs`, the permutation expands the six additions in each column, uses explicit 10-word array literals instead of `core::array::from_fn`, and writes the deposit position shift count with an explicit `u32` type. In `crates/aspis-statement/src/pool_v1/f5w24_trace.rs`, `Trace24::zero` expands the 24-column and 3-column vector initialisers, `write_node_24` and `write_pair_leaf_24` return explicit 10-word array literals, `write_value_aux_24` indexes the three amounts directly, and `write_sentinels_24` becomes public so the client extraction root reaches it.

In `crates/aspis-r1-cost-probe/src/f5w24_prover.rs`, the packed coefficient decoders replace nested closures capturing one mutable cursor with explicit loops, the folded copy loop moves into `pack_folded`, tree allocations match `Option` explicitly, transcript rows 5 to 15 store the first error before breaking, and the callback and entropy boundaries move into `wallet_driver::run_callbacks` and `client_nonce::prove_f5w24_with_nonce_store` alongside `client_wallet` and `client_sentinel`. In `v2-browser-wallet/src/local_payment_v2.rs`, the wallet calls the typed pure helpers in `aspis_r1_cost_probe::f5w24_prover::client_wallet` for canonical digest decoding, per-event forest replay, anchor search, snapshot preparation, D1 salt derivation, conservation checks, and the pinned trace constructors, while keeping JSON parsing, RPC calls, error formatting, encryption, and the R4 canonicality wrappers in the wallet crate.

All six entries in [xclient/candidate.sha256](xclient/candidate.sha256) match the live workspace files directly, and all 46 client files match [pin11/folded-client.sha256](pin11/folded-client.sha256). The 124 other files in [pin7/pin7-sources.sha256](pin7/pin7-sources.sha256) and the seven other files in [pin5/pin5-prover-sources.sha256](pin5/pin5-prover-sources.sha256) remain byte-identical. Production builds omit the deterministic parity entry points; [pin11/bench_delta.py](pin11/bench_delta.py) applies the four-file test delta only to a disposable copy to reproduce [pin11/bench.sha256](pin11/bench.sha256).

## Measurements from the folded checkout

I copied the folded workspace to a fresh directory on `BUILD_HOST` and built every target directly with no overlay step inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with at most three build jobs. The recorded exit codes, wall times, peak RSS values, and swap counts appear in [pin11/runs.tsv](pin11/runs.tsv). All 19 recorded commands exited zero with zero swaps.

Clean SBF v3 rebuilds (`cargo-build-sbf 2.3.0`, `--tools-version v1.57 --arch v3 --offline -j 3 -- --locked`) produced verifier and Pool ELFs byte-identical to `V2-PIN-5`, and `v2_browser_wallet.js` matched `V2-PIN-5R4`. I also rebuilt all four `v2-wallet-service` binaries from the folded workspace. All digests are listed in [pin11/artifacts.tsv](pin11/artifacts.tsv).

| Artefact | Bytes | SHA-256 | Matches prior pin |
|---|---:|---|---|
| Verifier SBF v3 ELF (`aspis_r1_cost_probe_program.so`) | 1,761,064 | `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19` | `V2-PIN-5` |
| Pool SBF v3 ELF (`aspis_pool.so`) | 505,272 | `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765` | `V2-PIN-5` |
| CLI wallet (`wallet_v2`) | 2,882,872 | `9e88f5abc4e67a3da76bbc03c6e46d3b09bd326f6bd888759eafe3fe9b8c8042` | `V2-PIN-5R5` |
| Browser glue (`v2_browser_wallet.js`) | 50,799 | `2717c0717586bc3355d4d21a9564194168244571ee7475d3a11e3470f5e51691` | `V2-PIN-5R4` |
| Browser Wasm (`v2_browser_wallet_bg.wasm`) | 1,940,504 | `515e1d8af7dfd092ec92fbeeb4093e7c87ec2606da1404ca66c8a56c006300af` | `V2-PIN-5R5` |
| Test CLI (`bench-cli`) | 2,910,032 | `32beb307ee0c2ee4cc52fc9ee9d0d8038ba205edce2f910c07faba2c7265fc0d` | `V2-PIN-5R5` |
| Test Wasm (`bench_browser_wallet_bg.wasm`) | 1,957,770 | `1cf12053b08e4fcbc6549dab68ccde9ec5ac70db6ab5aac7c891bdc4d63f9ff7` | `V2-PIN-5R5` |

All 17 release unit tests in `v2-browser-wallet` passed (34.79 s warm after compile, peak RSS 114,360 KiB) and all 22 Node tests passed (3.99 s, peak RSS 151,736 KiB). I ran the signed LiteSVM suites for SOL and SPL with verification and settlement (including pool operations) in one transaction after proof staging. Each browser run reconciled both vaults (4,084 SOL units and 634 SPL units), audited 40 receipts and 176 relayer transactions, and found zero secret leaks and zero user public-key leaks. The CLI run covered a deposit, transfer, and withdrawal for each asset and passed all six negative checks.

| Signed run | Proof time range (s) | Suite wall (s) | Peak RSS (KiB) | Peak verification and settlement (CU) |
|---|---:|---:|---:|---:|
| [Browser, one thread](pin11/single.json) | 6.700–7.145 | 120.10 | 99,712 | 1,257,386 |
| [Browser, eight threads](pin11/parallel.json) | 2.640–3.030 | 87.01 | 101,584 | 1,261,506 |
| [CLI](pin11/cli.json) | 4.841–4.934 | 31.26 | 42,748 | 1,260,183 |

The peak transaction was the eight-thread SPL withdrawal with fee 37 at 1,261,506 CU, which leaves 38,494 CU below the 1,300,000 CU limit. On the [parity check](pin11/parity.json), the CLI reference and Chromium workers with 1, 2, 4, and 8 threads produced byte-identical 65,372-byte proofs matching `V2-PIN-5R3` and `V2-PIN-5R4` (`0c0b9676ab236f2edcd99fdcc7efc0fd14c749f0998973d7aa8f8aae926275d1`). The CLI reference ran in 10.316 s, and the Chromium trials ran in 7,560.07 ms, 4,847.43 ms, 3,230.36 ms, and 2,586.05 ms for 1, 2, 4, and 8 threads respectively.

## Direct client translation replay

Running the Charon and Aeneas recipe from [docs/v2-128/xclient](xclient/) directly on the folded `V2-PIN-5R5` sources with no overlay step reproduced every recorded output byte for byte. Charon finished in 51.50 s (peak RSS 851,376 KiB) with `has_errors=false`, 1,166 declarations, and normalised LLBC SHA-256 `9e6da398ac6527a4d38298ce079c4f385f7ed9c9b8d949f2a4194dc42813d4ca` ([pin11/inventory.log](pin11/inventory.log)). Aeneas finished in 426.45 s (peak RSS 4,357,060 KiB) with zero `sorry`, `axiom`, or `opaque` declarations ([pin11/boundaries.txt](pin11/boundaries.txt)) and reproduced all four Lean files in [xclient/raw.sha256](xclient/raw.sha256), including `AspisV2Client/Funs.lean` at `dd53cea737fcbf5d69d37506cb7166d2fb2ab2134fe8bfe9b5cf02dce7a83d6c` ([pin11/raw.sha256](pin11/raw.sha256)). The `V2-PIN-5` translations remain unchanged (`AspisV2/Funs.lean` `323ccaad`, `AspisV2Prover/Funs.lean` `6dd16b61`, `AspisV2Pool/Funs.lean` `5b6689ea`).

Target not yet established. Establishing more than 128 bits of classical security without grinding within 1,300,000 CU including pool operations requires formal proofs connecting these client operations to the model (including input validation, fresh entropy, stateful reservation and retry histories, worker coordination order, and adaptive observations), alongside the remaining campaign and hash-binding bounds and correspondence with compiled verification and settlement.

## Verification

I left `pin8/`, `pin9/`, `pin10/`, `xclient/`, `pin_check5.sh`, and `pin_check10.sh` untouched as historical records, and added [pin_check11.sh](pin_check11.sh) to verify the `V2-PIN-5R5` sources and receipts directly. After recording all outputs, I deleted the remote working directory (`target/`, `sbf-target/`, `charon-target/`, `emission/`, and `bench/`) on `BUILD_HOST`. From the repository root, run:

```bash
bash docs/v2-128/pin_check5.sh .
bash docs/v2-128/pin_check11.sh .
```

## Where this comes from

Branch `v2-128-client5r5`, branched from `128-bit` (`9e6eeb97730`), over base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. Receipts and manifests live under `docs/v2-128/pin11/` and are checked by [pin_check11.sh](pin_check11.sh).
