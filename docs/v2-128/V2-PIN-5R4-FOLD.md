# Aspis V2-PIN-5R4 folded workspace

I applied the [V2-PIN-5R3](V2-PIN-5R3.md) and [V2-PIN-5R4](V2-PIN-5R4.md) client overlays directly to the repository sources so a plain checkout builds the hardened V2-PIN-5R4 wallet with no overlay step. Eight existing files changed and five new files entered `v2-browser-wallet/`, while `v2-wallet-service/`, `programs/`, `crates/aspis-core/`, `crates/aspis-statement/`, the translated prover prefix, and both historical overlay directories (`pin8/` and `pin9/`) remain unchanged.

## Folded changes and hash equivalence

Before modifying the repository, I reconstructed the pre-fold R2 client subset from [pin7/pin7-sources.sha256](pin7/pin7-sources.sha256), ran `pin9/overlay.py` (which invokes `pin8/overlay.py` first) in a temporary directory, and recorded all 46 output digests in [pin10/overlay-client.sha256](pin10/overlay-client.sha256). I then copied the 13 changed or added files into the repository, restored executable permissions on `v2-browser-wallet/demo_server_v2.py` and `v2-browser-wallet/v2_wallet_e2e.py`, and recorded the 46 resulting workspace digests in [pin10/folded-client.sha256](pin10/folded-client.sha256). Both manifests and [pin9/client.sha256](pin9/client.sha256) are byte-identical, with manifest SHA-256 `72cff3d6c72e6c22d615e1743fc8e68f10e7a637c9cef377f861072cba37a6ad`.

The eight updated files are `crates/aspis-r1-cost-probe/src/f5w24_prover.rs` (non-translated wallet wrapper at the end of the file only), `v2-browser-wallet/demo_server_v2.py`, `v2-browser-wallet/src/browser_flow_v2.rs`, `v2-browser-wallet/src/browser_payment_v2.rs`, `v2-browser-wallet/src/local_payment_v2.rs`, `v2-browser-wallet/web/flow-worker.js`, `v2-browser-wallet/web/page.js`, and `v2-browser-wallet/web/rpc_bridge.js`. The five added files are `v2-browser-wallet/src/bin/wallet_v2.rs`, `v2-browser-wallet/test_cli_wallet_v2.py`, `v2-browser-wallet/v2_wallet_e2e.py`, `v2-browser-wallet/web/nonce.js`, and `v2-browser-wallet/web/prove-subworker.js`. All 126 other files listed in [pin7/pin7-sources.sha256](pin7/pin7-sources.sha256) remain byte-identical to R2. Production builds omit the deterministic `check_fixed_master` and `parity_proof` test entry points, which [pin10/bench_delta.py](pin10/bench_delta.py) applies only to a disposable copy to reproduce [pin9/bench.sha256](pin9/bench.sha256) (46 files).

In `crates/aspis-r1-cost-probe/src/f5w24_prover.rs`, the first 74,425 bytes match the pre-fold R2 prefix byte for byte (`3fafa7735b38c9ae1cac886115a45d713bf5455d830ea30c6ca4d27ee027fe01`, recorded in [pin10/prover-prefix.sha256](pin10/prover-prefix.sha256)), the file holds exactly two copies of `prove_f5w24_with_master_seed`, `getrandom::fill(` appears exactly once more than in the prefix, and `check_fixed_master` is absent. All nine Aeneas prover input files in [pin5/pin5-prover-sources.sha256](pin5/pin5-prover-sources.sha256) match their pinned digests, and the 12 emitted Lean module hashes in [pin7/pin7-lean.sha256](pin7/pin7-lean.sha256) match [pin5/pin5-lean.sha256](pin5/pin5-lean.sha256), keeping `AspisV2Prover/Funs.lean` at `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8`.

## Measurements from the plain folded checkout

I copied the folded workspace to a fresh directory on `BUILD_HOST` and built every target directly with no overlay step, running each command in a `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scope with at most three build jobs. The recorded wall times, peak RSS values, and swap counts appear in [pin10/runs.tsv](pin10/runs.tsv). Every command exited zero with zero swaps, and peak RSS stayed at or below 642,656 KiB.

The release `wallet_v2` binary, the WebAssembly glue script, and the WebAssembly module matched [pin9/artifacts.tsv](pin9/artifacts.tsv) byte for byte. Clean SBF v3 rebuilds with `cargo-build-sbf 2.3.0` (`--tools-version v1.57 --arch v3 --offline -j 3 -- --locked`) produced byte-identical verifier and Pool ELFs matching [pin5/pin5-elf.tsv](pin5/pin5-elf.tsv) and [pin7/pin7-elf.tsv](pin7/pin7-elf.tsv). All digests are recorded in [pin10/artifacts.tsv](pin10/artifacts.tsv).

| Artefact | Bytes | SHA-256 | Matches prior pin |
|---|---:|---|---|
| Verifier SBF v3 ELF (`aspis_r1_cost_probe_program.so`) | 1,761,064 | `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19` | `V2-PIN-5` |
| Pool SBF v3 ELF (`aspis_pool.so`) | 505,272 | `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765` | `V2-PIN-5` |
| CLI wallet (`wallet_v2`) | 2,883,320 | `ce516e50e72072729610473ffc085b8270ca1d0618ca9369d24c39a4b4e5fe75` | `V2-PIN-5R4` |
| Browser glue (`v2_browser_wallet.js`) | 50,799 | `2717c0717586bc3355d4d21a9564194168244571ee7475d3a11e3470f5e51691` | `V2-PIN-5R4` |
| Browser Wasm (`v2_browser_wallet_bg.wasm`) | 1,939,656 | `8288df0dbf8b2b7d8f77d44bc10558a21aea1650a5ebabdddc76fd2ed43352b9` | `V2-PIN-5R4` |
| Test CLI (`bench-cli`) | 2,912,936 | `8f459ece204478a05e1fe965cced9539332cb6dfc69923d48bbcf45677cf7f0c` | Fold bench run |
| Test Wasm (`bench_browser_wallet_bg.wasm`) | 1,961,839 | `80067fcd869416a6f30397d3d10c82e0e17edc7a807ec0149cea64e886a79dc6` | Fold bench run |

All 17 release Rust unit tests in `v2-browser-wallet` passed in 1.77 s, and all 22 Node tests (`v2-browser-wallet/test/*.test.mjs`, `pin8/nonces.test.mjs`, and `pin9/receipt.test.mjs`) passed in 3.53 s. On the disposable test copy created by [pin10/bench_delta.py](pin10/bench_delta.py), the parity run in [pin10/parity.json](pin10/parity.json) produced a 65,372-byte proof matching `V2-PIN-5R3` and `V2-PIN-5R4` (`0c0b9676ab236f2edcd99fdcc7efc0fd14c749f0998973d7aa8f8aae926275d1`) across the CLI reference (`9.781 s`) and Chromium workers with 1, 2, 4, and 8 threads (`7,310.95 ms`, `4,634.06 ms`, `2,943.37 ms`, and `2,448.26 ms`). Because the on-chain programs, ELFs, and runtime client binaries are byte-identical to `V2-PIN-5R4`, I reused the signed LiteSVM evidence recorded in [V2-PIN-5R4](V2-PIN-5R4.md) (peak 1,261,755 CU for the eight-thread SPL fee-37 withdrawal in one transaction after staging) rather than repeating unchanged suites. After recording the outputs, I deleted `target/`, `sbf-target/`, `profile/`, `prod/`, and `bench/` on `BUILD_HOST`.

Target not yet established. Folding the overlays eliminates the build-time patching step and preserves the measured `V2-PIN-5R4` behaviour, but it leaves open the prover-to-model coupling obligations noted in [COUPLING13](COUPLING13.md), repeated-reservation privacy analysis, concrete hash collision and zero-preimage bounds, shared campaign analysis, and correspondence with compiled verification and settlement.

## Verification and historical overlays

I kept `pin8/`, `pin9/`, `docs/v2-128/wallet/`, `pin_check5.sh`, `pin_check7.sh`, `pin_check8.sh`, and `pin_check9.sh` untouched as historical records, and verified `pin8/inputs.sha256` and `pin9/inputs.sha256` still match. Because `pin_check7.sh`, `pin_check8.sh`, and `pin_check9.sh` hash pre-fold R2 sources and re-apply overlays, I added [pin_check10.sh](pin_check10.sh) to verify the folded workspace sources directly without running either overlay script. From the repository root, run:

```bash
bash docs/v2-128/pin_check5.sh .
bash docs/v2-128/pin_check10.sh .
```

To reproduce the parity proof on a separate disposable copy of the folded repository on `BUILD_HOST`, invoke `python3 -B docs/v2-128/pin10/bench_delta.py "$BENCH_COPY"` from the clean folded checkout (not from inside `$BENCH_COPY`), build `bench-cli` and the `wasm32-unknown-unknown` library with `wasm-bindgen`, and run `docs/v2-128/pin8/parity.py`.

## Where this comes from

Branch `v2-128-fold`, branched from `128-bit` (`191890c9208`), over base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. Manifests and build receipts live under `docs/v2-128/pin10/`, checked by [pin_check10.sh](pin_check10.sh).
