# Aspis V2-PIN-5R4 client hardening

I hardened the wallet clients in response to two findings from [COUPLING13](COUPLING13.md). The wallet trace builders now reject any non-canonical field word before invoking the pinned trace constructors, and the browser worker omits the winning attempt index and all proving or step durations from the receipt it posts to the site. I left `programs/`, the verifier, the pool, the prover source covered by the Aeneas translation, the SBF binaries, and the proof format unchanged from [V2-PIN-5](V2-PIN-5.md) and [V2-PIN-5R3](V2-PIN-5R3.md).

## Builder canonicality

In [COUPLING13](COUPLING13.md#a-successful-return-with-a-noncanonical-entry), passing the raw modulus word \(p = 2^{31} - 1\) in lane zero of the nullifier key succeeded in both `build_transfer_trace_24` and `build_withdrawal_trace_24` and left two non-canonical cells in each trace even when statement validation passed. Because the wallet overlay keeps the pinned statement crate byte-identical, the [client overlay](pin9/overlay.py) layers [canonical validation wrappers](pin9/canonical_patch.rs) in `v2-browser-wallet/src/local_payment_v2.rs`, which both the CLI and WebAssembly wallets share.

The `parse_u32_field` and `parse_u32_value` helpers convert JSON integers through `u32::try_from` before checking `< p` or `< 2^30`, preventing silent truncation of 64-bit inputs. The `deployment24`, `opening24`, `output24`, and `prepare_24` functions use these helpers for asset identifiers, note values, and fees. On the browser WebAssembly entrypoints in `v2-browser-wallet/src/browser_flow_v2.rs`, `flow_deposit` validates deposit amounts through `validate_deposit_amount_u64`, and `flow_notes` and `flow_change` call `validate_browser_note_args` before decoding keys or constructing outputs.

Before invoking either pinned trace builder, `build_transfer_trace_24_canonical` and `build_withdrawal_trace_24_canonical` check every field word in the public statement, input witness (including `nullifier_key`, `salt`, `pair_leaf`, all 20 membership siblings, and all three super-root siblings), output witnesses, and live snapshot, verify that `second_occupied` is 0 or 1, and verify that the supplied `output_lane` matches the lane derived from the nullifier. After construction, both wrappers run `stmt.validate()` and `check_trace_canonical`, which checks column lengths and confirms every cell in the 24 state columns and three auxiliary columns is strictly below \(p\). The [boundary unit tests](pin9/canonical_tests.rs) exercise `0` and `p - 1` (accepted with canonical traces) alongside `p = 2^31 - 1`, `p + 1 = 2^31`, `u32::MAX`, `2^32`, and `2^32 + 1` (rejected across trace inputs, JSON parsers, browser helpers, and trace cells), as well as mismatched output lanes and `second_occupied = 2`. The parity [fixture](pin9/fixture.rs) also calls `build_transfer_trace_24_canonical`.

## Receipt minimisation

In V2-PIN-5R3, `web/flow-worker.js` posted `attempt`, `proof_seconds`, and `step_seconds` to the site's `flow-receipt` endpoint. The [overlay](pin9/overlay.py) removes those three fields from `receiptOutcome` while keeping them in the local `postMessage` and `ui` events that stay inside the browser. The [Node test](pin9/receipt.test.mjs) asserts that `receiptOutcome` omits the attempt index, durations, and secret or linking identifiers, and checks the exact fields passed to `fetch('flow-receipt', ...)`. The overlay also strengthens the receipt audit in `v2_wallet_e2e.py` to scan every retained receipt recursively for `attempt`, `proof_seconds`, `step_seconds`, `phase_ms`, `c1_ms`, `c2_ms`, and `folded_ms`. Across all 80 retained receipts from both browser runs (40 single-threaded and 40 parallel), the observed key set was limited to `journal`, `role`, `run`, `step`, and `outcome.{compute_units,error,ledger,ok,proof_bytes,provider_signatures,scanned,transactions_sent,verify_cu}`.

## Measurements

I ran the signed LiteSVM suites for SOL and SPL on `BUILD_HOST` with verification and settlement (including pool operations) in one transaction after proof staging, reusing the pinned `V2-PIN-5` ELFs and the unchanged `V2-PIN-5R3` service and simulator binaries. Each browser run covered three deposits and eight transfers or withdrawals, reconciled both vaults (4,084 SOL units and 634 SPL units), audited 40 receipts and 176 relayer transactions, and found zero secret leaks, zero off-device attempt or duration fields, and zero user public-key leaks. The CLI run covered a deposit, transfer, and withdrawal for each asset and passed all six negative checks.

| Signed run | Proof time range (s) | Suite wall (s) | Peak RSS (KiB) | Peak verification and settlement (CU) |
|---|---:|---:|---:|---:|
| [Browser, one thread](pin9/single.json) | 6.769–7.148 | 120.29 | 98,080 | 1,261,625 |
| [Browser, eight threads](pin9/parallel.json) | 2.521–2.942 | 87.32 | 100,848 | 1,261,755 |
| [CLI](pin9/cli.json) | 4.828–5.025 | 31.43 | 42,568 | 1,260,944 |

The peak transaction was the eight-thread SPL withdrawal with fee 37 at 1,261,755 CU, leaving 38,245 CU below the 1,300,000 CU limit. On the [parity check](pin9/parity.json), the CLI reference and Chromium workers with 1, 2, 4, and 8 threads produced byte-identical 65,372-byte proofs matching `V2-PIN-5R3` (`0c0b9676ab236f2edcd99fdcc7efc0fd14c749f0998973d7aa8f8aae926275d1`). The CLI reference ran in 9.554 s, and the Chromium trials ran in 7,143.52 ms, 4,547.63 ms, 3,008.95 ms, and 2,441.91 ms for 1, 2, 4, and 8 threads respectively. All 17 `v2-browser-wallet` release tests (15 existing plus two new canonicality tests) and all 22 Node tests (21 existing plus the receipt minimisation test, 3.373 s) passed. Every command in [runs.tsv](pin9/runs.tsv) ran in a `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scope with at most three build jobs and exited zero with zero swaps.

Target not yet established. The objective remains more than 128 bits of classical security without grinding within 1,300,000 CU including pool operations. These client checks harden input validation and remove explicit attempt counts and durations from `flow-receipt` posts, but they leave open the remaining prover-to-model coupling obligations noted in [COUPLING13](COUPLING13.md), repeated-reservation privacy analysis, concrete hash collision and zero-preimage bounds, shared campaign analysis, and correspondence with compiled verification and settlement.

## Sources and reproduction

This overlay targets branch `v2-128-client5r4` on top of [V2-PIN-5R3](V2-PIN-5R3.md) and the unified [R2 workspace](V2-PIN-5R2.md) reconstructed from base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. The verifier, pool, and prover translation hashes match `V2-PIN-5` (`323ccaad`, `5b6689ea`, `6dd16b61`), and `f5w24_prover.rs` is byte-identical to `V2-PIN-5R3` in both the production and test manifests. All binary hashes are recorded in [artifacts.tsv](pin9/artifacts.tsv).

| Item | SHA-256 |
|---|---|
| Verifier ELF | `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19` |
| Pool ELF | `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765` |
| CLI (`wallet_v2`) | `ce516e50e72072729610473ffc085b8270ca1d0618ca9369d24c39a4b4e5fe75` |
| Browser Wasm | `8288df0dbf8b2b7d8f77d44bc10558a21aea1650a5ebabdddc76fd2ed43352b9` |
| Parity proof | `0c0b9676ab236f2edcd99fdcc7efc0fd14c749f0998973d7aa8f8aae926275d1` |
| [Client manifest](pin9/client.sha256) | `72cff3d6c72e6c22d615e1743fc8e68f10e7a637c9cef377f861072cba37a6ad` |
| [Test manifest](pin9/bench.sha256) | `2e32af9504f203a0969df02ec31e877ac17adea3d957af179ae478bee0b453a5` |

From the repository root, run the pinned gates in order:

```bash
bash docs/v2-128/pin_check5.sh .
bash docs/v2-128/pin_check8.sh .
bash docs/v2-128/pin_check9.sh .
```

To reproduce the build and signed suites on `BUILD_HOST` using two clean copies of the R2 tree, Rust 1.94.1, stable WebAssembly with SIMD and bulk memory, wasm-bindgen 0.2.130, Node 26.13.1, and Playwright Chromium headless shell 1228:

```bash
bash docs/v2-128/pin9/reproduce.sh "$PRODUCTION_COPY" "$TEST_COPY" "$NEW_OUTPUT"
```
