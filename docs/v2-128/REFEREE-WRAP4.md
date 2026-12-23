# Independent referee audit of WRAP4 (`V2-PIN-5R8` and `AspisV2Wrap4`)

**Verdict: ACCEPT-WITH-FIXES.** The merged WRAP4 commits (`67bc8000ace` and `7ab18b18fe2`, merged at `918c7d92032`) resolve the `pin13` Registry and Upload ELF discrepancy, keep all changes in `V2-PIN-5R8` client-only apart from restoring `serde_json = "=1.0.150"`, enforce W3C Subresource Integrity on every worker WebAssembly fetch, and extend the Charon/Aeneas browser translation to 405 functions through `browser_payment_execute_24_host_with_mode`. Rebuilding all four Solana SBF v3 programs cleanly from the unified `V2-PIN-5R8` snapshot on `BUILD_HOST` reproduces every `V2-PIN-5` ELF hash byte-for-byte (`48502802...`, `72256713...`, `c0327271...`, and `aea11f3e...`, **measured**). Replaying `docs/v2-128/wrap4/emit_v2_wrap4.sh` reproduces the normalised LLBC (`d1f668ba...`), all four emitted Lean files, and `boundaries.txt` byte-for-byte with zero `sorry`, `axiom`, or `opaque` declarations (**measured**). Replaying `docs/v2-128/wrap4/check.sh` in a fresh object directory compiles all ten targets with zero swaps, zero duplicate `Running.olean` files on any `LEAN_PATH`, and a byte-identical `axioms.txt` across all 87 exported theorems (**measured**). The fixes requested are factual corrections to `docs/v2-128/WRAP4.md`, a copy-paste comment correction in `docs/v2-128/wrap4/Rel2RelBrowserV4.lean`, and explicit treatment of the remaining bare `await init();` calls in non-worker browser scripts (`v2-browser-wallet/web/page.js` and `v2-browser-wallet/web/provider-test.js`).

Target not yet established for the overall Aspis V2 contract of more than 128 bits of classical security without grinding and verification plus settlement in one Solana transaction within 1,300,000 compute units after proof staging. The missing obligations outside this browser wrapper are the soundness and prover-refinement closures (including discharging `discrepancy` in `SubmittedBound15`), formalising or closing the remaining JavaScript, WebAssembly, OPFS, and network boundary outside the Rust translation, and the open gates tracked in `docs/v2-128/`.

## 1. On-chain ELF drift resolution, Cargo diff, and harness checks

The only Cargo changes in commit `7ab18b18fe2` are reverting `serde_json` from `1.0.151` to `1.0.150` in `crates/aspis-wallet/Cargo.toml` (line 45) and `Cargo.lock` (**measured**). I streamed a clean `git archive HEAD` snapshot to `BUILD_HOST` and rebuilt all four Solana programs with `cargo-build-sbf 2.3.0 --tools-version v1.57 --arch v3 --offline -- --locked -j 3` inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes (**measured**):

| Program | Features | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Bytes | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---|
| `aspis_pool.so` | `v7-pair-forest-one-tx-candidate,r1-split-checkpoint` | 0 | 4.19 | 263,448 | 0 | 505,272 | `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765` |
| `aspis_r1_cost_probe_program.so` | `aspis` | 0 | 39.95 | 636,520 | 0 | 1,761,064 | `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19` |
| `aspis_registry.so` | default | 0 | 1.67 | 194,436 | 0 | 182,736 | `c032727193ee26424699825bb58fed11d8effa20329a7e8d4ceda112c5f9d9a3` |
| `aspis_upload.so` | default | 0 | 0.74 | 165,796 | 0 | 22,152 | `aea11f3ed74f50e4047b650ae880266ccd316df31057a4edcbb67a9e8b23f08c` |

Every binary matches the pinned `V2-PIN-5` hash and byte size. Checking `git show 38fca33f213^:crates/aspis-wallet/Cargo.toml` clarifies one minor detail in `docs/v2-128/WRAP4.md` line 9, because `serde_json = "=1.0.151"` was already present on line 47 before `38fca33f213`; removing `[workspace]` in `38fca33f213` pulled that existing pin into the root `Cargo.lock` and bumped `serde_json` from `1.0.150` to `1.0.151`.

Both `docs/v2-128/pin_check13.sh` (lines 387 to 424) and `docs/v2-128/pin_check14.sh` (lines 446 to 473), together with `v2-browser-wallet/v2_wallet_e2e.py` (lines 23 to 24 and 206 to 207) and `v2-browser-wallet/test_cli_wallet_v2.py` (lines 21 to 22 and 141), now assert all four on-chain ELF hashes. On the `HEAD` worktree, `bash docs/v2-128/pin_check5.sh .` passes (`38` passed, `0` failed) and `bash docs/v2-128/pin_check14.sh .` passes (`10` passed, `0` failed, **measured**). Running `docs/v2-128/pin_check13.sh` against a `git archive 67bc8000ace` snapshot passes 9 of 10 checks, failing only `pin_check5.sh` because the archive has no `.git` directory for verifying the base commit; running `pin_check13.sh` on `HEAD` fails the expected client-source and `Cargo.lock` checks because `7ab18b18fe2` advances those files to `V2-PIN-5R8`.

## 2. `V2-PIN-5R8` scope, behaviour preservation, and suites

Outside `docs/v2-128/`, the `serde_json` revert, and the web SRI edits, commit `7ab18b18fe2` modifies only `v2-browser-wallet/src/{browser_payment_v2,local_payment_v2,rpc_bridge}.rs`, `v2-browser-wallet/test/wasm-sri-v2.test.mjs`, `v2-browser-wallet/test_cli_wallet_v2.py`, and `v2-browser-wallet/v2_wallet_e2e.py` (**measured**). No `#[wasm_bindgen]` signature changed, so `v2_browser_wallet.js` remains byte-identical to `V2-PIN-5R6` and `V2-PIN-5R7` (`50,799` bytes, `2717c0717586bc3355d4d21a9564194168244571ee7475d3a11e3470f5e51691`). `docs/v2-128/pin14/bench_delta.py` applies cleanly to the 47-file `pin14/folded-client.sha256` set and reproduces `pin14/bench.sha256` (**measured**).

On `BUILD_HOST` inside capped scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `--offline`, `--locked`, `-j3`), `cargo +1.94.1 test -p v2-browser-wallet --release` exited `0` in `65.22` s (`542,408` KiB RSS, `0` swaps; `20 passed, 0 failed`), and `node --test v2-browser-wallet/test/*.mjs` exited `0` in `0.09` s (`60,016` KiB RSS, `0` swaps; `19 passed, 0 failed`, including `wasm-sri-v2.test.mjs`, **measured**). Inspecting the committed `pin14` receipts confirms the same 65,372-byte parity proof (`0c0b9676ab236f2edcd99fdcc7efc0fd14c749f0998973d7aa8f8aae926275d1`) across CLI (`9.666` s) and Chromium 1/2/4/8 threads (`7,062.36 / 4,664.26 / 2,990.01 / 2,421.10` ms), plus passing LiteSVM suites with peak compute units below `1,299,999` (`1,261,687` CLI with 6/6 negative checks, `1,271,618` single-thread, and `1,265,880` 8-thread) and zero leaks across 40 receipts and 176 relayer transactions (**measured** from receipts; live Chromium and LiteSVM suites were not rerun in this audit).

## 3. W3C Subresource Integrity audit

Computing base64-encoded SHA-256 digests directly from `docs/v2-128/pin14/artifacts.tsv` confirms both pinned SRI strings (**measured**):

- `v2_browser_wallet_bg.wasm` (`939c083d1af305d3c60260a74636d59f54e9e94b1ef83066fa539a005bfce115`) encodes to `sha256-k5wIPRrzBdPGAmCnRjbVn1Tp6Use+DBm+lOaAFv84RU=`, matching `WASM_INTEGRITY` in `v2-browser-wallet/web/flow-worker.js` line 34.
- `bench_browser_wallet_bg.wasm` (`820ad887ec2823ec1ebdd79fc7866023fe018b087dcf6c7d0ef98847d5662c7f`) encodes to `sha256-ggrYh+woI+wevdefx4ZgI/4Biwh9z2x9DvmIR9VmLH8=`, matching `BENCH_SRI` in `docs/v2-128/pin14/bench_delta.py` line 20.

Every worker enforces that pin: `flow-worker.js` line 37 passes `{integrity:WASM_INTEGRITY}` to `fetch('./pkg/v2_browser_wallet_bg.wasm', ...)`, `flow-worker.js` line 134, `guards-worker.js` line 10, and `worker.js` line 11 all call `init({module_or_path:await getWasmModule()})`, and `prove-subworker.js` line 31 receives the already compiled module from `flow-worker.js:createSabPool`. However, two non-worker scripts still call bare `await init();` without SRI: `v2-browser-wallet/web/page.js` at lines 117 (`flow_identity_from_seed` and `bridge_public`), 320 (deposit approval handler), and 362 (`bridge_verify`), and the harness file `v2-browser-wallet/web/provider-test.js` at line 5. `WRAP4.md` restricts its claim to worker fetches, so its wording holds literally, though routing `page.js` through `getWasmModule()` or noting those bare calls explicitly would close that gap in the browser load path.

## 4. Reproducibility of `AspisV2Wrap4`

I executed `docs/v2-128/wrap4/emit_v2_wrap4.sh` on the clean `git archive HEAD` snapshot on `BUILD_HOST` with the pinned `charon` (`57aa2359...`), `charon-driver` (`6a6552bc...`), and `aeneas` (`230ee9f0...`) binaries inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes (**measured**):

| Step | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Result |
|---|---:|---:|---:|---:|---|
| `charon` (cold target) | 0 | 93.12 | 726,604 | 0 | `405` functions, normalised LLBC `d1f668ba25303fc2a2bc64e56b508ff46e0e6731abbb1b7f4a1b45279a26c62d` |
| `aeneas` (`AspisV2Wrap4`) | 0 | 17.90 | 770,880 | 0 | Exact match to `docs/v2-128/wrap4/receipts/raw.sha256` and `boundaries.txt` |

All four emitted files (`Funs.lean`, `FunsExternal_Template.lean`, `Types.lean`, `TypesExternal_Template.lean`) and `boundaries.txt` (`sorry 0`, `axiom 0`, `opaque 0`) matched the committed receipts byte-for-byte. Both wired external files (`docs/v2-128/wrap4/AspisV2Wrap4/TypesExternal.lean` and `FunsExternal.lean`) declare zero axioms; `alloc.vec.Vec.pop` is defined constructively, and all remaining external declarations forward to pinned `V2-PIN-5` `AspisV2` (`323ccaad`) or `AspisV2Prover` (`6dd16b61`).

## 5. Theorem statements, satisfiability witness, and boundary assumptions

I read `docs/v2-128/wrap4/Wrap4Predicate.lean`, `Wrap4Witness.lean`, `Wrap4Audit.lean`, `Wrap4WitnessAudit.lean`, and the outermost definitions and headlines in `Rel2RelBrowserV4.lean` (lines 245 to 308 and 900 to 1881). `V2.Wrap4.privacy_browser_payment_execute_v2_ro_framed` (lines 1662 to 1763) and its host corollary `V2.Wrap4.privacy_browser_payment_execute_host_v2_ro_framed` (lines 1770 to 1872) satisfy the requested contract (**proved**):

- **Entry point.** `emittedBrowserExecuteFramedDrive` executes the unmodified emitted `AspisV2Wrap4.browser_payment_v2.browser_payment_execute_24_with_mode` for arbitrary `parallel : K → I → Bool`; the host corollary executes `browser_payment_execute_24_host_with_mode`, the exact translated entry called by `BrowserPayment::new` (`v2-browser-wallet/src/browser_payment_v2.rs:547`). In `emittedBrowserExecuteCall`, `driverOfRetry5` passes through `Retry5.Output` for both sequential and parallel modes (ignoring `sweep_host`, with `noopSweepHost` returning `.Err ()`), mirroring `WasmNonceStoreDriver` in `browser_payment_v2.rs:502`.
- **Live oracle and observable body.** `roDigest32At (H x z)` wires the live random oracle `H x z` into pinned `V2-PIN-5` `verify_unobserved`, tied to `wrap4StmtOfClient (st x j)`. The host corollary rewrites `HostDigest24` via `HostOracle (H x z)`. `observeBrowserExecuteFramed` returns the full `AS2REL01` body (`BrowserPaymentCore24.body`, dropping `_ranks`) and `attempt : Fin 8`, proved equal to `publicFrame24` when `hprep` supplies `mkPreparedCore (wrapReq x j) (wrap4StmtOfClient (st x j)) (ClientProof.trace (tr x j)) (wrapHints x j) (wrapCarrier x j)` and `hver` supplies `Wrap4ProofVerified`.
- **Bound.** Distinguishing advantage against `simulation e keys pay client` is bounded by `620901 / 10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)`. `privacy_browser_v4_bound_lt_2_neg_130` proves `620901 / 10^45 + 1 / 2^211 < 1 / 2^130` (**proved**), while `discrepancy` remains undischarged.
- **Satisfiability and `K`-indexed inputs.** `V2.Wrap4.Witness.wrap4ReceiptPasses_real_witness` carries over the WRAP3 witness on the pinned 65,372-byte `V2-PIN-5` withdrawal proof (`ae8c6915...`) via `iff.TopIff` and `iff.AcceptingFixture`, constructing `o_real` with zeroed ranks and `attempt = 0 < 8` and retaining `(hAlloc : VerifierAllocations)` (**proved**). Note that `env` is also freely `K`-indexed in `privacy_browser_payment_execute_v2_ro_framed` alongside `wrapReq`, `wrapHints`, `wrapCarrier`, `parallel`, and `bClient`, so callers must keep all six independent of secret key material.

Evaluating the five boundary assumptions listed in `docs/v2-128/WRAP4.md` lines 59 to 63:

1. **Stored-note encryption and `wrapCarrier`.** Treating AEAD/KEM note envelopes (`X-Wing` plus `ChaCha20-Poly1305`) and OPFS sealing as outside the Rust translation is standard and fair, although `WRAP4.md` line 59 overstates that the Lean theorem treats `wrapCarrier` as key-independent when the parameter type is `K`-indexed (as is `env`).
2. **OPFS nonce ledger durability and exclusive Web Lock.** Fair platform assumption. Checking `v2-browser-wallet/web/nonce.js` confirms write-ahead intent logging (`nonces.pending`), `file.flush()` after every `store` and `clear`, checksum/index validation, and a fail-closed `failed = true` latch on write errors. One minor wording mismatch: `WRAP4.md` names `nonces.bin` alone, whereas v2 writes reservations to `nonces.v2.bin` via `nonces.pending` and scans legacy `nonces.bin`.
3. **JavaScript worker dispatch, `demoRpcBridge`, and JSON serialisation.** Fair boundary assumption for code outside Rust, subject to the bare `await init();` sites remaining in `page.js` and `provider-test.js`.
4. **WebAssembly fetch integrity (SRI).** Fair assumption for workers given authentic HTTPS delivery of the HTML and worker script.
5. **`HostOracle (H x z)`.** Standard random-oracle identification tying `aspis_prover::host_hashv` (`sha2::Sha256`) to `H x z`.

## 6. Single-file Lean replay and `#print axioms` audit

Before replaying `docs/v2-128/wrap4/check.sh`, I checked every `LEAN_PATH` for duplicate `Running.olean` files: `lp_base` has `0`, `lp_vref` has `1` (`compose6/vref/lib/Running.olean`), and `lp_priv` has `1` (`arith/join/lib/Running.olean`). Replaying `check.sh` in a fresh object directory on `BUILD_HOST` with Lean `4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`) inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j1 -M7000` exited `0` on all ten targets with zero swaps (**measured**):

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 prefix |
|---|---:|---:|---:|---:|---|
| `AspisV2Wrap4/TypesExternal` | 0 | 1.56 | 1,494,772 | 0 | `b0b583c7` |
| `AspisV2Wrap4/Types` | 0 | 3.38 | 1,607,324 | 0 | `e0b79225` |
| `AspisV2Wrap4/FunsExternal` | 0 | 1.88 | 1,539,364 | 0 | `7c93b46b` |
| `AspisV2Wrap4/Funs` | 0 | 10.14 | 1,881,316 | 0 | `2f891f26` |
| `Wrap4Predicate` | 0 | 1.56 | 4,229,644 | 0 | `f135879e` |
| `Wrap4Witness` | 0 | 12.60 | 4,925,100 | 0 | `edff150d` |
| `Wrap4WitnessAudit` | 0 | 1.92 | 4,747,936 | 0 | `566eff92` |
| `Wrap4Step4` | 0 | 7.93 | 4,906,272 | 0 | `75b1428c` |
| `Rel2RelBrowserV4` | 0 | 9.72 | 4,940,676 | 0 | `0b77b231` |
| `Wrap4Audit` | 0 | 1.67 | 4,790,312 | 0 | `11ad6018` |

The freshly produced `axioms.txt` matched `docs/v2-128/wrap4/receipts/axioms.txt` byte-for-byte across all 87 exported theorems: 60 depend on standard Lean axioms only, 16 add `alloc.collections.TryReserveError` and `alloc.vec.Vec.try_reserve_exact`, 3 add the two `zeroize` declarations, 2 add `aspis_prover.host_hashv`, 1 adds `aspis_prover.host_hashv` plus the two `Vec` allocation declarations, and 5 inherit the pinned `V2-PIN-5` / `AspisV2Client` standard-library externals from `SubmittedBound15` (plus `aspis_prover.host_hashv` on the host corollaries). There are zero `sorryAx` and zero `AspisV2Wrap.*`, `AspisV2Wrap2.*`, `AspisV2Wrap3.*`, or `AspisV2Wrap4.*` axioms.

## 7. Required fixes

1. Correct six factual errors in `docs/v2-128/WRAP4.md`:
   - Line 9: commit `38fca33f213` removed `[workspace]` from `crates/aspis-wallet/Cargo.toml` and pulled the existing `serde_json = "=1.0.151"` pin (previously line 47) into the root `Cargo.lock`, rather than introducing that pin.
   - Line 17: `MAX_RPC_ACCOUNT_DATA_BYTES` is `1_000_000` (`v2-browser-wallet/src/local_payment_v2.rs:558`), not `1,048,576`.
   - Line 19: `PrepareHost24` (`v2-browser-wallet/src/local_payment_v2.rs:1283-1298`) abstracts `derive_bumps`, `encrypt_withdrawal_change`, and `encrypt_transfer_envelopes`, not loading owned accounts or reading a deposit cursor (account loading lives in `RpcBridgeTransport24`).
   - Line 20: `sweep_phase_dispatch_24` (`v2-browser-wallet/src/browser_payment_v2.rs:209`) accepts phases `{1, 2, 3}`, not `{0, 1}`.
   - Lines 27 and 59: add `env` to the list of freely `K`-indexed inputs in `privacy_browser_payment_execute_v2_ro_framed`, and state accurately that `wrapCarrier` is `K`-indexed in the Lean type rather than enforced key-independent.
   - Line 60: note that v2 writes nonce reservations to `nonces.v2.bin` via intent file `nonces.pending` while scanning legacy `nonces.bin`.
2. Update the docstring in `docs/v2-128/wrap4/Rel2RelBrowserV4.lean` lines 1459 and 1469 from `V2-PIN-5R7` and `Wrap3Witness.lean` to `V2-PIN-5R8` and `Wrap4Witness.lean`.
3. Route `v2-browser-wallet/web/page.js` (lines 117, 320, 362) through `getWasmModule()` (or document explicitly in `WRAP4.md` that `page.js` and the test harness `provider-test.js` still call bare `await init();` without SRI).

## Where this comes from

All checks ran from branch `v2-128-referee-wrap4` at merge commit `918c7d92032` (auditing `67bc8000ace` and `7ab18b18fe2`). The scratch workspace created on `BUILD_HOST` for the SBF rebuilds, Charon/Aeneas extraction, unit tests, and Lean replays was removed after capturing these measurements.
