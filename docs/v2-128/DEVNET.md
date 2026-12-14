# Devnet preparation and local Agave 4.4.2 rehearsal for Aspis V2 (`F5H-A2T`)

I built a real JSON-RPC client, a width-24 pool lifecycle overlay, and a lamport recovery tool for the binary-tree Aspis V2 variant `F5H-A2T` (57,842-byte proofs, 1,241,977 CU peak in LiteSVM as reported in [ARITY.md](ARITY.md)), and rehearsed the complete payment matrix and recovery flow on a local Agave 4.4.2 validator on `BUILD_USER@BUILD_HOST`. Every payment in the eight-case matrix (SOL and SPL, transfer and withdrawal, fee 0 and fee 37) settled in one Transaction V1 transaction under the 1,299,999 CU limit, with a measured peak of **1,240,137 CU** on the fee-37 SPL withdrawal (leaving **59,863 CU** below 1,300,000 CU), all **12/12** on-chain negative and replay transactions failed without mutating any protected account, and the recovery script closed every deployed upgradeable program and test account to reclaim **15.757945 SOL** at the local validator's legacy rent rate of 6,960 lamports per byte. Scaling the measured rent ledger to live devnet's verified rent rate of 2,575 lamports per byte gives an estimated peak funding requirement of **9.841703 SOL** when deploying all four programs fresh (or **9.311326 SOL** when reusing the existing devnet registry and upload programs), with **5.889134 SOL** (or **5.360666 SOL**) returned by the recovery script after the transient deploy buffer and staging accounts drain, leaving **0.400069 SOL** (or **0.398159 SOL**) in unrecoverable PDA rent, unwithdrawn vault principal, and transaction fees. No transaction was sent to devnet or mainnet during this work; devnet execution remains gated behind `--allow-devnet` until funding and the lead's instruction arrive.

Target not yet established. Overall classical security above 128 bits without grinding still requires closing adaptive pre-OOD list binding, a V2 joint candidate-list theorem for `C1`, an effective V2 extractor with concrete running time and abort budget, shared-oracle adaptive transcript transport, accepted-run source refinement, a uniform rank-drop probability bound and adaptive zero-knowledge simulation beyond fixed-challenge rank guards, and an assessment of SHA-256 tree collision resistance above 2¹²⁸.

Every quantitative figure below is labelled as measured, proved, or estimated.

## 1. Architecture of the real-RPC client and width-24 pool lifecycle

The LiteSVM harness in [ARITY.md](ARITY.md) injected initialised pool accounts directly into memory and only executed the terminal spend instruction `ASQ2` on-chain. Executing `F5H-A2T` over real JSON-RPC requires creating every account through signed Solana transactions, so [devnet/w24_lifecycle.py](devnet/w24_lifecycle.py) adds three width-24 lifecycle instructions to `aspis-pool` without modifying `ASQ2` or the verifier binary format:

- `AS2I` initialises a width-24 pair-forest master account (384 bytes), all eight lane accounts (848 bytes each), and either the native SOL vault PDA (0 bytes) or the legacy SPL token vault PDA (165 bytes).
- `AS2D` appends a width-24 Poseidon2 note commitment to its deterministic lane, initialises or updates that lane's 5,184-byte `ASP2` root-history page, and transfers the deposited SOL or SPL tokens into the vault.
- `AS2C` hashes all eight lane roots under the width-24 Poseidon2 domain tag and creates or advances the 200-byte checkpoint account.

Each of these three handlers ports every validation check from the release `programs/aspis-pool/src/pair_forest.rs` path, with inline file-and-line citations to the release code in [devnet/w24_lifecycle.py](devnet/w24_lifecycle.py). Because `process_pair_forest_deposit_w24` and `process_pair_forest_checkpoint_w24` initially exceeded the 4,096-byte SBF stack frame bound when compiled, I extracted `#[inline(never)]` helpers and boxed the 848-byte lane encoding and `[Digest24; 8]` array so that `aspis_pool.so` (475,624 bytes, SHA-256 `43216fca8dec573a795cb68a531cf626fb771ed34406d2b97d5840282056eb83`) compiles with **28** SBF v3 frame diagnostics and zero diagnostics in `pair_forest_w24`. Before running over RPC, I exercised every ported check with the signed LiteSVM suite [devnet/w24_lifecycle_negative.rs](devnet/w24_lifecycle_negative.rs), which passed **40/40** tests (**31** single-condition negative rejections verified with `state_unchanged = true` and **9** positive controls; [w24-lifecycle-negative.json](devnet-evidence/w24-lifecycle-negative.json), measured), and re-ran the existing **48/48** `F5H-A2T` negative and root-history rollover suite (`f5h_negative`) against the new `aspis_pool.so` ELF, confirming zero regressions ([f5h-negative-regression.json](devnet-evidence/f5h-negative-regression.json), measured).

The real-RPC client consists of a Python orchestrator ([devnet/run_v2_rpc.py](devnet/run_v2_rpc.py)), a compiled Rust helper ([devnet/v2_rpc_helper.rs](devnet/v2_rpc_helper.rs)) that constructs Transaction V1 wire messages and generates `F5H-A2T` proofs, and a standalone recovery script ([devnet/recover.py](devnet/recover.py)). Every deployed program is created with a fresh program keypair and an explicit upgrade authority passed by file path, and the client never finalises any program. Because `aspis-registry` V2 rejects upgradeable programs whose upgrade authority is non-null, the client registers the fresh upgradeable verifier through the frozen V1 registry lifecycle (`Initialize`, `Schedule`, wait for activation slot, `Activate`, `Freeze`), setting `POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY` while leaving `POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT` clear. Both `aspis-pool` and the verifier adapter `r1_pool_adapter_w24.rs` enforce the full V1 registry and frozen-authority checks on that path. Because `r1_pool_adapter_w24.rs` binds `ASPIS_R1_POOL_PROGRAM_ID` and `ASPIS_R1_REGISTRY_PROGRAM_ID` at compile time via `option_env!`, `run_v2_rpc.py` performs an incremental sBPF v3 rebuild of `aspis_r1_cost_probe_program.so` bound to the freshly generated pool and registry addresses before deploying it.

For each payment case, the client creates a 58,690-byte proof staging account (848-byte `ASUP` upload header plus 57,842-byte `F5H-A2T` proof) and a 1,768-byte verifier checkpoint account (`vcheck`), uploads the staged proof through **16** parallel Transaction V1 write transactions of up to 4,029 wire bytes each (17 staging transactions in total including account creation), settles verification and pool state transition in **one** Transaction V1 transaction with compute limit `1,299,999`, verifies exact return data length (888 bytes), SHA-256 return data digest, and vault, destination, and fee-payout deltas, then replays the transaction to verify nullifier rejection, and finally closes both staging accounts to reclaim their rent immediately before starting the next case.

## 2. Local Agave 4.4.2 validator parity with live devnet

I rehearsed on `solana-test-validator` from the Agave `4.4.2` toolchain on `BUILD_USER@BUILD_HOST`, launched by [devnet/start_local_validator.sh](devnet/start_local_validator.sh). Before launching, I queried live devnet (`https://api.devnet.solana.com`, read-only) on 14 December 2026 (`solana-core 4.5.0`) and dumped its complete 290-feature set (260 active, 30 inactive). Because `solana-test-validator` activates all known features by default, `start_local_validator.sh` passes `--deactivate-feature` for every one of the 30 devnet-inactive features so that the local validator matches devnet's active feature set ([feature_diff_devnet_vs_local.json](devnet-evidence/feature_diff_devnet_vs_local.json), measured):

- **Active locally but inactive on devnet:** **0** features.
- **Inactive on both local validator and devnet:** **30** features (including CPI nesting raise SIMD-0268, Loader-v4 SIMD-0167, `blake3` syscall, `remaining_compute_units` syscall, and `SBPFv0` disablement).
- **Active on devnet but inactive locally:** **1** feature, namely `A1pengvuM6JEcyNuTnMqepBKhwHE3N6PmUrdATGawhJS` (SIMD-0326 Alpenglow consensus), which does not exist in Agave `4.4.2` and affects block consensus rather than sBPF VM execution or compute-unit metering.

Every sBPF v3, Transaction V1, SHA-256 syscall, compute-budget, and Loader-v3 feature active on devnet was active on the local validator, including `EnableSbpFv3` (`C816...`), `SIMD-0177` / `SIMD-0385` Transaction V1 (`4,096`-byte wire limit), and `SIMD-0433` (Loader-v3 ProgramData sized to exact ELF length plus 45-byte header). One economic difference remained between the local validator and live devnet because `SIMD-0437-3` (which lowers rent from 6,960 to 2,575 lamports per byte) was active at genesis slot 0 on the local validator, where Agave `4.4.2` keeps the genesis rent rate of 6,960 lamports per byte unless the feature transitions across an epoch boundary. Consequently, the local rehearsal paid 6,960 lamports per byte, and all devnet SOL figures in Section 5 are computed by scaling the exact measured account sizes from the rehearsal rent ledger to live devnet's read-only `getMinimumBalanceForRentExemption` quotes (verified exact to the lamport against `(space + 128) × 2,575` for all 22 distinct account sizes).

## 3. Eight-payment matrix and comparison with LiteSVM

In the completed local rehearsal (`run2`, wall time 12 min 59 s, peak RSS 5,013,152 KiB, zero swap), the client deployed all four fresh upgradeable programs (`aspis_registry`, `aspis_upload`, `aspis_pool_w24`, and `aspis_verifier_f5h_a2t`), initialised both pools, provisioned all eight lanes per pool via real `AS2D` deposits (four 50-unit spend notes plus five 1-unit lane-provisioning deposits for SOL, and the corresponding SPL deposits so that every lane's root-history page 0 existed and every payment ran in `SamePage` mode like [arity.csv](arity.csv)), published one checkpoint per pool, and executed all eight payments ([matrix_rpc.json](devnet-evidence/matrix_rpc.json), [cu_comparison.csv](devnet-evidence/cu_comparison.csv), measured).

| Case | Proof bytes | Staging txs / time (s) | Settle tx bytes | LiteSVM CU (`arity.csv`, measured) | Agave 4.4.2 RPC CU (measured) | Delta (RPC − LiteSVM) | Headroom below 1,300,000 CU | Replay rejected |
|---|---:|---|---:|---:|---:|---:|---:|---|
| `SPL-transfer-fee0` | 57,842 | 17 / 0.549 | 1,462 | 1,218,282 | 1,217,816 | −466 | 82,184 | yes (`0x41532026`) |
| `SPL-transfer-fee37` | 57,842 | 17 / 0.546 | 1,627 | 1,229,580 | 1,226,061 | −3,519 | 73,939 | yes (`0x41532026`) |
| `SPL-withdrawal-fee0` | 57,842 | 17 / 0.587 | 1,627 | 1,230,302 | 1,222,619 | −7,683 | 77,381 | yes (`0x41532026`) |
| `SPL-withdrawal-fee37` | 57,842 | 17 / 0.565 | 1,660 | **1,241,977** | **1,240,137** | **−1,840** | **59,863** | yes (`0x41532026`) |
| `SOL-transfer-fee0` | 57,842 | 17 / 0.524 | 1,462 | 1,221,693 | 1,219,998 | −1,695 | 80,002 | yes (`0x41532026`) |
| `SOL-transfer-fee37` | 57,842 | 17 / 0.545 | 1,528 | 1,223,086 | 1,222,055 | −1,031 | 77,945 | yes (`0x41532026`) |
| `SOL-withdrawal-fee0` | 57,842 | 17 / 0.561 | 1,528 | 1,223,494 | 1,223,105 | −389 | 76,895 | yes (`0x41532026`) |
| `SOL-withdrawal-fee37` | 57,842 | 17 / 0.561 | 1,561 | 1,224,979 | 1,221,214 | −3,765 | 78,786 | yes (`0x41532026`) |

Every one of the eight settlement transactions consumed fewer compute units on Agave `4.4.2` RPC than in the LiteSVM `0.16.0` benchmark, by between **389 CU** and **7,683 CU** (mean difference **−2,549 CU**, peak difference **−1,840 CU**). Two concrete mechanisms explain both the downward shift and the case-by-case spread:

1. **V1 versus V2 registry branch in `r1_pool_adapter_w24.rs`.** The LiteSVM matrix in [arity.csv](arity.csv) executes the V2 immutable-deployment branch, whereas the real-RPC rehearsal deploys upgradeable programs and executes the frozen V1 registry branch (`POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT` clear). In [HARDEN.md](HARDEN.md) (`f5h_negative`), switching from V2 to V1 registry saves **3,366 CU** on the identical statement and proof because the adapter skips two `create_program_address` PDA derivations for Loader-v3 `ProgramData` accounts and decodes smaller V1 registry layouts.
2. **Per-proof binary Merkle sibling-merge variance.** Fresh pool, vault, and note addresses in the RPC rehearsal produce distinct public statements and therefore distinct Fiat-Shamir 17-query index sets in the three 24-level binary Merkle trees. Depending on how many queried indices share ancestor nodes in the binary trees, the batched verifier performs slightly more or fewer `sol_sha256` parent calls (up to the proved worst-case cap of 1,216 calls, versus 1,171–1,192 measured on the LiteSVM fixtures). Each saved or added binary parent SHA-256 call shifts compute cost by roughly 300–400 CU, producing a ±3,000–4,500 CU spread around the −3,366 CU registry offset.

All eight settlement transactions fit comfortably within Transaction V1 wire limits (1,462 to 1,660 bytes against the 4,096-byte cap), and parallel proof staging completed in **0.524 to 0.587 seconds** per payment locally (16 concurrent write transactions of up to 4,029 bytes each, plus 1 account-creation transaction). Every transaction signature and 888-byte return-data SHA-256 digest is recorded in [matrix_rpc.json](devnet-evidence/matrix_rpc.json) and [cu_comparison.csv](devnet-evidence/cu_comparison.csv).

## 4. On-chain negative and replay rejections

The real-RPC client executed **12** on-chain negative transactions with `skipPreflight = true` so that each rejection was processed by the validator, recorded on-chain with a signature and compute-unit count, and checked against pre-transaction and post-transaction snapshots of all nine protected accounts (master, checkpoint, lane, root-history page, nullifier marker, vault, destination, wrong destination, and fee payout; [negative_rpc.json](devnet-evidence/negative_rpc.json), measured):

- **Replayed payment / reused nullifier (8/8 cases):** Submitting every settled payment a second time with a distinct compute-unit limit (`1,299,998`) failed with `Custom(1095966758)` (`0x41532026`, nullifier marker already spent) in 20,004 to 36,379 CU, with `state_unchanged = true`.
- **Wrong withdrawal destination (`SPL-withdrawal-fee37` and `SOL-withdrawal-fee37`):** Substituting an alternate recipient account while keeping the valid staged proof failed inside the verifier/pool binding check with `InvalidInstructionData` in 532,632 CU (SPL) and 523,617 CU (SOL), with `state_unchanged = true`.
- **Altered proof (`SPL-withdrawal-fee37` and `SOL-withdrawal-fee37`):** Flipping a single byte inside the staged 57,842-byte proof via `aspis-upload` before attempting settlement failed with `InvalidInstructionData` in 532,535 CU (SPL) and 523,558 CU (SOL), with `state_unchanged = true`, after which the client restored the flipped byte and settled the valid payment cleanly.

## 5. Recovery verification and devnet SOL budget

The recovery script [devnet/recover.py](devnet/recover.py) reads the crash-safe ledger `rent_ledger.json`, closes any unclosed staging and `vcheck` accounts, sweeps every throwaway test SOL account, burns any remaining test SPL tokens and closes all four test SPL token accounts, closes any open deploy buffers belonging to the authority, closes every deployed upgradeable program in reverse order via `solana program close --bypass-warning`, and verifies via `solana program show --buffers` that zero open buffers remain. I verified `recover.py` in two scenarios on the local validator:

1. **Interrupted crash recovery (`run1`, measured):** After an early rehearsal failed during V1 registry scheduling (before fixing the activation-slot lead window), `recover.py` reclaimed **15.663965 SOL** across all four deployed programs and test accounts with zero open buffers remaining.
2. **Completed full-matrix recovery (`run2`, measured):** Starting from 50.000000 SOL, the authority/payer ended at 49.128917 SOL after `recover.py` reclaimed **15,757,944,640 lamports (15.757945 SOL)**, giving a total net spend of **871,083,400 lamports (0.871083 SOL)**. Reconciling every single lamport against the on-chain account sizes uncovered a 160-byte underestimate in the rehearsal ledger's recorded size for the eight nullifier marker PDAs (recorded as 48 bytes instead of `POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES = 208` bytes, a difference of 8 × 160 × 6,960 = 8,908,800 lamports) and an empty JSON `signature` field from `solana program close --output json`. Both bugs are fixed in [devnet/run_v2_rpc.py](devnet/run_v2_rpc.py) and [devnet/recover.py](devnet/recover.py). With the exact 208-byte marker size, the local rehearsal's 871,083,400-lamport net spend reconciles with **0 lamports** of discrepancy, consisting of 743,042,640 lamports across 51 unrecoverable PDAs and the test mint, 4,565,760 lamports across the four closed 36-byte Loader-v3 program accounts, 111,000,000 lamports of unwithdrawn SOL principal remaining in the native vault (205,000,000 deposited minus 94,000,000 withdrawn or fee-paid and swept back), and 12,475,000 lamports in transaction fees across 2,495 total signatures (2,239 deploy signatures and 256 setup, staging, matrix, negative, and recovery signatures).

The table below gives the exact measured local figures at 6,960 lamports per byte alongside the estimated live devnet SOL budget at 2,575 lamports per byte (using the live read-only devnet `getMinimumBalanceForRentExemption` quotes collected on 14 December 2026). Mode A deploys all four upgradeable programs fresh, matching the local rehearsal; Mode B reuses the existing devnet `aspis-registry` (`9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q`) and `aspis-upload` (`9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5`) programs and deploys only fresh upgradeable `aspis_pool_w24` and `aspis_verifier_f5h_a2t`.

| Line item | Local rehearsal, 6,960 lam/B (measured, Mode A) | Live devnet Mode A, 2,575 lam/B (estimated, 4 fresh progs) | Live devnet Mode B, 2,575 lam/B (estimated, Pool + Verifier only) |
|---|---:|---:|---:|
| Deployed ProgramData rent (recoverable by `recover.py`) | 15.653235 SOL | 5.791247 SOL | 5.262770 SOL |
| Verifier deploy buffer during `DeployWithMaxDataLen` (transient) | 10.913203 SOL | 4.037572 SOL | 4.037572 SOL |
| 36-byte Loader-v3 Program accounts (unrecoverable after close) | 0.004566 SOL | 0.001689 SOL | 0.000845 SOL |
| Unrecoverable PDAs and test mint (51 accounts) | 0.743043 SOL | 0.274904 SOL | 0.274904 SOL |
| Throwaway test accounts (3 SOL + 4 SPL, recoverable by `recover.py`) | 0.010830 SOL | 0.004007 SOL | 0.004007 SOL |
| One active staging + `vcheck` pair (transient, reclaimed per case) | 0.422569 SOL | 0.156339 SOL | 0.156339 SOL |
| Native SOL deposited into vault / unwithdrawn remainder | 0.205000 / 0.111000 SOL | 0.205000 / 0.111000 SOL | 0.205000 / 0.111000 SOL |
| All transaction fees (deploy + setup + matrix + recovery) | 0.012475 SOL | 0.012475 SOL | 0.011410 SOL |
| **Peak SOL required (during verifier deployment)** | **26.582199 SOL** | **9.841703 SOL** | **9.311326 SOL** |
| Peak SOL held during matrix execution (after buffers drain) | 17.051717 SOL | 6.445661 SOL | 5.915284 SOL |
| **Returned by `recover.py` (net of recovery fees)** | **15.757945 SOL** | **5.889134 SOL** | **5.360666 SOL** |
| **Net unrecoverable SOL spent across entire run** | **0.871083 SOL** | **0.400069 SOL** | **0.398159 SOL** |

The peak requirement occurs during `solana program deploy` of the 1,567,824-byte verifier because `DeployWithMaxDataLen` holds both the upload buffer (4.037572 SOL on devnet) and the newly allocated ProgramData account (4.037592 SOL) simultaneously before draining the buffer back to the payer, while the earlier programs are already funded. Funding **10.5 SOL** for Mode A (or **10.0 SOL** for Mode B) covers the peak with margin for priority fees if devnet is congested. Deploying the verifier before the pool (using the pool's pre-generated keypair address for `ASPIS_R1_POOL_PROGRAM_ID`) would lower the peak by a further 1.226 SOL (to 8.62 SOL in Mode A and 8.09 SOL in Mode B).

## 6. Reproducing the rehearsal and running on devnet later

All files live under `docs/v2-128/devnet/` and apply cleanly to the pinned Rust base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` via [devnet/prepare_devnet.sh](devnet/prepare_devnet.sh) (verified bit-for-bit against [devnet/devnet-sources.sha256](devnet/devnet-sources.sha256)). Full build host timings, peak RSS, swap counts, and ELF SHA-256 digests are recorded in [host-receipt.txt](devnet-evidence/host-receipt.txt).

To run the local Agave `4.4.2` rehearsal inside capped scopes on `BUILD_USER@BUILD_HOST`:

```bash
docs/v2-128/devnet/start_local_validator.sh /path/to/agave-v4.4.2/bin /path/to/val-ledger 18999
python3 docs/v2-128/devnet/run_v2_rpc.py \
  --rpc-url http://127.0.0.1:18999 \
  --solana-bin-dir /path/to/agave-v4.4.2/bin \
  --stage-dir /path/to/stage \
  --sbf-dir /path/to/devnet_sbf \
  --helper-bin /path/to/stage/proofs/emission/r1-cost-probe/target/release/v2_rpc_helper \
  --out-dir /path/to/rehearsal/run \
  --authority-keypair /path/to/throwaway-authority.json \
  --airdrop-sol 50
python3 docs/v2-128/devnet/recover.py \
  --rpc-url http://127.0.0.1:18999 \
  --solana-bin-dir /path/to/agave-v4.4.2/bin \
  --ledger /path/to/rehearsal/run/rent_ledger.json \
  --authority-keypair /path/to/throwaway-authority.json
```

When devnet funding is in place and the lead authorises the devnet run, pass `--allow-devnet`, the funded deploy authority keypair path, and optionally `--existing-registry 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q --existing-upload 9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5` for Mode B, followed by `recover.py` against the resulting `rent_ledger.json`.

## Devnet run, 14 December 2026 (measured)

The binary variant `F5H-A2T` ran on Solana devnet (cluster version 4.5.0) through a keyed RPC endpoint, after a first attempt through the public RPC endpoint failed on rate limits during the first program upload (its half-written buffer was closed and its rent returned). Four fresh upgradeable programs were deployed and never finalised: registry `9oshy1qLxBPgE84GUGAJQPweoEPmXuG2u2R5e2PxxrzH`, upload `EJdF9MshtQh4VazvqKgb5XxoM6JSTrPtQv1Bnase8TwW`, pool `EdvqDExccKJ2ozqc8EBTSFG1qtzjnJXyxtjvw16TZK9` and verifier `2xu8kXq1ZAunV3wJvLtaqXzLRT8hoJ9gHHRrdBhCvXkZ`. The existing devnet deployment was not touched.

| Payment | CU (limit 1,299,999) | Headroom |
|---|---:|---:|
| SPL transfer, fee 0 | 1,214,294 | 85,706 |
| SPL transfer, fee 37 | 1,225,625 | 74,375 |
| SPL withdrawal, fee 0 | 1,230,343 | 69,657 |
| SPL withdrawal, fee 37 | 1,240,848 | 59,152 |
| SOL transfer, fee 0 | 1,217,559 | 82,441 |
| SOL transfer, fee 37 | 1,217,419 | 82,581 |
| SOL withdrawal, fee 0 | 1,217,905 | 82,095 |
| SOL withdrawal, fee 37 | 1,222,263 | 77,737 |

Every payment settled in one transaction, every replay was rejected, and the wrong-destination and altered-proof transactions for the two fee-37 withdrawals were rejected with state unchanged (12 rejections in all). Each 57,842-byte proof was staged in one create and 16 parallel writes in 8.6 to 12.0 seconds through the keyed endpoint. The proofs were generated on the build host by the pre-speed-up prover (about 84 to 91 seconds each, single-threaded). Afterwards the recovery script closed all four programs and returned 5.889134 SOL; the whole run spent 0.400069 SOL net, and the remainder went back to the retained devnet payer. Signatures, CU and rent are in [devnet-evidence/devnet-run2/](devnet-evidence/devnet-run2/).

This run does not include the hybrid challenge field or the simultaneous out-of-domain draws from [CA.md](CA.md), so it measures the real-runtime behaviour of the current binary design, not its final cost.
