# Independent Re-Referee Audit of Repaired Aspis V2-PIN-2

## Verdict: PROMOTE-WITH-SCOPE

We assign the verdict **PROMOTE-WITH-SCOPE** to the repaired `V2-PIN-2` candidate at commit `ea9adbdd7ad54a558635cc46013af6852d069213` (repair commit `cb5ccdfc87fb06382e65513a52c2959a5f8d7eea`; Pool SBF v3 ELF `af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640`, verifier SBF v3 ELF `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d`, and strict Lean extraction `AspisV2Pool/Funs.lean` `19acebaa3332f0b5222d71c257a352b610c570575e0aec3c9068f543caf50d9b`).

Every on-chain finding from [REFEREE-PIN2.md](REFEREE-PIN2.md) (F1 to F5) is repaired cleanly in the compiled Pool binary `af42551c...`. Reconstructing the candidate from pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` in a fresh sibling workspace on `BUILD_HOST` using only committed scripts reproduced the Pool ELF, the `V2-PIN-1` verifier ELF, all four `AspisV2Pool/*.lean` modules across two strict extractions, and all five committed LiteSVM evidence records byte for byte. Our adversarial re-audit confirmed the F1 bump-`255`/`254`/`252` triple-spend exploit on `V2-PIN-1` (`a0f5175f...`, stealing `311,000,000` victim lamports), confirmed its rejection on `af42551c...`, found no alternative way to create two distinct nullifier markers for one `(program_id, master, nullifier)`, verified check-by-check settlement parity against V1's pinned Pool (`1b85fbcc301`), confirmed all `AS2I`, `AS2D`, `AS2C`, and `ASQ2` paths stay strictly below `1,300,000` CU in one transaction (`1,276,068` CU worst case), and proved behavioural equivalence of the three `#[inline(always)]` extraction helpers.

The scope restriction arises strictly from test-suite coverage rather than any on-chain defect in `af42551c...`. Although the committed suite `v2_pin2_negative` independently reproduced `19 / 19` kills on the worker's mutations (`M01..M19`), our independent campaign of `15` new single-check mutations (`R01..R15`) targeting checks outside `M01..M19` yielded only `4 / 15` kills (`26.7%`) across the combined committed negative suites (`v2_pin2_negative` and `v2_record_negative`). Ten non-equivalent mutants survived (`R02` `binding_hash`, `R03` `ret_prog`, `R04` `ASC8` delivery carrier, `R05` unused `next_page_bump`, `R07` native vault rent floor, `R08` `vcheck` owner and length, `R09` pre-existing marker rent exemption, `R10` checkpoint PDA, `R13` post-page-rent native deposit balance, and `R15` `ASQ2` `require_unique_accounts`), along with one redundant-invariant mask (`R14`).

Accordingly, promotion is scoped as follows:

1. **Promoted immediately as the frozen binary and extraction pin (`V2-PIN-2`):** The Pool overlay `docs/v2-128/pin2/pool_v2_pin2.py`, Pool ELF `af42551c...`, verifier ELF `86bd5702...`, and strict `AspisV2Pool` Lean emission (`19acebaa...`) supersede the F1-vulnerable `V2-PIN-1` Pool ELF (`a0f5175f...`) for formal funds-preservation proofs and internal LiteSVM testing. No Rust edit, SBF rebuild, or Aeneas re-extraction is required.
2. **Mandatory condition before closing the per-check negative-test gate or moving to devnet or production (Finding G1):** Extend `docs/v2-128/pin2/v2_pin2_negative.rs` (a harness-only update that leaves `pool_v2_pin2.py`, `af42551c...`, and `19acebaa...` unchanged) with signed LiteSVM negative tests killing all ten non-equivalent surviving mutants (`R02`, `R03`, `R04`, `R05`, `R07`, `R08`, `R09`, `R10`, `R13`, `R15`) and asserting the exact overflow error for `R14`, then refresh the harness and evidence hashes in `docs/v2-128/v2-pin2.sha256`.

**Security objective status: Target not yet established.** More than `128` bits of classical attack-work security without grinding within `1,300,000` CU in one transaction is not yet established end to end. In the exact-field model of [PROOF128.md](PROOF128.md) the interactive oracle proof soundness sum gives `133.546341` bits per submission without grinding and [ZK128.md](ZK128.md) bounds single-proof statistical distance below `2^(-130.9998)` at `Q <= 2^96` external random-oracle queries, while SHA-256 binding sits at the generic `2^128` birthday scale. Establishing the complete contract for the compiled on-chain path still requires accepted-run refinement of the emitted verifier (`AspisV2/Funs.lean`, `d43f8547...`) to the soundness model, prover refinement (`AspisV2Prover/Funs.lean`, `4dced9af...`) to the privacy model, Pool funds-preservation refinement over the repaired `AspisV2Pool/Funs.lean` (`19acebaa...`, discharging the nine explicit `Aspis` runtime boundaries), a concrete multi-session campaign bound covering shared hash logs and binding assumptions, cross-call entropy freshness in production wallets, and correspondence across the Solana runtime, SBF compiler, and pool settlement boundary.

## Measurement and Provenance Labelling

Throughout this report we separate quantities into three categories:

- **Measured:** values observed directly from executing compilers, Charon, Aeneas, Lean `4.36.0-rc2`, `pin_check2.sh`, and signed LiteSVM binaries on `BUILD_HOST` from a fresh clone of commit `ea9adbdd7ad54a558635cc46013af6852d069213` inside a new sibling workspace, with every heavy build or run constrained by `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, release optimisation, `-j3`, and zero swap.
- **Estimated:** analytical CU ceiling allowances inherited from [V2-PIN.md](V2-PIN.md).
- **Proved:** logical or syntactic statements established by direct source inspection, Git tree identity, or explicit derivation from cited code paths.

We ran LiteSVM only, deployed nothing, submitted no network transactions, left all other processes untouched, and preserved all wallets and simulator keys on `BUILD_HOST`.

## Ranked Findings

### G1 (Medium, Scope Condition): Ten Non-Equivalent New Single-Check Mutants Survived Both Committed Negative Suites

**Location.** [pin2/v2_pin2_negative.rs](pin2/v2_pin2_negative.rs) and `v2_record_negative.rs` (patched via [pin2/patch_harnesses.py](pin2/patch_harnesses.py)).

**Observed behaviour (measured).** We constructed `15` single-check mutations (`R01..R15`) in a scratch copy of `programs/aspis-pool/src/pair_forest_w24.rs`, targeting security checks not covered by `M01..M19` in [pin2/run_mutations_pin2.py](pin2/run_mutations_pin2.py). Rebuilding `aspis_pool.so` for SBF v3 per mutant and running both committed negative suites (`v2_pin2_negative` and `v2_record_negative`) killed only `4 / 15` (`R01`, `R06`, `R11`, `R12`). Eleven survived both committed suites (`10` non-equivalent gaps plus `1` redundant-invariant mask `R14`). Running our independent probe binary `referee_pin2b_probes` killed `4` of those `11` survivors immediately (`R02`, `R09`, `R10`, `R15`), demonstrating directly that the mutated binaries accept invalid transactions or shift behaviour under adversarial inputs:

1. **Seven `ASQ2` checks have zero Pool negative tests in either committed suite (`R02`, `R03`, `R04`, `R05`, `R08`, `R09`, `R10`).** Most critically, deleting `result.binding_hash != expected_binding` in `verify_return_data_w24` (`R02`) passed all `111/111` tests in `v2_pin2_negative` and all `61/61` tests in `v2_record_negative`, because `bad_ret_verifier.so` returns garbage bytes (`[0xEE; 888]`) that fail magic decoding before `binding_hash` is compared, whereas the real verifier rejects mismatched statements internally. Against our `bad_bind_verifier.so` stub (which returns valid `ASR24V01` magic and a valid canonical afterstate with wrong `binding_hash`), `R02` accepted a spoofed spend at `67,861` CU. Equally stark, deleting the entire `validate_delivery_carrier_w24` call (`R04`, covering the instructions sysvar and `ASC8` `delivery_digest` binding) survived both suites because `v2_record_negative` tests `delivery_digest` only against the standalone adapter (`adapter_canonical_slices_delivery_digest_mismatch`) and never against the Pool `ASQ2` path. Deleting `!rent.is_exempt(marker.lamports(), NULLIFIER_MARKER_24_BYTES)` on pre-existing Pool-owned zeroed markers (`R09`) passed both suites and caused our probe `f1_marker_pool_owned_underrent` to accept a 1-lamport marker (`1,244,826` CU), which Solana rent collection could purge to enable a later double spend. The remaining four untested `ASQ2` checks are `ret_prog != *verifier_acct.key` (`R03`), unused `next_page_bump != 0` on non-rollover spends (`R05`), `vcheck_acct` owner, flag, and `1,768`-byte length validation (`R08`, tested only on the adapter), and `stored_bump_address_matches` for `ckpt_acct` (`R10`, tested only on the adapter).
2. **Three checks are masked by test setup or missing error-code assertions (`R07`, `R13`, `R15`).** Under `R07` (removing `after < rent_min` in `plan_custody_transfers_w24`), `pool_native_vault_below_rent` in `v2_record_negative` sets vault balance to `rent_min - 1 + (250 + 37) * unit`. With the Pool check removed, the mutant executed the entire `1.24M`-CU verifier CPI and debited the vault before Solana's post-transaction rent checker returned `InsufficientFundsForRent`, replacing the Pool's pre-CPI `InsufficientVaultFunds` (`0x4153_2031`); because `v2_record_negative` checks only rejection, `R07` survived. Under Solana account-closure rules, draining the vault to exactly `0` lamports bypasses `InsufficientFundsForRent` altogether. Under `R13` (replacing `checked_sub` with `saturating_sub` in `adjust_deposit_transfer_plan_24`), `as2d_native_insufficient_funds` in `v2_pin2_negative.rs:1200` gives the payer `40,000,000` lamports for a `50,000,000`-lamport deposit, failing in `plan_native_deposit_transfer_v1` before page-rent deduction rather than in the intermediate window `deposit_amount <= lamports < deposit_amount + page_rent`. Under `R15` (removing `require_unique_accounts` in `ASQ2`), `pool_duplicate_account_rejected` aliases `DEST` into `PAYOUT` without asserting `InvalidArgument`, so the mutant failed downstream with `InvalidFeePayoutAccount` (`0x4153_2032`) and survived.
3. **One mutant is masked by a redundant downstream invariant (`R14`).** Replacing `ckpt_seq.checked_add(1)` with `wrapping_add(1)` in `AS2C` changes the rejection code in `as2c_checkpoint_seq_overflow` from `ArithmeticOverflow` (`0x4153_2008`) to `StateHistoryMismatch` (`0x4153_2003`), because `encode_pool_v1_pair_forest_master_v1` (`crates/aspis-statement/src/pool_v1/pair_forest_accounts.rs:221-225`) independently rejects `has_checkpoint && next_checkpoint_sequence == 0`. `R14` cannot break on-chain safety, though asserting `0x4153_2008` in `as2c_checkpoint_seq_overflow` closes the error-code gap cleanly.

**Scope condition.** Add signed LiteSVM negative tests in `docs/v2-128/pin2/v2_pin2_negative.rs` (including a valid-magic bad-`binding_hash` stub and a CPI-proxy `ret_prog` mismatch stub, an `ASQ2` `ASC8` carrier mismatch test, non-zero unused `next_page_bump`, `vcheck` owner and length, under-rent pre-existing Pool-owned marker, forged Pool-owned `CP24` at a non-PDA key, exact `0`-lamport native vault drain with `0x4153_2031` assertion, `AS2D` native balance between `deposit` and `deposit + page_rent`, `ASQ2` `InvalidArgument` assertion on aliased accounts, and `0x4153_2008` assertion on `as2c_checkpoint_seq_overflow`) without modifying `pool_v2_pin2.py`, `af42551c...`, or `19acebaa...`.

### G2 (Low, V1 Parity Notes): Minor Error-Code, Marker-Metadata, and Inherited Seed-Width Differences Against V1 (`1b85fbcc301`)

**Location.** Reconstructed `programs/aspis-pool/src/pair_forest_w24.rs` compared line by line against pinned V1 commit `1b85fbcc301:programs/aspis-pool` (whose Git tree SHA `be5b5926a6433c3835672b00dce6a1d337415126` is identical to `43efee80665356da7e07ca4cbb9617f7f1f01cbc:programs/aspis-pool`).

**Observations (proved by source inspection).** Every security-critical settlement check of V1 (`AS8I`, `AS8D`, `AS8C`, `ASQ8`) is present in `af42551c...`. Four minor non-security differences remain and are recorded here for completeness:

1. **Inherited 224-bit B1 marker seed truncation.** Identical to V1 (`nullifier.rs:48-68`), `pool_v1_pair_forest_nullifier_marker_24_address` packs the first `28` bytes (`224` bits) of `SHA-256("aspis-marker-seed-24" || master || canonical 40B nullifier)` into `32` 7-bit ASCII characters for `Pubkey::create_with_seed`. Because `(program_id, master, nullifier) -> marker_address` is single-valued, this truncation cannot weaken double-spend uniqueness `O1`: a hypothetical collision between two distinct nullifiers causes the second spend to reject with `NullifierAlreadyConsumed` (`0x4153_2026`), affecting liveness at the `2^112` birthday / `2^224` second-preimage scale rather than soundness.
2. **Error-code coarsening in `ASQ2`.** Missing verifier return data, wrong `ret_prog`, and malformed `ASR24V01` payloads all return `InvalidVerifierReturnData` (`0x4153_202d`) instead of V1's distinct `MissingVerifierReturnData` (`0x4153_202b`) and `InvalidVerifierReturnProgram` (`0x4153_202c`). Wrong stored bumps on lane or checkpoint PDAs return `InvalidPoolStateAddress` instead of V1's `StateHistoryMismatch`. Unreachable `sysvar_acct.try_borrow_data()` borrow failures propagate raw `ProgramError` instead of `InvalidInstructionsSysvar` (unreachable because `require_unique_accounts` guarantees `sysvar_acct` is distinct from all writable accounts).
3. **Compact 48-byte marker layout.** V2 markers store `ASNF24V1 || 40B canonical nullifier` (`48` bytes) rather than V1's extended metadata record (`PoolV1NullifierMarkerV1` carrying transition kind, anchor, profile, and release). Soundness is unaffected because `classify_marker_24` rejects any non-zero byte in a Pool-owned `48`-byte marker and the `8`-byte magic `ASNF24V1` is always non-zero even for an all-zero nullifier.
4. **Stricter checks in V2.** V2 adds explicit `!is_signer` and `!executable` checks on `ASQ2` genesis and rollover root pages, checks exact `1,768`-byte length on `vcheck_acct`, enforces `rent.minimum_balance(0).max(1)` on the combined native withdrawal plus fee outflow, and binds the full `PaymentPublic24`, profile, release, pool, domain, output lane, checkpoint sequence, and live sequence into `binding_24`.

### G3 (Informational, Carried Over from `REFEREE-PIN2.md` F6): Empty-Lane Genesis and Rollover Page Liveness in `ASQ2`

As noted in [REFEREE-PIN2.md](REFEREE-PIN2.md), `ASQ2` requires an already-existing zeroed Pool-owned `RP24` root-history page when appending leaf `0` into an empty lane or rolling across a `128`-root boundary, whereas `AS2D` creates and populates the page in one transaction. This matches V1 `ASQ8` semantics at half the page capacity (`128` roots per `5,184`-byte page vs V1's `256` roots per page, required to stay within Solana's `10,240`-byte per-CPI allocation limit) and does not affect soundness.

## Pillar 1: Fresh Rebuild, Pin Checks, and Exact Reproduction

Before any build work we ran `bash docs/v2-128/pin_check.sh .` (`28 passed, 0 failed`), `bash docs/v2-128/pin_check2.sh .` (`33 passed, 0 failed`), and `bash docs/v2-128/pin_check2.sh . --host ...` against the worker workspace (`48 passed, 0 failed`). We then cloned commit `ea9adbdd7ad54a558635cc46013af6852d069213` into a fresh sibling directory on `BUILD_HOST`, ran [pin2/prepare_v2_pin2.sh](pin2/prepare_v2_pin2.sh), compiled `aspis_pool.so`, `aspis_r1_cost_probe_program.so`, and `bad_ret_verifier.so` for SBF v3 (`--tools-version v1.57 --arch v3 --locked -j 3`), ran [pin2/emit_v2_pin2_pool.sh](pin2/emit_v2_pin2_pool.sh) in `strict` mode twice in two fresh subdirectories, and re-ran `pin_check2.sh --host` against our own freshly built outputs (`48 passed, 0 failed`). Every artefact hash reproduced bit for bit (all quantities **measured**):

| Stage or artefact | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Measured SHA-256 or result | Matches pin |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| `pin_check.sh` / `pin_check2.sh` (local) | `0` | — | — | `0` | `28/28` and `33/33` passed | Exact |
| `prepare_v2_pin2.sh` (`AspisV2PoolPin2`, `850` files) | `0` | — | — | `0` | `e04cc1a792633cdd5835f9b27f257d58c08baf79eca5f4a1891c97e2016074c4` | Exact |
| Pool SBF v3 (`aspis_pool.so`, `505,440` B) | `0` | `26.90` | `641,476` | `0` | `af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640` (`0` stack diags in `pair_forest_w24.rs`) | Exact |
| Verifier SBF v3 (`aspis_r1_cost_probe_program.so`, `1,751,744` B) | `0` | `28.93` | `636,904` | `0` | `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d` | Exact (`V2-PIN-1`) |
| `bad_ret_verifier.so` (`16,360` B) | `0` | `0.36` | `154,052` | `0` | `9963666eba6a5d3a4447fd2139f33430a82bfe0d03fa814dbd8ac464c2c35718` | Exact |
| `AspisV2Pool/Funs.lean` (Runs 1 and 2 identical) | `0` | `21.94` / `24.95` | `2,448,508` / `2,428,604` | `0` | `19acebaa3332f0b5222d71c257a352b610c570575e0aec3c9068f543caf50d9b` | Exact |
| `pin_check2.sh --host` (against fresh rebuild) | `0` | — | — | `0` | `48 passed, 0 failed` | Exact |

Executing all seven committed runtime suites via [pin2/run_suites_pin2.sh](pin2/run_suites_pin2.sh) against our freshly built ELFs (`af42551c...` and `86bd5702...`) with an empty genesis proof cache produced a **zero-byte diff** (`diff -u` empty) across all five deterministic evidence JSONs (`v2_pin2_unfixed_and_pin1_exploit.json`, `v2_pin2_lifecycle_matrix.json`, `v2_pin2_f5w24_matrix.json`, `v2_pin2_worst_lifecycle_probes.json`, `v2_worst_cu_pin2.json`) and matched all pass counts and CU numbers in `v2_pin2_negative.json` (`111/111`) and `v2_record_negative_pin2.json` (`61/61`).

## Pillar 2: F1 Exploit Verification, Marker-Uniqueness Hunt, and V1 (`1b85fbcc301`) Parity

### Literal Bump-`255`/`254`/`252` Exploit on `V2-PIN-1` vs Repaired `V2-PIN-2` (Measured)

Our independent probe binary `referee_pin2b_probes` (`0.08` s cached run, `32,588` KiB peak RSS, `0` swaps) searched for an attacker note whose nullifier yields literal off-curve legacy PDA bumps `255`, `254`, and `252`, initialised a native SOL pool from genesis with two `1,000,000,000`-lamport deposits (attacker and victim), checkpointed via `AS2C`, and attempted three consecutive `400,000,000`-lamport withdrawals (`+ 37,000,000` fee each) spending the exact same attacker note and nullifier:

| Target Pool ELF | Spend #1 (bump `255` or B1) | Spend #2 (bump `254` / B1 replay) | Spend #3 (bump `252`) | Victim lamports stolen |
| --- | --- | --- | --- | ---: |
| `V2-PIN-1` (`a0f5175f...`) | Accepted (`1,245,616` CU, out `437M`) | **Accepted** (`1,246,090` CU, out `874M`) | **Accepted** (`1,244,987` CU, out `1,311M`) | **`311,000,000`** |
| **Repaired `V2-PIN-2` (`af42551c...`)** | Accepted via B1 (`1,248,383` CU) | **Rejected** (B1 replay `0x41532026`, bump `255`/`254` PDA `0x41532024`, state unchanged) | **Rejected** (bump `252` PDA `0x41532024`, legacy 5B hints `InvalidInstructionData`, state unchanged) | **`0`** |

### Deep Marker-Uniqueness Hunt (Proved and Measured)

We hunted systematically for any remaining path that could create or reuse two distinct marker accounts for one `(program_id, master, nullifier)` triple. By direct source inspection (**proved**), `prepare_marker_account_24` derives the marker key deterministically via `Pubkey::create_with_seed(master, packed_sha256_seed, program_id)` with zero caller-supplied bump, rejects `*marker.key != expected_address || *marker.key == *master_acct.key`, enforces `classify_marker_24` before and after system allocation, requires rent exemption (`NULLIFIER_MARKER_24_BYTES = 48`), and writes `ASNF24V1 || 40B canonical nullifier` via `write_account_data_v1`. No instruction anywhere in `programs/aspis-pool` closes, reallocates, reassigns, or debits lamports from any marker, master, lane, checkpoint, or root-page account (`transfer_lamports_v1` debits only the native SOL vault). Live signed LiteSVM probes (**measured**) confirmed rejection on every adversarial class:

| Attack vector tested on `af42551c...` | Observed outcome (measured) | State unchanged |
| --- | --- | --- |
| Same-nullifier B1 replay with fresh valid post-spend proof | Rejected `0x41532026` (`NullifierAlreadyConsumed`) | Yes |
| Legacy off-curve PDA bumps `255`, `254`, `252` and legacy 5-byte hints | Rejected `0x41532024` / `InvalidInstructionData` | Yes |
| Cross-kind replay: Withdraw -> Transfer (same nullifier, fresh proof) | Rejected `0x41532026` | Yes |
| Cross-kind replay: Transfer (`1,240,600` CU) -> Withdraw (same nullifier) | Rejected `0x41532026` | Yes |
| Pre-existing marker owned by 3rd-party program | Rejected `0x41532025` (`InvalidNullifierMarkerAccount`) | Yes |
| Pre-existing Pool-owned marker with wrong sizes (`47`, `49`, `216` B) | Rejected `0x41532025` | Yes |
| Pre-existing Pool-owned zeroed marker below rent (`1` lamport) | Rejected `0x41532025` | Yes |
| Pre-existing Pool-owned marker with corrupted magic or non-canonical limb | Rejected `0x41532025` | Yes |
| Pre-existing system-owned marker with non-empty data | Rejected `0x41532025` | Yes |
| Prefunded system-owned B1 marker (`0` data) then replay | Spend 1 accepted (`1,245,511` CU); replay rejected `0x41532026` | Yes (on replay) |
| Marker aliased with `master`, `lane`, or `vault` | Rejected (`InvalidAccountData` / `InvalidArgument`) | Yes |
| Non-canonical nullifier limb (`limb[0] = P`) in `ASQ2` | Rejected `InvalidInstructionData` | Yes |
| Cross-pool and cross-vault replay (Pool A proof submitted to Pool B) | Rejected (checkpoint / master mismatch) | Yes |
| Cross-version V1 instructions (`AS8I`, `AS8D`, `AS8C`) targeting V2 pool | All rejected | Yes |

### Check-by-Check Settlement Parity Against V1 Pinned Pool (`1b85fbcc301`)

We confirmed `git rev-parse 1b85fbcc301:programs/aspis-pool` equals `be5b5926a6433c3835672b00dce6a1d337415126` (identical to `43efee80665356da7e07ca4cbb9617f7f1f01cbc:programs/aspis-pool`) and compared every check across `AS2I`, `AS2D`, `AS2C`, and `ASQ2` against V1:

| Settlement check | V1 reference (`1b85fbcc301`) | Present in `af42551c...` | Notes |
| --- | --- | --- | --- |
| Top-level stack height (`TRANSACTION_LEVEL_STACK_HEIGHT`) | `processor.rs:58` | Yes (`AS2I`/`AS2D`/`AS2C`/`ASQ2`) | Exact parity |
| Exact account count and `require_unique_accounts` | `pair_forest.rs:1463, 1829, 2124, 2412` | Yes (all four handlers) | `ASQ2` test gap (`R15`) |
| Account owners, writability, non-signer on PDAs | `pair_forest_accounts.rs:55-120` | Yes (all four handlers) | Exact parity |
| Payer signer + writable + `system_program::id()` | `pair_forest_accounts.rs:125-145` | Yes (all four handlers) | Exact parity |
| Master, lane, checkpoint, root-page PDA seeds and canonical bumps | `pair_forest.rs`, `history.rs` | Yes (all four handlers) | `ASQ2` `ckpt` test gap (`R10`) |
| Pre-existing PDA rent exemption and zero-data check | `pair_forest.rs:463-499` | Yes (`AS2I`/`AS2D`/`AS2C`/`ASQ2`) | `ASQ2` marker test gap (`R09`) |
| Amount bounds (`0 < amount < VALUE_LIMIT`), fee bound, decimals overflow | `pair_forest.rs:1126, 2597`, `vault.rs:45` | Yes (`AS2I`/`AS2D`/`ASQ2`) | Exact parity |
| `initialized_lane_mask` and monotonic checkpoint progress | `pair_forest_accounts.rs:575-585` | Yes (`AS2I`/`AS2D`/`AS2C`/`ASQ2`) | Exact parity |
| Root-history `filled`, retained root, zero unused tail | `history.rs:170-260` | Yes (`AS2D`/`ASQ2`) | `128`-root `RP24` pages (G3) |
| Encrypted-note deposit payload (`0..=512` B, zero reserved bytes) | `deposit_transport.rs:107-167` | Yes (`AS2D`, F5 fixed) | Exact parity |
| Deterministic B1 `create_with_seed` nullifier marker (no caller bump) | `nullifier.rs:137-166, 289-319` | Yes (`ASQ2`, F1 fixed) | 48 B payload, 224-bit seed (G2) |
| Zero-fee unused vault bump hints rejected | `pair_forest.rs:2602` | Yes (`ASQ2`, F4 fixed) | Exact parity |
| Delivery carrier (`ASC8`) sysvar and `delivery_digest` check | `pair_forest.rs:2788` | Yes (`ASQ2`) | `ASQ2` test gap (`R04`) |
| Verifier registry selection, supported loader, policy owner, `vcheck` | `pair_forest_dispatch.rs:64-75, 221-244` | Yes (`ASQ2`, F2 fixed) | `vcheck` Pool test gap (`R08`) |
| Stage 4 return-data (`ret_prog`, `binding_hash`, afterstate) before Stage 5 custody | `pair_forest.rs:2885-2980` | Yes (`ASQ2`, F3 `M12` fixed) | `binding_hash`/`ret_prog` gaps (`R02`, `R03`); error code coarsened (G2) |
| Native vault rent floor (`rent.minimum_balance(0).max(1)`) and SPL post-CPI delta | `vault.rs:190-390` | Yes (`AS2D`/`ASQ2`) | `R07`/`R13` test gaps |

No security-critical V1 check is absent from `af42551c...`.

## Pillar 3: F2–F5 Adversarial Verification and Mutation Campaigns (`M01..M19` and `R01..R15`)

### Independent Adversarial Probes for F2–F5 (Measured)

1. **F2 (verifier loader and policy owner):** Against `af42551c...` configured with `IMMUTABLE_DEPLOYMENT`, deploying the verifier under `BPFLoader1` (`bpf_loader_deprecated`) or `BPFLoader2` (`bpf_loader`) rejected before the verifier CPI ran with `InvalidVerifierProgramAccount` (`0x4153_2027`) and state unchanged.
2. **F3 (Stage 4 before Stage 5 on valid magic):** We compiled a separate minimal SBF v3 verifier stub `bad_bind_verifier.so` (`fd46fd45c4a8043843e0aa8dfdddcdb5269656bb3fb285daa56731b06e9ab33a`, `0.40` s, `159,412` KiB RSS, `0` swaps) that emits valid `ASR24V01` magic and a valid canonical afterstate (`next_pair_index = live_seq + 1`) with wrong `binding_hash = [0x42; 32]`. `af42551c...` rejected with `0x4153_202d` before any `Tokenkeg` custody CPI executed. We also independently re-ran [pin2/run_mutations_pin2.py](pin2/run_mutations_pin2.py) (`M01..M19`) in our fresh workspace and confirmed **`19 / 19` killed** (`15 / 15` `REFEREE-PIN2.md` mutants plus `4 / 4` remediation mutants).
3. **F4 (unused vault hints):** Zero-fee SOL transfers carrying `[vault_auth_bump = 1, vault_bump = 0]` or `[0, 1]` rejected with `InvalidInstructionData`; a native SOL withdrawal carrying `vault_auth_bump = 1` rejected with `InvalidVaultAuthority` (`0x4153_2016`), state unchanged.
4. **F5 (`AS2D` encrypted-note payloads):** SPL `AS2D` deposits with payloads of `0` B (`725,552` CU), `1` B (`721,029` CU), `32` B (`723,478` CU), and `512` B (`722,539` CU) all succeeded, while `513` B rejected with `InvalidEncryptedNotePayload` (`0x4153_201b`), and non-zero reserved bytes `[94]`/`[95]` or declared/actual length mismatches (short and long) rejected with `InvalidInstructionData`.

### Independent 15-Mutant Campaign Outside `M01..M19` (`R01..R15`, Measured)

Each mutant altered one check in `programs/aspis-pool/src/pair_forest_w24.rs`, rebuilt `aspis_pool.so` for SBF v3 under an `8` GiB scope, and ran `v2_pin2_negative`, `v2_record_negative`, and `referee_pin2b_probes`:

| Mutant | Check altered | `v2_pin2_neg` | `v2_record_neg` | `ref_probes` | Classification / root cause |
| --- | --- | --- | --- | --- | --- |
| `R01` | `classify_marker_24` `NullifierAlreadyConsumed` | **KILL** | SURV | **KILL** | Killed by exact `0x41532026` check in `pin2_neg`; `ref_probes` confirmed live double spend (`1,241,650` CU) |
| `R02` | `verify_return_data_w24` `binding_hash != expected_binding` | SURV | SURV | **KILL** | **Gap (G1):** zero committed tests; `ref_probes` spoofed spend accepted (`67,861` CU) |
| `R03` | `ASQ2` `ret_prog != *verifier_acct.key` | SURV | SURV | SURV | **Gap (G1):** zero committed tests for wrong return-data emitter |
| `R04` | `ASQ2` entire `validate_delivery_carrier_w24` (`ASC8`) | SURV | SURV | SURV | **Gap (G1):** zero Pool `ASQ2` carrier tests (adapter-only in `rec_neg`) |
| `R05` | `ASQ2` `cursor == 4 && next_page_bump != 0` | SURV | SURV | SURV | **Gap (G1):** zero tests for non-zero unused rollover hint |
| `R06` | `ASQ2` SPL `validate_exact_withdrawal_delta_v1` | SURV | **KILL** | SURV | Killed by `pool_spl_post_cpi_delta_mismatch` in `rec_neg` (`1,264,821` CU accepted) |
| `R07` | `ASQ2` native `after < rent_min` rent floor | SURV | SURV | SURV | **Gap (G1):** `pool_native_vault_below_rent` masked by SVM `InsufficientFundsForRent` after full `1.24M` CU CPI |
| `R08` | `ASQ2` `vcheck_acct` owner, flags, `1,768`-B len | SURV | SURV | SURV | **Gap (G1):** zero Pool `ASQ2` `vcheck` tests (adapter-only in `rec_neg`) |
| `R09` | `ASQ2` pre-existing Pool-owned marker rent check | SURV | SURV | **KILL** | **Gap (G1):** zero committed tests; `ref_probes` accepted 1-lamport marker (`1,244,826` CU) |
| `R10` | `ASQ2` `ckpt_acct` `stored_bump_address_matches` | SURV | SURV | **KILL** | **Gap (G1):** zero Pool `ASQ2` `ckpt` PDA tests (adapter-only in `rec_neg`) |
| `R11` | `AS2D` F5 payload `> 512` B check | **KILL** | SURV | **KILL** | Killed by `as2d_payload_exceeds_512_max` in `pin2_neg` |
| `R12` | `AS2D` F5 reserved bytes `[94..96] == 0` | **KILL** | SURV | **KILL** | Killed by `as2d_nonzero_reserved_tail` in `pin2_neg` |
| `R13` | `AS2D` native `adjust_deposit_transfer_plan_24` | SURV | SURV | SURV | **Gap (G1):** `as2d_native_insufficient_funds` fails before page-rent deduction (`40M < 50M`) |
| `R14` | `AS2C` `ckpt_seq.checked_add(1)` overflow | SURV | SURV | SURV | Masked by `validate_master` (`0x4153_2003` vs `0x4153_2008`); redundant invariant |
| `R15` | `ASQ2` `require_unique_accounts(accounts)` | SURV | SURV | **KILL** | **Gap (G1):** `pool_duplicate_account_rejected` masked by `0x4153_2032` (`InvalidFeePayoutAccount`) |

Summary: `4 / 15` killed by committed negative suites (`v2_pin2_negative`: `3`, `v2_record_negative`: `1`); `8 / 15` killed including `referee_pin2b_probes`; `10` non-equivalent gaps and `1` redundant-invariant mask drive Finding G1.

## Pillar 4: Independent One-Transaction CU Re-Measurement

All seven committed suites were re-executed against our freshly rebuilt `af42551c...` and `86bd5702...` under `8` GiB capped scopes (`0` swaps), and every transaction stayed strictly below `1,300,000` CU (all values **measured**, except the analytical ceiling which is **estimated**):

| Suite or instruction | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Measured peak CU | Headroom vs `1,300,000` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `v2_pin2_negative` (`111/111`) | `0` | `5.27` | `76,340` | `0` | `1,248,049` (`ASQ2` B1 spend) | `+51,951` |
| `unfixed_probes` | `0` | `18.37` | `70,956` | `0` | `1,246,961` (unfixed exploit) | — |
| `v2_pin2_lifecycle_matrix` (empty cache) | `0` | `36.67` | `71,064` | `0` | `AS2I` `105,587` / `AS2D` `725,527` / `AS2C` `269,987` / `ASQ2` `1,268,041` | `+31,959` |
| `v2_record_negative` (`61/61`) | `0` | `19.17` | `51,324` | `0` | `1,270,377` (prefunded marker) | `+29,623` |
| `f5w24_matrix` (`8/8`) | `0` | `37.74` | `67,628` | `0` | `1,266,441` (`SPL-withdrawal-fee37`) | `+33,559` |
| `worst_probes` (`10/10`) | `0` | `0.13` | `31,288` | `0` | `AS2I` `135,031` / `AS2D` `730,059` (`0` B & `512` B) / `AS2C` `272,224` | `+569,941` (`AS2D`) |
| `v2_worst_cu` (`11/11`, `1.5M` trials/case) | `0` | `60.21` | `67,900` | `0` | **`1,276,068`** (`pool_rol127_wc_max_odd_prefunded`) | **`+23,932`** (`+23,931` vs `1,299,999`) |

Applying the conservative analytical allowances from [V2-PIN.md](V2-PIN.md) (`<= 4,171` CU unreachable odd siblings, `<= 400` CU Shell-sort movement, `<= 1,300` CU extra SHA-256 scan blocks) yields an **estimated** worst-case ceiling of `1,281,939` CU (`+18,060` CU below `1,299,999`).

## Pillar 5: Double Strict Aeneas Extraction and `#[inline(always)]` Helper Equivalence

### Byte-Identical Double Extraction (Measured)

We ran `docs/v2-128/pin2/emit_v2_pin2_pool.sh strict` twice from scratch in two disjoint directories (`emit-run1` and `emit-run2`) on `BUILD_HOST` under `6G/8G` scopes (`MemorySwapMax=0`, `-j3`):

| Step | Run 1 wall (s) / RSS (KiB) | Run 2 wall (s) / RSS (KiB) | Exit / Swaps | Measured hash / verification |
| --- | --- | --- | --- | --- |
| Charon (`1,259` decls) | `57.28` / `809,852` | `64.05` / `862,604` | `0` / `0` | `has_errors = false` |
| Inventory normalisation | `1.28` / `860,376` | `1.20` / `860,320` | `0` / `0` | `ded7f17cd475af3c2fe1cb4a7b18089a7e6bb16c4dcb0481543e842551b463cd` |
| Aeneas (`-abort-on-error`) | `235.38` / `4,034,748` | `228.82` / `4,035,736` | `0` / `0` | `0` errors; `diff` empty across all four `.lean` files |
| Lean `TypesExternal` / `Types` | `0.77` / `1,475,796`; `3.20` / `1,752,900` | `1.22` / `1,464,660`; `4.38` / `1,688,608` | `0` / `0` | `Types.lean` `03cdf99d...`, `TypesExternal_Template.lean` `35a52c2f...` |
| Lean `FunsExternal` / `Funs` | `0.86` / `1,499,840`; `21.94` / `2,448,508` | `1.15` / `1,484,616`; `24.95` / `2,428,604` | `0` / `0` | `Funs.lean` `19acebaa...`, `FunsExternal_Template.lean` `ec2903ec...` |

Both runs matched the pinned `raw.sha256` and `pool-boundaries.txt` byte for byte, with `0` `sorry`, `0` `axiom`, `0` `opaque`, and exactly the `9` explicit `Aspis` runtime boundary hooks (`write_account_data_v1`, `transfer_lamports_v1`, `invoke_copy_v1`, `invoke_copy_two_v1`, `invoke_signed_copy_v1`, `invoke_signed_copy_owner_and_account_v1`, `invoke_signed_copy_two_v1`, `invoke_for_return_data_v1`, `runtime_stack_height_v1`).

### Equivalence Proof and Differential Test of the Three `#[inline(always)]` Helpers

**Syntactic proof (proved).** Direct inspection of `git show cb5ccdfc87f -- docs/v2-128/pin2/pool_v2_pin2.py` confirms that the three helpers extracted out of `process_pair_forest_terminal_w24` preserve control flow, evaluation order, short-circuiting, borrow lifetimes, and return values identically:

1. `validate_terminal_fee_and_hints_w24(withdrawal, fee_amount, vault_auth_bump, vault_bump)` moves the exact two guards `fee_amount >= VALUE_LIMIT` and `!withdrawal && !has_fee && (vault_auth_bump != 0 || vault_bump != 0)` with pure copy inputs and returns `Result<bool, ProgramError>`, propagated at the call site via `?`.
2. `validate_delivery_carrier_w24(program_id, sysvar_acct, withdrawal, delivery_digest)` moves the exact sysvar key/writability/signer check, the scoped `sysvar_acct.try_borrow_data()` call (whose `Ref` guard already dropped at the end of the original inner block before continuing), and `check_delivery_carrier_bytes_v1(...)`, returning `ProgramResult` via `?`. No account data or lamports are mutated.
3. `validate_verifier_and_proof_accounts_w24(master_acct, &master, registry_slice, verifier_acct, proof_acct, vcheck_acct, &req, current_slot)` moves the exact `authenticate_verifier_selection_v1` call, the five-way `verifier_acct` check (executable, non-signer, read-only, `supported_verifier_loader_24`, `auth.matches_verifier_owner`), the `auth.matches(...)` check, the three-way `proof_acct` check, and the five-way `vcheck_acct` check in identical order, returning `ProgramResult` via `?`. Because `auth` is never used after `auth.matches(...)` in `process_pair_forest_terminal_w24`, dropping it on helper return is identical.

**Differential verification (measured).** Inside `referee_pin2b_probes`, we additionally ran exhaustive differential comparisons between the pre-refactor inlined logic and the factored helper logic across `350` fee-and-hint combinations, `16` sysvar-and-carrier combinations, and `128` verifier/proof/vcheck flag combinations (`494 / 494` exact matches on both success value and `ProgramError` variant).
