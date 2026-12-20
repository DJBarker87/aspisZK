# Independent Referee Audit of Aspis V2-PIN-2

## Verdict: REJECT

We reject the V2-PIN-2 candidate at commit `554bf063a7041993c8352ed45557efcbc5be45a5` (Pool ELF `b3a7ba3e7b541e03d34adcea50a4fd8b5fc7d5b88b2ad13ebff70f24ec2cfa3d`, Pool Lean extraction `AspisV2Pool/Funs.lean` `6d5633234b79a6be6c63e8cfc8b85d1ec174a103754a5255c6ff83403ef3c9f8`). Reproducible reconstruction, SBF v3 ELF bit-identity, strict Charon/Aeneas/Lean extraction, genesis width-24 lifecycle execution, and one-transaction compute budgets below `1,300,000` CU all verified cleanly on `BUILD_HOST`. However, line-by-line V1 parity inspection and live LiteSVM execution uncovered a critical, directly exploitable vulnerability in `ASQ2` (`prepare_marker_account_24`) that allows an attacker to spend the same shielded note and the same nullifier roughly `128` times using distinct non-canonical off-curve PDA bump bytes, draining other depositors' funds from any SOL or SPL pool vault.

We also found two unported V1 release checks in `ASQ2` (discarded verifier-loader and owner authentication, and missing zero-check on unused vault hints during zero-fee transfers) and four surviving mutants out of fifteen single-check mutations against `v2_pin2_negative`, including a mutation that moves Stage 5 custody settlement ahead of Stage 4 return-data verification (`verify_return_data_w24`) without failing `asq2_bad_return_data_before_spl_custody_cpi`.

**Security objective status: Target not yet established.** More than `128` bits of classical security without grinding is not established for V2-PIN-2. First, Finding F1 breaks on-chain conservation of funds (`O1`, nullifier uniqueness) unconditionally. Second, even after F1 is corrected, the formal Lean refinement obligations connecting the extracted V2 verifier (`d43f8547...`) and Pool (`AspisV2Pool`) to the statement and soundness bounds remain open.

The frozen V2-PIN-1 verifier ELF (`86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d`, `1,751,744` bytes) is byte-identical to V2-PIN-1 and requires no changes. Remediation is confined to the Pool overlay (`docs/v2-128/pin2/pool_v2_pin2.py`), the Pool negative test suite (`docs/v2-128/pin2/v2_pin2_negative.rs`), and a fresh Pool SBF and strict Aeneas/Lean pin.

---

## Measurement and Provenance Labelling

Throughout this report we separate quantities into three classes:

- **Measured**: values obtained directly by executing commands, compilers, extractors, and LiteSVM binaries on `BUILD_HOST` under capped `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scopes (`-j 3`, release builds, swap off) from a fresh clone of commit `554bf063a7041993c8352ed45557efcbc5be45a5` in a new sibling workspace.
- **Estimated**: engineering cost estimates for unimplemented remediation options (such as B1 `create_with_seed` versus `find_program_address` compute overhead).
- **Proved**: mathematical or static-analysis statements established by direct code inspection or by the existing theorem dependencies cited in the repository.

No network transactions were submitted, nothing was deployed, no external processes were touched, and all wallets and simulator keys on `BUILD_HOST` were preserved intact.

---

## Ranked Findings

### F1 (Critical, Release Blocker): Non-Canonical `marker_bump` in `ASQ2` Enables ~128x Double-Spend and Total Vault Drain

**Location.** Reconstructed `programs/aspis-pool/src/pair_forest_w24.rs:1082-1120` (emitted by `docs/v2-128/pin2/pool_v2_pin2.py:1257-1295`), called from `ASQ2` at `pair_forest_w24.rs:1639-1647` with `marker_bump` read from untrusted instruction data at `pair_forest_w24.rs:1557`.

**V1 release check not ported.** In V1 release commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, `ASQ8` derives the nullifier marker account deterministically without any caller-supplied bump via B1 `Pubkey::create_with_seed(master, packed_sha256_seed, program_id)` (`programs/aspis-pool/src/nullifier.rs:137-161, 289-307`), while the legacy PDA helper enforces canonicality via `Pubkey::find_program_address` (`nullifier.rs:25-40`). By contrast, `ASQ2` accepts an unauthenticated byte `marker_bump: u8` from `instruction_data[431]` and checks only `stored_bump_address_matches(&[b"pair_nullifier24", master, &nf[..32], &nf[32..40], &[marker_bump]], program_id, marker.key)` (`pair_forest_w24.rs:1093-1102`), which calls `Pubkey::create_program_address` rather than `Pubkey::find_program_address`. As documented in `programs/aspis-pool/src/registry.rs:271-274`, `stored_bump_address_matches` does not establish canonicality and is sound only for accounts already created exclusively at canonical bumps. In `ASQ2`, `prepare_marker_account_24` creates the marker account itself via `invoke_signed` using that caller-supplied `marker_bump`.

**Mechanism and impact (proved and measured).** For any fixed `(master, nullifier)`, approximately `128` of the `256` byte values `b in 0..=255` yield valid off-curve program addresses `Pubkey::create_program_address(seeds || [b], program_id)`. Neither the STARK proof, the verifier return data, nor the delivery carrier binds `marker_bump`. An attacker who deposits one note can therefore replay the same note and the same nullifier against distinct fresh marker PDAs (one per valid off-curve bump), draining roughly `128` times the deposited value from the pool vault in a single note generation, and repeating with change notes to empty 100% of any SOL or SPL pool. This directly violates the conservation invariant `O1`, which models the marker address as a single-valued function of `(master, nullifier)`.

**Live LiteSVM confirmation (measured).** Against the reproduced V2-PIN-2 SBF ELFs (`aspis_pool.so` `b3a7ba3e...` and `aspis_r1_cost_probe_program.so` `86bd5702...`), we initialised a native SOL pool from genesis via `AS2I`, executed two `AS2D` deposits (an attacker deposit of `1,000` units = `1,000,000,000` lamports and a victim deposit of `1,000` units = `1,000,000,000` lamports), checkpointed via `AS2C`, and generated `ASQ2` withdrawals spending the exact same attacker note and exact same nullifier (`canonical bump = 255`) three times with three distinct off-curve bumps (`400` withdrawal + `37` fee = `437` units per spend):

| Spend | `marker_bump` | Canonical bump | Outcome | Measured CU | Cumulative vault outflow (lamports) | Cumulative destination inflow (lamports) |
| --- | ---: | ---: | --- | ---: | ---: | ---: |
| 1 | `255` | `255` | Accepted | `1,242,806` | `437,000,000` | `400,000,000` |
| 2 | `254` | `255` | Accepted | `1,247,542` | `874,000,000` | `800,000,000` |
| 3 | `252` | `255` | Accepted | `1,248,400` | `1,311,000,000` | `1,200,000,000` |

After three transactions, the attacker withdrew `1,311,000,000` lamports against a single `1,000,000,000`-lamport deposit, stealing `311,000,000` lamports directly from the victim's deposit.

**Recommended remediation (estimated CU impact).** Port V1's B1 `Pubkey::create_with_seed` nullifier marker (`nullifier.rs:137-161, 289-307`) to width-24 (hashing `b"pair_nullifier24"`, `master`, and the 40-byte canonical `Digest24` nullifier into a 32-byte ASCII seed derived from `master` under `program_id`), removing `marker_bump` completely. Adopting `create_with_seed` is strictly preferable to calling `Pubkey::find_program_address` on-chain: `create_with_seed` executes one SHA-256 hash at a constant cost (estimated `~250` CU), whereas `find_program_address` loops over bumps at roughly `~1,500` CU per trial and could erode the `25,498` CU worst-case headroom on `pool_rol127_wc_max_odd_prefunded` (`1,274,502` CU) when a nullifier happens to have a low canonical bump. Add a signed LiteSVM negative test that attempts a second spend of the same nullifier with a second off-curve bump (or mismatched seed) and verifies rejection with state unchanged.

---

### F2 (Medium, V1 Parity Omission): Discarded Verifier-Loader and Verifier-Owner Authentication in `ASQ2`

**Location.** `programs/aspis-pool/src/pair_forest_w24.rs:1650-1662` (`docs/v2-128/pin2/pool_v2_pin2.py:1825-1837`).

**V1 release check not ported.** In V1 `programs/aspis-pool/src/pair_forest_dispatch.rs:64-75, 184`, `ASQ8` captures the `AuthorizedVerifierSelectionV1` returned by `authenticate_verifier_selection_v1(...)` and enforces both `supported_loader(verifier_acct.owner)` and `auth.matches_verifier_owner(verifier_acct.owner)` (which enforces `bpf_loader_upgradeable::id()` under immutable-deployment policies). In `ASQ2`, line `1650` binds `let _auth = authenticate_verifier_selection_v1(...)?;` and discards `_auth`, checking only `!verifier_acct.executable || verifier_acct.is_signer || verifier_acct.is_writable`.

**Impact.** The Pool does not verify that the invoked verifier program is owned by the loader class required by the registry policy. While the registry entry already pins the verifier `Pubkey`, dropping `matches_verifier_owner` breaks defence-in-depth parity with V1 and silently weakens immutable-deployment policy enforcement.

**Remediation.** Retain `auth`, enforce `supported_loader(verifier_acct.owner)` and `auth.matches_verifier_owner(verifier_acct.owner)`, and add a signed LiteSVM negative test using an executable verifier account owned by an unsupported or policy-mismatched loader.

---

### F3 (Medium, Test-Suite Defect): Four of Fifteen Single-Check Mutations Survived `v2_pin2_negative`, Including Stage 4/Stage 5 Reordering

**Location.** `docs/v2-128/pin2/v2_pin2_negative.rs` (`as2i_duplicate_accounts` line 403, `as2d_amount_at_value_limit` line 812, `as2d_master_wrong_pda`, and `asq2_bad_return_data_before_spl_custody_cpi` lines 1265-1368).

**Findings (measured via mutation testing).** Removing one check at a time in `programs/aspis-pool/src/pair_forest_w24.rs`, rebuilding `aspis_pool.so` for SBF v3, and running `v2_pin2_negative` killed `11` of `15` mutants and let `4` survive:

1. **`M12_asq2_stage4_before_stage5` (most important).** We moved `settle_custody_w24(...)` ahead of `verify_return_data_w24(...)` in `ASQ2`. All `93/93` cases in `v2_pin2_negative` still passed, including `asq2_bad_return_data_before_spl_custody_cpi`. Inspection explains why: `asq2_bad_return_data_before_spl_custody_cpi` loads `spl_noop.so` as the mock verifier program. Because `spl_noop.so` returns without calling `sol_set_return_data`, `invoke_for_return_data_v1(...).ok_or(InvalidVerifierReturnData)?` rejects at `pair_forest_w24.rs:1703` before reaching either `verify_return_data_w24` or `settle_custody_w24`. Thus `asq2_bad_return_data_before_spl_custody_cpi` checks only that empty return data fails before custody CPI, and does not verify that `verify_return_data_w24` precedes `settle_custody_w24`.
2. **`M05_as2d_amount_value_limit`.** Removing `amount >= aspis_statement::VALUE_LIMIT` from both `AS2D` decoders did not fail `as2d_amount_at_value_limit`. Mutating `ix.data[88..92]` to `VALUE_LIMIT` changed `note_commitment_24_pool(...)` and therefore changed the target lane index, causing downstream rejection with `InvalidPoolStateAddress` (`0x4153_2009`) instead of `InvalidDepositAmount` (`0x4153_2018`). If a caller passes the lane corresponding to the commitment computed at `amount = VALUE_LIMIT` (with sufficient token balance), removing that check would allow an out-of-range deposit.
3. **`M01_as2i_native_duplicate_accounts`.** Removing `require_unique_accounts(accounts)?` in native `AS2I` did not fail `as2i_duplicate_accounts`, because cloning lane `0` into slot `2` (lane `1`) still fails downstream with `InvalidFreshAccount` (`0x4153_2035`) / PDA mismatch, and the test asserts only rejection rather than the specific duplicate-account error.
4. **`M14_as2d_master_pda_seed`.** Removing `stored_bump_address_matches` and `master.identity.pool` validation in `AS2D` did not fail `as2d_master_wrong_pda`, because the subsequent lane PDA check derives seeds from `master_acct.key` and fails downstream.

**Remediation.** For `M12`, add a test where the verifier returns well-formed program return data from `verifier_acct.key` whose fields fail `verify_return_data_w24` (for example, a real verifier CPI with a tampered change commitment or mismatched request field) and assert both `InvalidVerifierReturnData` and zero `Tokenkeg` CPI invocations in the transaction logs. For `M05`, compute the lane PDA for the `amount = VALUE_LIMIT` commitment (and fund the depositor) and assert `InvalidDepositAmount` (`0x4153_2018`). For `M01` and `M14`, assert exact `PoolV1ProgramError` codes in `v2_pin2_negative`.

---

### F4 (Low, V1 Parity Omission): Non-Zero Unused Vault Bump Hints Accepted on Zero-Fee Transfers

**Location.** `programs/aspis-pool/src/pair_forest_w24.rs:1620-1635` (`docs/v2-128/pin2/pool_v2_pin2.py:1795-1810`).

**V1 release check not ported.** V1 `programs/aspis-pool/src/pair_forest.rs:2602` rejects any zero-fee private transfer (`!withdrawal && fee_amount == 0`) carrying a non-zero `vault_authority` or `vault_token_account` bump hint. `ASQ2` ignores both hint bytes when `!withdrawal && fee_amount == 0`.

**Live LiteSVM confirmation (measured).** Our `referee_pin2_probes` harness submitted a valid genesis SOL zero-fee private transfer with trailing hints `[vault_auth_bump = 0xAA, vault_bump = 0xBB]`; the Pool ELF accepted it at `1,243,385` CU.

**Remediation.** Add the two-line check requiring `vault_auth_bump == 0 && vault_bump == 0` when `!withdrawal && fee_amount == 0`, with a negative test.

---

### F5 (Low, ABI Difference): `AS2D` Omits V1's Optional Encrypted-Note Payload

**Location.** `programs/aspis-pool/src/pair_forest_w24.rs:1770-1840` vs V1 `programs/aspis-pool/src/deposit_transport.rs`.

**Observation.** V1 `AS8D` accepts an optional opaque encrypted-note tail of `0..=POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES` bytes so recipient wallets can discover incoming deposits from transaction data. `AS2D` fixes instruction length at `92` bytes and rejects any trailing bytes (`as2d_trailing_data`). This does not affect on-chain soundness, but should be documented as an intentional V2 ABI simplification (or restored if wallet scanning relies on in-instruction encrypted note transport).

---

### F6 (Informational, Liveness): `ASQ2` Cannot Create Fresh Zeroed `RP24` Pages on Genesis or Page Rollover

**Location.** `programs/aspis-pool/src/pair_forest_w24.rs:1012-1080` and `docs/v2-128/pin2/v2_pin2_lifecycle_matrix.rs:560-582`.

**Observation.** Neither `AS2I`, `AS2D`, `AS2C`, nor `ASQ2` exposes an instruction that creates a zeroed Pool-owned `RP24` root-history page; `AS2D` creates and populates a page immediately in one transaction, whereas `ASQ2` requires any genesis (`next_leaf_index == 0`) or rollover (`next_leaf_index % 128 == 0`) output-lane page to exist already as a zeroed Pool-owned account. Consequently, an `ASQ2` payment cannot be the first append into an empty lane or the first append onto a new `128`-root page until an `AS2D` deposit opens or rolls that lane. The lifecycle matrix explicitly works around this at `v2_pin2_lifecycle_matrix.rs:560-582` by depositing `1` unit into every otherwise empty lane so all eight lanes have page `0` created before any `ASQ2` spend, while `v2_record_negative` and `v2_worst_cu` inject zeroed `RP24` accounts via `LiteSVM::set_account`. This behaviour matches V1 `ASQ8`, except that halving page capacity from `256` to `128` doubles rollover frequency (`1` rollover every `128` appends per lane).

---

## Check-by-Check Independent Audit Results

### Check 1: Fresh Reproduction, SBF ELFs, Strict Extraction, and `pin_check2.sh --host`

From a fresh clone of commit `554bf063a7041993c8352ed45557efcbc5be45a5` on `BUILD_HOST` in a new sibling workspace, we executed `docs/v2-128/pin2/prepare_v2_pin2.sh`, built both SBF v3 ELFs under `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` (`-j 3`, offline, locked), executed `docs/v2-128/pin2/emit_v2_pin2_pool.sh strict`, and ran `docs/v2-128/pin_check2.sh . --host ...` from the local worktree. Every hash, byte count, and Lean check reproduced bit-for-bit (all quantities **measured**):

| Stage / Artifact | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Measured SHA-256 / Result | Matches Pin |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| `prepare_v2_pin2.sh` (`AspisV2PoolPin2`, `850` files) | `0` | — | — | `0` | `f217cc9efa2ff400d48efc62703924059c5d226a4a6480087e37299968a7c676` | Exact |
| Pool SBF v3 (`aspis_pool.so`, `505,168` B) | `0` | `54.76` | `641,460` | `0` | `b3a7ba3e7b541e03d34adcea50a4fd8b5fc7d5b88b2ad13ebff70f24ec2cfa3d` | Exact |
| Verifier SBF v3 (`aspis_r1_cost_probe_program.so`, `1,751,744` B) | `0` | `41.27` | `635,440` | `0` | `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d` | Exact (V2-PIN-1) |
| Charon (`out.llbc`, `1,250` decls) | `0` | `93.00` | `874,328` | `0` | `73399b14fc291a184116b32c42fbe24e460556e68f4b1a8dd28cd462e9700be0` | Exact |
| Normalised LLBC inventory | `0` | `1.37` | `873,036` | `0` | `a6b8d81d5f5bafe3b413e32f230b1f073f727fc1596c7355d27933831a06712f` | Exact |
| Aeneas strict (`-abort-on-error`) | `0` | `254.74` | `6,220,408` | `0` | `AspisV2Pool/*.lean` (4 files) | Exact |
| `AspisV2Pool/Funs.lean` | — | — | — | — | `6d5633234b79a6be6c63e8cfc8b85d1ec174a103754a5255c6ff83403ef3c9f8` | Exact |
| `AspisV2Pool/FunsExternal_Template.lean` | — | — | — | — | `47c51eb3a55bb761e00e15213715c55f0687ceeb82a26b9a0d712869249c63dc` | Exact |
| `AspisV2Pool/Types.lean` | — | — | — | — | `2c3567965c1393b2aeaaa755be0c9a142a9dce5e428979e72dab86bf8ee459d8` | Exact |
| `AspisV2Pool/TypesExternal_Template.lean` | — | — | — | — | `35a52c2ffa51af11791d917a487cb85fa2097fc10ac9af09e4a0d7e062b6f6f4` | Exact |
| Lean `4.36.0-rc2` (`TypesExternal`, `Types`, `FunsExternal`, `Funs`) | `0` | `1.76` / `4.89` / `1.07` / `36.24` | `1,465,648` / `1,726,796` / `1,503,368` / `2,423,644` | `0` | `0` errors; `0` `sorry`, `0` `axiom`, `0` `opaque` | Exact |
| `docs/v2-128/pin_check2.sh . --host ...` | `0` | — | — | — | `48 passed, 0 failed` | Exact |

Check 1 passed completely.

---

### Check 2: Line-by-Line V1 Release Parity Audit and 15-Mutant Campaign

We compared the reconstructed `programs/aspis-pool/src/pair_forest_w24.rs` and `processor.rs` line by line against V1 commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` (`pair_forest.rs`, `pair_forest_accounts.rs`, `pair_forest_dispatch.rs`, `nullifier.rs`, `vault.rs`, `registry.rs`, `deposit_transport.rs`).

#### V1 Check Parity Matrix

| Check Category | V1 Release Reference (`43efee80`) | `AS2I` | `AS2D` | `AS2C` | `ASQ2` | Status |
| --- | --- | --- | --- | --- | --- | --- |
| Top-level stack height (`TRANSACTION_LEVEL_STACK_HEIGHT`) | `processor.rs:58` | Ported | Ported | Ported | Ported | Complete |
| Exact account count & `require_unique_accounts` | `pair_forest.rs:1463, 1829, 2124, 2412` | Ported | Ported | Ported | Ported | Complete (`M01` test gap, see F3) |
| Account owners, writability, non-signer on PDAs | `pair_forest_accounts.rs:55-120` | Ported | Ported | Ported | Ported | Complete |
| Payer signer + writable + `system_program::id()` | `pair_forest_accounts.rs:125-145` | Ported | Ported | Ported | Ported | Complete |
| Master/Lane/Checkpoint/RootPage PDA seeds & bumps | `pair_forest.rs` / `history.rs` | Ported | Ported | Ported | Ported | Complete (`M14` test gap, see F3) |
| Pre-existing PDA rent exemption & zero-data check | `pair_forest.rs:463-499` | Ported | Ported | Ported | Ported | Complete |
| Amount bounds (`0 < amount < VALUE_LIMIT`) & overflow | `pair_forest.rs:1126`, `vault.rs:45` | Ported (`decimals` bound) | Ported | N/A | Ported | Complete (`M05` test gap, see F3) |
| `initialized_lane_mask` & monotonic checkpoint progress | `pair_forest_accounts.rs:575-585` | Ported (`0xFF`) | Ported | Ported | Ported | Complete |
| Root-history `filled`, retained root, zero unused tail | `history.rs:170-260` | N/A | Ported | N/A | Ported | Complete |
| SPL mint owner/init/readonly/decimals, vault PDA, post-CPI delta | `vault.rs:60-290` | Ported | Ported | N/A | Ported | Complete |
| Nullifier marker canonicality / B1 `create_with_seed` | `nullifier.rs:137-161, 289-307` | N/A | N/A | N/A | **NOT PORTED** | **Critical F1** |
| Verifier loader & policy owner (`matches_verifier_owner`) | `pair_forest_dispatch.rs:64-75, 184` | N/A | N/A | N/A | **NOT PORTED** | **Medium F2** |
| Unused vault hints zero on zero-fee transfers | `pair_forest.rs:2602` | N/A | N/A | N/A | **NOT PORTED** | **Low F4** |
| Optional encrypted-note deposit payload | `deposit_transport.rs` | N/A | Omitted | N/A | N/A | ABI change F5 |

#### Mutation Testing Results (15 Single-Check Mutations, Measured)

Each mutant modified exactly one check in a separate scratch copy of `programs/aspis-pool/src/pair_forest_w24.rs`, rebuilt `aspis_pool.so` for SBF v3 under an 8 GiB scope, and executed `v2_pin2_negative`:

| Mutant ID | Check Removed / Altered | Expected Negative Test | Killed | Observed Result |
| --- | --- | --- | --- | --- |
| `M01` | `AS2I` native `require_unique_accounts` | `as2i_duplicate_accounts` | **No** | Survived; downstream `InvalidFreshAccount` (`0x4153_2035`) masked removal (F3) |
| `M02` | `AS2I` SPL `value_to_base_units_v1(VALUE_LIMIT-1, decimals)` | `as2i_spl_mint_decimals_overflow` | Yes | `as2i_spl_mint_decimals_overflow` unexpectedly succeeded |
| `M03` | `AS2I` SPL `mint.is_writable` check | `as2i_spl_mint_writable` | Yes | `as2i_spl_mint_writable` unexpectedly succeeded |
| `M04` | `require_program_owned_zeroed_24` rent-exemption check | `as2i_preexisting_underrent_master` | Yes | `as2i_preexisting_underrent_master` unexpectedly succeeded |
| `M05` | `AS2D` `amount >= VALUE_LIMIT` bound | `as2d_amount_at_value_limit` | **No** | Survived; shifted commitment lane hit `InvalidPoolStateAddress` (`0x4153_2009`) (F3) |
| `M06` | `AS2D` `initialized_lane_mask` bit check | `as2d_uninitialized_lane_mask` | Yes | `as2d_uninitialized_lane_mask` unexpectedly succeeded |
| `M07` | `AS2D` `retained != *expected_current_root` | `as2d_same_page_wrong_retained_root` | Yes | `as2d_same_page_wrong_retained_root` unexpectedly succeeded |
| `M08` | `AS2D` `!page_bytes_are_zero(&data[unused_start..])` | `as2d_same_page_nonzero_unused_tail` | Yes | `as2d_same_page_nonzero_unused_tail` unexpectedly succeeded |
| `M09` | `AS2D` SPL `validate_exact_deposit_delta_v1` | `as2d_spl_post_cpi_delta_mismatch` | Yes | `as2d_spl_post_cpi_delta_mismatch` unexpectedly succeeded |
| `M10` | `AS2C` `progress != 2` monotonicity check | `as2c_no_progress_rejected` | Yes | `as2c_no_progress_rejected` unexpectedly succeeded |
| `M11` | `AS2C` `initialized_lane_mask != ALL_LANES_MASK` | `as2c_master_incomplete_lane_mask` | Yes | `as2c_master_incomplete_lane_mask` unexpectedly succeeded |
| `M12` | `ASQ2` move Stage 5 custody before Stage 4 `verify_return_data_w24` | `asq2_bad_return_data_before_spl_custody_cpi` | **No** | Survived; `spl_noop.so` returned `None` at line `1703` before both stages (F3) |
| `M13` | `AS2D` `require_program_account(master_acct, program_id, false)` | `as2d_master_writable` | Yes | `as2d_master_writable` unexpectedly succeeded |
| `M14` | `AS2D` master PDA seed + `identity.pool` check | `as2d_master_wrong_pda` | **No** | Survived; downstream lane PDA derivation from `master_acct.key` masked removal (F3) |
| `M15` | `AS2C` `require_program_account(lane_acct, program_id, false)` | `as2c_lane_wrong_owner` | Yes | `as2c_lane_writable` unexpectedly succeeded (first affected test in order) |

Overall mutation kill rate: `11 / 15` killed (`73.3%`).

---

### Check 3: Stage 4 Return-Data Check Precedes Stage 5 Custody Settlement in `ASQ2`

**Static verification (proved).** In `programs/aspis-pool/src/pair_forest_w24.rs:1690-1735`, `ASQ2` executes stages strictly in order:

1. Line `1690`: `invoke_for_return_data_v1(...)?.ok_or(InvalidVerifierReturnData)?` runs the verifier CPI and requires non-empty return data.
2. Line `1704`: `if ret_prog != *verifier_acct.key` authenticates the return-data emitter.
3. Line `1710`: `verify_return_data_w24(&req, master_acct.key, &lane, &ret_bytes)?` decodes the 888-byte return payload and validates the statement binding, anchor, nullifier, payment fields, change commitment, and afterstate.
4. Line `1713`: `settle_custody_w24(...)` executes SPL Token or native SOL custody transfers and post-CPI exact delta checks.
5. Line `1723`: `write_terminal_state_w24(...)` commits the updated lane, root-history page, and nullifier marker.

No earlier path in `ASQ2` invokes `transfer_lamports_v1`, SPL Token transfer, or `settle_custody_w24`. Only marker rent-funding/creation from the fee payer (`prepare_marker_account_24` at line `1639`, paid by `payer_acct`, never the vault) runs before Stage 3. As documented in Finding F3 (`M12`), however, the negative test `asq2_bad_return_data_before_spl_custody_cpi` does not exercise line `1710` because `spl_noop.so` fails earlier at line `1703`.

---

### Check 4: Width-24 Tree From Genesis (Zero Pre-Seeded Pool State)

**Harness inspection (proved).** Direct inspection of `docs/v2-128/pin2/v2_pin2_lifecycle_matrix.rs` confirms that both the SOL and SPL lifecycle runs start with zero pre-seeded Pool accounts: explicit `ensure!(s.get_account(...).is_none())` assertions verify that the master PDA, vault PDA, and all eight lane PDAs do not exist prior to `AS2I`. Each run executes `AS2I` (creating master, vault, and all eight empty width-24 lanes with `PAIR_EMPTY_ROOTS_24[20]`), followed by `AS2D` deposits (`8` for SOL, `9` for SPL, covering all eight lanes and building real width-24 Merkle roots on-chain), followed by `AS2C` checkpoint `0` (computing the on-chain Poseidon2-24 super-root from the eight live lane accounts), followed by four `ASQ2` payments per asset class spending notes created by those deposits against checkpoint `0`, and finally `AS2C` checkpoint `1`. The only non-Pool pre-seeded accounts are the external verifier registry/entry accounts and the verifier-check account (`vcheck`).

**Fresh empty-cache execution (measured).** We ran `v2_pin2_lifecycle_matrix` on `BUILD_HOST` with an empty proof-cache directory so all eight genesis STARK proofs were generated and verified fresh (`41.28` s wall time, `70,708` KiB peak RSS, `0` swaps). Each transaction succeeded in one transaction with exact CU parity against `docs/v2-128/v2-pin2-evidence/v2_pin2_lifecycle_matrix.json`:

- `AS2I` peak: `105,587` CU (SPL; SOL `93,090` CU).
- `AS2D` peak: `725,514` CU (SPL; SOL `720,808` CU).
- `AS2C` peak: `269,987` CU (SPL checkpoint `0`; SOL checkpoint `0` `265,487` CU, checkpoint `1` `266,835` CU; SPL checkpoint `1` `267,066` CU).
- `ASQ2` peak: `1,267,465` CU (`SPL-withdrawal-fee37`, headroom `32,535` below `1,300,000`).

---

### Check 5: Runtime Suites and Worst-Case Deposit/Checkpoint/Init CU Search

All five existing LiteSVM suites and our custom worst-case CU probe binary (`referee_pin2_probes`) were compiled in release mode (`20.04` s, `440,040` KiB peak RSS, `0` swaps) and run under 8 GiB `systemd-run` scopes against the reproduced ELFs (`aspis_pool.so` `b3a7ba3e...`, `aspis_r1_cost_probe_program.so` `86bd5702...`):

| Suite | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Cases Passed | Measured Peak CU | Headroom vs `1,300,000` |
| --- | ---: | ---: | ---: | ---: | --- | ---: | ---: |
| `v2_pin2_lifecycle_matrix` (empty cache) | `0` | `41.28` | `70,708` | `0` | Full SOL + SPL genesis | `1,267,465` (`ASQ2`) / `725,514` (`AS2D`) | `+32,535` |
| `v2_pin2_negative` | `0` | `0.63` | `20,848` | `0` | `93 / 93` (`83` neg, `10` pos) | `722,512` (`AS2D`) | `+577,488` |
| `v2_record_negative` | `0` | `1.08` | `50,872` | `0` | `61 / 61` | `1,268,811` (prefunded marker) | `+31,189` |
| `f5w24_matrix` | `0` | `0.14` | `31,972` | `0` | `8 / 8` | `1,265,865` (`SPL-withdrawal-fee37`) | `+34,135` |
| `v2_worst_cu` (`1.5M` trials/case) | `0` | `90.50` | `66,040` | `0` | `11 / 11` | `1,274,502` (`pool_rol127_wc_max_odd_prefunded`) | `+25,498` |
| `referee_pin2_probes` (9 worst-case probes) | `0` | `24.01` | `70,220` | `0` | `9 / 9` CU probes + exploit | `730,046` (`AS2D` rollover prefunded) | `+569,954` |

#### Worst-Case `AS2I`, `AS2D`, and `AS2C` Search Beyond the Worker's Matrix (Measured)

We probed heavier inputs than the worker's lifecycle matrix: prefunding every created PDA (which forces the `allocate + assign + transfer` CPI sequence instead of a single `create_account`), maximum legal SPL decimals (`13`, since `(VALUE_LIMIT - 1) * 10^13 < 2^64` while `10^14` overflows `u64`), maximum legal deposit amount (`VALUE_LIMIT - 1 = 536,870,911`), page-boundary rollover (`127 -> 128`, opening page `1`), tree-capacity last leaf (`1,048,575 -> 1,048,576`, leaf `2^20 - 1` on page `8191`), and checkpointing at full lane capacity (`2^20` on all eight lanes) with `seq = u64::MAX - 1`:

| Probe Case | Measured CU | Delta vs Worker Matrix Peak |
| --- | ---: | ---: |
| `as2i_spl_all_10_pdas_prefunded` (`decimals = 13`) | `135,031` | `+29,444` (vs `105,587`) |
| `as2i_sol_all_10_pdas_prefunded` | `122,535` | `+29,445` (vs `93,090`) |
| `as2d_spl_genesis_d13_max_amt_prefunded_page0` | `725,536` | `+22` (vs `725,514`) |
| `as2d_spl_rollover_127_fresh` (page `0` -> fresh page `1`) | `727,084` | `+1,570` |
| `as2d_spl_rollover_127_prefunded` (page `0` -> prefunded page `1`) | `730,046` | `+4,532` (new `AS2D` peak) |
| `as2d_spl_tree_boundary_last_leaf_fresh` (`1,048,575 -> 1,048,576`) | `724,578` | `-936` |
| `as2d_spl_tree_boundary_last_leaf_prefunded` (`1,048,575 -> 1,048,576`) | `727,540` | `+2,026` |
| `as2d_sol_tree_boundary_last_leaf_prefunded` (`1,048,575 -> 1,048,576`) | `715,294` | `-5,514` (vs SOL `720,808`) |
| `as2c_prefunded_max_lanes_max_seq` (all 8 lanes `2^20`, `seq = u64::MAX - 1`) | `272,224` | `+2,237` (vs `269,987`) |

Because `append_one_24_pool` always executes `20` Poseidon2-24 compressions regardless of the leaf index's bit pattern, the true `AS2D` peak occurs on a prefunded SPL page-rollover (`730,046` CU, still `569,954` CU below `1,300,000`). Every operation across `AS2I`, `AS2D`, `AS2C`, and `ASQ2` executes in a single transaction within `1,300,000` CU.

---

### Check 6: Soundness Assumption Review

1. **Nullifier uniqueness (`O1`) — BROKEN by F1.** As proved and measured in Finding F1, accepting an unauthenticated `marker_bump` with `stored_bump_address_matches` breaks `O1` completely. No soundness bound holds for the V2-PIN-2 Pool until F1 is fixed.
2. **Root-history page size (`128` roots per `RP24` page vs V1 `256` roots per `RP` page) — no soundness loss.** Each `Digest24` occupies `40` bytes, so `256 * 40 + 64 = 10,304` bytes exceeds Solana's `10,240`-byte per-CPI allocation limit, whereas `128 * 40 + 64 = 5,184` bytes fits. Root-history pages are append-only, immutable once written, indexed unboundedly up to `8,192` pages per lane (`8,192 * 128 = 2^20`), and checkpoints are permanent immutable PDAs. Halving page capacity affects only rollover frequency (F6), not soundness.
3. **Empty-root convention `zeroDigest24` (`PAIR_EMPTY_ROOTS_24[0] = [0; 10]`) — preserves V2-PIN-1 assumption, must stay tracked.** Unlike V1 (`POOL_V1_PAIR_EMPTY_ROOTS_V1[0]`, a domain-separated hash), width-24 uses the all-zero digest `[0; 10]` at leaf height `0` (matching `f5w24_statement.py` and `UtxoConservation24.lean`), and `AS2I`/`AS2D`/`AS2C`/`ASQ2` compute `PAIR_EMPTY_ROOTS_24` consistently via `poseidon24_compress_24`. Any adversary finding a node zero-preimage `H(a, b) = zeroDigest24` (`SeqNodeZeroPreimage24`) could forge membership against an empty subtree. Under the ideal-permutation model for Poseidon2-24 (`10` `M31` limbs, digest space `(2^31 - 1)^10 ≈ 2^310`), the probability of finding a zero-preimage in `t` queries is `O(t / 2^310)`, already accounted for inside `epsP2Coll24 t`. V2-PIN-2 introduces no new weakening beyond V2-PIN-1 here, provided `SeqNodeZeroPreimage24` remains an explicit term in the final security theorem.
4. **Permissionless checkpointing (`AS2C`) — no soundness loss.** Both V1 `AS8C` and V2 `AS2C` are permissionless, require strict monotonic lane advancement across all eight Pool-owned lane PDAs, and recompute the Poseidon2-24 super-root on-chain. No caller can forge a checkpoint root or roll back lane progress.
5. **Cross-version Pool separation (`AS2I` vs `AS8I`) — sound.** Both share `PoolV1PairForestMasterV1` (`ASPM`, byte `6 = 1`), so a single deployed Pool program hosts at most one pool (V1 or V2) per asset mint; distinct lane sizes and magics (`928` B `ASPF24L1` vs `736` B `ASPL`), root-page magics (`RP24` vs `RP`), and checkpoint magics (`CP24` vs `CP`) prevent cross-version account confusion once initialised.
6. **`NEW_APPEND_V1` refactor in `pair_forest.rs` — semantically equivalent.** The local rename inside `pair_forest.rs` preserves V1 semantics verbatim; `note_commitment_24_pool` and `append_one_24_pool` match `aspis_statement::poseidon24::note_commitment_24` and `IncrementalMerkleTree24::append_one`.

---

## Mandatory Remediation Checklist Before Resubmission

1. **Fix F1 (Critical):** Replace caller-supplied `marker_bump` + `stored_bump_address_matches` in `prepare_marker_account_24` with V1's deterministic zero-bump B1 `create_with_seed` nullifier marker (`nullifier.rs:137-161, 289-307`), remove `marker_bump` from `ASQ2` instruction data (or enforce `find_program_address` canonicality if PDA layout is retained, while re-verifying worst-case CU `< 1,300,000` across low-bump nullifiers), and add a signed LiteSVM negative test verifying that replaying the same nullifier with any alternate bump/address is rejected.
2. **Fix F2 (Medium):** Restore `supported_loader(verifier_acct.owner)` and `auth.matches_verifier_owner(verifier_acct.owner)` in `ASQ2` (`pair_forest_w24.rs:1650-1662`), with a negative test.
3. **Fix F3 (Medium):** Strengthen `v2_pin2_negative` so all four surviving mutants (`M01`, `M05`, `M12`, `M14`) are killed — in particular, test `verify_return_data_w24` ordering against a verifier returning non-empty return data from `verifier_acct.key` so moving Stage 5 ahead of Stage 4 fails the test.
4. **Fix F4 (Low):** Require `vault_auth_bump == 0 && vault_bump == 0` on zero-fee private transfers in `ASQ2`, with a negative test.
5. **Re-pin Pool artifacts only:** Rebuild `aspis_pool.so`, re-run `emit_v2_pin2_pool.sh strict`, confirm `0` Lean errors and `0` `sorry`/`axiom`/`opaque`, re-run all five runtime suites (`v2_pin2_lifecycle_matrix`, `v2_pin2_negative`, `v2_record_negative`, `f5w24_matrix`, `v2_worst_cu`) confirming `< 1,300,000` CU in one transaction each, and confirm the verifier ELF remains byte-identical (`86bd5702...`).
