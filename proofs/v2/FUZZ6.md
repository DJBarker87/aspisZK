# V2-PIN-6 LiteSVM conformance and robustness suite

I built and ran a signed LiteSVM conformance and robustness suite against all four pinned [V2-PIN-6](V2-PIN-6.md) SBF v3 programs without modifying any program binary. Across 3,056 signed transactions (82 accepted and 2,974 rejected), every accepted input settled a valid payment or lifecycle transition and every rejected input returned an error while leaving all protected accounts byte-for-byte unchanged. Zero inputs violated this contract, so no failure reproducer is required. The largest measured compute use across all accepted transactions was 1,268,333 CU on a fee-paying SPL withdrawal (`ASQ2_SPL-withdrawal-fee37`), with every single-transaction `ASQ2` verification and settlement completing after staging a 65,372-byte proof.

## Pinned programs and test contract

The harness [v2_pin6_fuzz6.rs](fuzz6/v2_pin6_fuzz6.rs) loads the four compiled V2-PIN-6 binaries recorded in [pin18/pin18-elf.tsv](pin18/pin18-elf.tsv) into LiteSVM 0.16.0 (Agave 4.2.1, `solana-sbpf` 0.21.1, 256 KiB heap) with transaction signature verification enabled and checks every SHA-256 digest before running a transaction.

| Program | Bytes | SHA-256 (first 8 hex) |
|---|---:|---|
| `aspis_pool.so` | 313,088 | `74863c57` |
| `aspis_r1_cost_probe_program.so` (verifier) | 979,976 | `e164995b` |
| `aspis_registry.so` | 179,312 | `0ff3ed91` |
| `aspis_upload.so` | 19,512 | `cd59a36c` |

Valid transactions run under a signed limit of 1,299,999 CU (`1,400,000` CU for the two auxiliary multi-decimal `ASQ2` checks, both of which also finished below 1,299,999 CU). Negative transactions run under Solana's 1,400,000 CU ceiling so that a malformed input cannot appear rejected merely by exhausting a tighter compute cap, and every negative call expires the blockhash beforehand so the runtime never short-circuits with `AlreadyProcessed`. Before and after each negative transaction, the harness snapshots all pool, lane, checkpoint, root-page, nullifier-marker, vault, token, mint, registry, verifier-checkpoint, and upload accounts and asserts full byte equality on data, lamports, owner, and executable flags, together with unchanged data, owner, and executable flags on the transaction fee payer. Across all 2,974 rejections, zero transactions hit the compute budget and zero accounts changed.

## Test families and measured counts

All counts below are measured from the full release-mode run archived in [fuzz6_results.json](fuzz6/evidence/fuzz6_results.json).

| Input family | Total | Accepted | Rejected | Anomalies | Largest CU |
|---|---:|---:|---:|---:|---:|
| `valid_lifecycle_and_payments` | 59 | 59 | 0 | 0 | 1,268,333 |
| `truncated_and_malformed_proof` | 186 | 0 | 186 | 0 | 0 |
| `section_boundary_bitflips` | 380 | 0 | 380 | 0 | 0 |
| `non_canonical_field_elements` | 191 | 0 | 191 | 0 | 0 |
| `account_order_owner_signer_writable` | 185 | 4 | 181 | 0 | 1,268,333 |
| `duplicated_accounts` | 423 | 0 | 423 | 0 | 0 |
| `nullifier_reuse` | 17 | 0 | 17 | 0 | 0 |
| `expired_payments` | 47 | 5 | 42 | 0 | 1,268,333 |
| `spl_mint_and_decimals` | 68 | 14 | 54 | 0 | 1,268,323 |
| `randomized_fuzz_wave` | 1,500 | 0 | 1,500 | 0 | 0 |
| Total | 3,056 | 82 | 2,974 | 0 | 1,268,333 |

The valid lifecycle suite initialises fresh SOL and 6-decimal SPL pools from empty state via `AS2I`, performs nine `AS2D` deposits per pool (including sequential same-owner deposits in lane 0 to confirm distinct Pool-derived salts), creates checkpoint 0 via `AS2C`, stages each 66,220-byte buffer (848-byte candidate afterstate followed by the 65,372-byte `ASPIS5F5` proof) through `aspis_upload.so` `Write` transactions, settles all eight payment combinations (SOL and SPL, private transfer and withdrawal, fee 0 and fee 37) via `ASQ2`, closes each upload buffer via `aspis_upload.so` `Close` with exact lamport refund, and creates checkpoint 1. It also exercises direct verifier `ASQ2`, verifier `close_checkpoint`, and the full `aspis_registry.so` lifecycle (`Initialize`, `ScheduleProfile`, `Pause`, `Unpause`, `Activate`, compatible-replacement `Retire`, and `Freeze`).

The truncated and malformed suite resizes the staged proof account to 41 lengths ranging from 0 bytes through every internal proof-section offset up to 67,000 bytes (excluding 66,220) and submits each length through both Pool `ASQ2` and direct verifier `ASQ2`. It also corrupts every byte of the 8-byte `ASPIS5F5` magic, substitutes invalid variant tags and nonzero reserved header bytes, submits all-zero, all-`0xff`, and random 66,220-byte buffers, corrupts semantic row tags and payload lengths across rows 0 to 27, tests 15 invalid Pool `ASQ2` instruction lengths (including 429 bytes missing the required 4-byte bump-hint suffix) and all four bump-hint bytes, and submits retired width-8 opcodes (`AS8I`, `AS8C`, `AS8D`, `ASQ8`, verifier `[3, 10]` and `[3, 11]`) and malformed `close_checkpoint` instructions.

The section-boundary bitflip suite flips both bit 0 (`0x01`) and bit 7 (`0x80`) at the first and last byte of every section and sub-section of the 66,220-byte staged account on `SPL-withdrawal-fee37` (candidate afterstate root and frontier slots, proof header, semantic `c1_root`, all ten sumcheck rounds, row 27 claims, all three out-of-domain endpoints, inactive value, both fold rounds, folded root, final message, `c1`/`c2`/folded leaves and salts across queries 0, 10, and 20, all three Merkle sibling slots including the boundary between the last active sibling and the first unused zero sibling as well as the final trailing unused byte, all six certificate rounds, and geometry hints), plus all 28 top-level section boundaries on `SPL-transfer-fee37`. Every one of the 380 single-bit changes is rejected with no state change.

The non-canonical field-element suite writes `P = 2^31 - 1`, `P + 1`, `u32::MAX - 1`, and `u32::MAX` into every field-element region of the staged proof, the candidate afterstate, the 316-byte `PaymentPublic24` statement (both withdrawal and transfer variants, together with out-of-range amounts, fees, and nonzero withdrawal padding), `AS2D` owner limbs and bounds, `AS2I` `asset_id`, and on-chain lane and checkpoint account roots and frontiers. All 191 inputs are rejected.

The account-structure suites test every adjacent account swap and key cross-role swaps across Pool `ASQ2` (SPL and SOL), `AS2I`, `AS2D`, `AS2C`, direct verifier `ASQ2`, `close_checkpoint`, `aspis_upload`, and `aspis_registry`. They mutate the on-chain owner of each account to a foreign or wrong program, strip `is_signer` from each required signer using a distinct transaction fee payer so the program executes, attach genuine extra signatures to keypair-backed non-signer accounts (`dest`, `payout`, `source`, and `proof`), and flip `is_writable` on every account slot. In addition, the duplicated-accounts suite exhaustively tests every unordered pair of distinct account slots in SPL `ASQ2` (all 171 pairs), SOL `ASQ2` (all 120 pairs), direct verifier `ASQ2` (all 21 pairs), SPL `AS2D` (all 28 pairs), `AS2C` (all 66 pairs), key `AS2I` pairs, auxiliary programs, and missing or extra trailing accounts, rejecting all 423 cases.

Two runtime and wire-format details were confirmed during account-flag testing. First, Solana's Agave transaction sanitizer demotes `is_writable = true` to `false` on reserved non-writable keys (`system_program::ID` and `sysvar::instructions::ID`) before program execution; marking either account writable in `AccountMeta` therefore reaches the Pool as read-only and executes the exact valid payment (accounting for the four accepted transactions in `account_order_owner_signer_writable`, leaving both reserved accounts unchanged), whereas flipping `is_writable` on every non-reserved account is rejected. Second, the Pool `ASQ2` entrypoint enforces an exact 433-byte instruction payload (`PairForestTerminalRequest24` plus four bump-hint bytes) and rejects 429-byte payloads with `InvalidInstructionData`, while the direct verifier adapter enforces an exact 429-byte payload.

The nullifier-reuse suite replays all eight settled payments with fresh blockhashes, submits a second distinct genuine STARK proof (different withdrawal amount and change commitment) spending an already-consumed nullifier, and tests seven pre-occupied or misowned nullifier-marker PDAs. All 17 cases reject before invoking the verifier CPI and leave all accounts unchanged.

The expiry suite accepts boundary clocks equal to `expiry - 1`, `expiry`, and `u32::MAX` (against a proof with `expiry = u32::MAX`), and rejects clocks at `expiry + 1`, `expiry + 100`, `u32::MAX` (against `expiry = 300`), `2^32`, and `u64::MAX`, as well as a genuine proof generated for an already-past expiry (`100` at clock `150`), all with `PaymentExpired` (`0x4153_203B`) before the verifier CPI. Post-proving expiry edits and byte flips reject at the Pool clock check when the edited slot falls below the clock and inside the verifier CPI otherwise.

The SPL mint and decimals suite runs valid `AS2I` and `AS2D` transactions across mint decimals 0, 1, 3, 9, 12, and 13 and full end-to-end `AS2I`/`AS2D`/`AS2C`/`ASQ2` fee-37 withdrawals at decimals 9 (`unit = 1,000,000`) and 0 (`unit = 1`), checking exact base-unit balance deltas. It rejects out-of-range decimals (`19`, `20`, `128`, `255`), overflowing `AS2I` decimals (`14`, `15`, `18`, where `(VALUE_LIMIT - 1) * 10^(d - 3)` exceeds `u64::MAX`), `AS2D` u64 overflow at decimal 18, insufficient vault balance when decimals are raised above the funded scale, wrong mint accounts (both same-decimal and different-decimal mints), token accounts holding a mismatched mint, malformed or Token-2022-sized mints and token accounts, wrapped-SOL or delegated/frozen token accounts, wrong token programs (including Token-2022), and SOL/SPL instruction cross-confusion.

The deterministic fuzz wave uses a seeded `xoshiro256**` generator (`0x5632_5049_4E36_465A`) to execute 1,500 additional signed LiteSVM transactions: 600 mutated `ASQ2` proofs, statements, checked carrier fields, and expired clocks across all eight payment fixtures, 400 mutated account lists (random swaps, duplications, non-reserved writable flips, and truncations), 250 random raw instruction buffers across Pool, Verifier, Upload, and Registry, and 250 mutated `AS2D` headers and non-canonical owner limbs. All 1,500 were rejected with zero state changes.

## Compute units across accepted inputs

Every one of the 82 accepted transactions recorded its exact LiteSVM compute consumption in [fuzz6_results.json](fuzz6/evidence/fuzz6_results.json).

| Program | Instruction | Accepted count | Minimum CU | Largest CU | Largest case |
|---|---|---:|---:|---:|---|
| `aspis_pool` + verifier | `ASQ2` | 19 | 1,245,431 | 1,268,333 | `ASQ2_SPL-withdrawal-fee37` |
| `aspis_r1_cost_probe_program` | `ASQ2` (direct) | 1 | 1,202,079 | 1,202,079 | `verifier_direct_ASQ2_spl_wd` |
| `aspis_pool` | `AS2D` | 24 | 738,365 | 758,197 | `valid_spl_dec1_AS2D` |
| `aspis_pool` | `AS2C` | 4 | 265,502 | 269,951 | `SPL_AS2C_0` |
| `aspis_pool` | `AS2I` | 8 | 92,058 | 137,058 | `valid_spl_dec1_AS2I` |
| `aspis_registry` | `ScheduleProfile` | 2 | 8,606 | 8,606 | `registry_v1_schedule` |
| `aspis_registry` | `Retire` | 1 | 6,974 | 6,974 | `registry_v1_retire` |
| `aspis_registry` | `Initialize` | 1 | 5,858 | 5,858 | `registry_v1_initialize` |
| `aspis_registry` | `Activate` | 2 | 4,848 | 4,848 | `registry_v1_activate` |
| `aspis_registry` | `Pause` / `Unpause` | 2 | 2,508 | 2,508 | `registry_v1_pause` |
| `aspis_registry` | `Freeze` | 1 | 2,491 | 2,491 | `registry_v1_freeze` |
| `aspis_upload` | `Close` | 8 | 1,155 | 1,155 | `upload_close_SOL-transfer-fee0` |
| `aspis_r1_cost_probe_program` | `close_checkpoint` | 1 | 988 | 988 | `verifier_close_checkpoint` |
| `aspis_upload` | `Write` (900 B chunk peak) | 8 | 836 | 836 | `upload_stage_SOL-transfer-fee0` |

Across the 19 accepted `ASQ2` transactions, the primary eight-payment matrix spans 1,245,431 CU (`SOL-withdrawal-fee0`) to 1,268,333 CU (`SPL-withdrawal-fee37`, 31,667 CU below 1,300,000), while the 0-decimal and 9-decimal SPL fee-37 withdrawals measure 1,268,323 CU (vault-authority bump 255) and 1,266,171 CU (vault-authority bump 254). All SPL mints tested in this suite have vault-authority bump 254 or 255; [CUBUDGET.md](CUBUDGET.md) records that an SPL mint with a lower vault-authority bump such as 241 adds 3,000(254 - b) CU for the two authority searches and reaches 1,309,537 CU on a fee-paying SPL withdrawal.

## Reproduction and provenance

All builds and runs executed on `BUILD_HOST` in an isolated sibling copy of the prepared V2-PIN-6 harness workspace using [fuzz6/run_fuzz6.sh](fuzz6/run_fuzz6.sh), compiled with `cargo build --release --offline --locked -j 2` and run inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`.

| Step | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Receipt |
|---|---:|---:|---:|---:|---|
| Release build (`v2_pin6_fuzz6`) | 0 | 3.46 | 381,156 | 0 | [build_fuzz6.time](fuzz6/evidence/build_fuzz6.time) |
| Full run, warm proof cache (3,056 txs) | 0 | 1.62 | 61,760 | 0 | [run_fuzz6.time](fuzz6/evidence/run_fuzz6.time) |

When five fresh genuine proofs were generated prior to the final cached run, the combined prove-and-test run exited 0 in 25.31 s at 101,292 KiB peak RSS with zero swaps. After collecting the receipts under `docs/v2-128/fuzz6/evidence/`, the temporary build-host workspace and its `harness-target/` output were deleted. To reproduce from an isolated sibling copy `WORK` of the prepared V2-PIN-6 harness workspace:

```sh
bash docs/v2-128/fuzz6/run_fuzz6.sh "$WORK"
```

This suite exercises compiled V2-PIN-6 binaries empirically in LiteSVM on branch `v2-128-fuzz6n` and does not discharge the remaining formal verification or compute-ceiling obligations tracked in [V2-PIN-6.md](V2-PIN-6.md) and [CUBUDGET.md](CUBUDGET.md).
