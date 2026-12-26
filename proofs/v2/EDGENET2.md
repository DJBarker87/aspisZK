# V2-PIN-5-EDGENET: Pool with a self-deployed delivery carrier, payment matrix on Edgenet

Label: **V2-PIN-5-EDGENET, not the proven pin.** The variant differs from V2-PIN-5 in one constant of the Pool and the helper, the program ID of the delivery carrier. Nothing under `pin5/` or its overlay chain was changed, and no V2-PIN-5 artefact is replaced: the pinned Pool ELF `48502802...` still reproduces from the pinned tree (rebuilt below). This record concerns deployment and runtime on a test cluster. The security target, the Lean refinement obligations of [V2-PIN-5.md](V2-PIN-5.md), and the claim for a recipient wallet decrypting delivered notes (section 6) remain open.

Everything ran on `BUILD_HOST` against the public endpoint `https://edgenet.solana.com`, with throwaway keys (the existing Edgenet payer and program keys of [EDGENET.md](EDGENET.md) plus two new program keys), in `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes with `-j3` or less. Nothing was sent to devnet or mainnet. Quantities below are measured unless marked.

## 1. The change

V2-PIN-5 checks that instruction `i-1` of a settlement transaction is addressed to `POOL_V1_DELIVERY_CARRIER_PROGRAM` (`programs/aspis-pool/src/pair_forest.rs`, `check_delivery_carrier_bytes_v1`, comparison `sysvar_data[program..program + 32] != POOL_V1_DELIVERY_CARRIER_PROGRAM[..]`). The constant is a `[u8; 32]` in `crates/aspis-statement/src/pool_v1/delivery_digest.rs` and holds the SPL Noop ID. The compiled Pool contains it as four 64-bit immediates, which explains why [EDGENET.md](EDGENET.md) found no 32-byte literal in the ELF. The unchanged DEVNET5 helper builds the carrier instruction from the same constant.

[edgenet2/edgenet_carrier_overlay.py](edgenet2/edgenet_carrier_overlay.py) rewrites that array and its doc comment, and refuses to run unless the existing array is the SPL Noop ID. The diff ([edgenet2/carrier_constant.diff](edgenet2/carrier_constant.diff)) is the array (32 numbers) plus one comment line. The verifier, registry and upload programs are unchanged and were not redeployed. The overlay was applied to a tree that passes `sha256sum -c pin5/pin5-sources.sha256` (11/11); the original `delivery_digest.rs` has SHA-256 `9f6f9a27782bf3b93d7f4de625819e330fc1aaf186db24df2f38554c54334960` and the variant `f656878cd97ac60db36ff319508e105aba887154f5fe2332c5f56792f3fd19cd`.

| Item | Value |
|---|---|
| Carrier program ID | `H6mpxYJ8neJVDgANajj94TRssbaybkcTCMbug7a7Wdbq` (ProgramData `EubNNbrzLRU54VqdHdD34rLv3q7cnjoW4BziNnqthy6P`) |
| Carrier ELF | `spl-noop 1.0.0` (crates.io source: `Cargo.toml` SHA-256 `082e3860...`, `src/lib.rs` `497aaf87...`), `cargo-build-sbf --tools-version v1.57 --arch v3 --offline`, `15,408` bytes, SHA-256 `36fc201be75f111077449c2b9e49928e01e0c44bf4612963992bc0634875953b`, 34 s |
| Carrier deploy signature | `5tHBbNPrLTXwoycR5Jief3uMpQmuaqdJK3vqFyZQZrTdUmYFU8CDaM2mnwvGUbtf26JJL4XEmRUX3q8uKECUJ8em` (upgradeable, authority the throwaway payer; not finalised) |
| Canonical Pool rebuild | `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765` (reproduces the pin; 62.3 s, 640,552 KiB) |
| Variant Pool ELF | `e883289208f902849da22e47773e9aca446fe7a499a16f16b949d6dca0891e07`, `505,272` bytes (same size), 73.2 s, 640,572 KiB |
| Byte difference canonical vs variant | 31 bytes in four groups at file offsets 172,804-172,815, 172,836-172,847, 172,868-172,879 and 172,932-172,942, exactly the four `lddw` immediates holding the old and new 32 bytes; no other byte differs |
| Helper built with the variant tree | `v2_devnet5_helper`, SHA-256 `afac8a72738ed6403e2ecc425e47ecbb685142d27a9359d1e66c923e156004fb`, 140.6 s, 639,384 KiB |
| In-place Pool upgrade | program `6wX7iorxHrJQWCJeBysxdu8tssuTyigZFMsJu8hn9LpY`, signature `B7zwdYJX2soAgijW71VkQAEgTEN8CKdz6WD1pQ6DSPZYoJHXTvXGEJk8zMjSqL3eJbiEPfhgBthCe8U2M3KUey6`; `solana program dump` hash before `48502802...`, after `e8832892...` |

The pools, registry, upload and verifier accounts from EDGENET.md stayed as deployed; `ops/authorities.py --registry-v1` snapshot and verify passed for both pools against the new Pool hash ([authorities_spl.json](edgenet2/authorities_spl.json), [authorities_sol.json](edgenet2/authorities_sol.json)).

The unit-test overlay for the carrier check that was drafted could not be compiled with the available feature combination for a native `cargo test` of `aspis-pool` (statement-crate feature errors) and is not included; no Rust unit test of the variant was run. The existing unit test `delivery_carrier_digest_binding_for_both_transitions` ends with an assertion that the constant equals the SPL Noop ID, which is false in the variant by design (not run).

## 2. Runner

The matrix ran from [edgenet2/run_edgenet2.py](edgenet2/run_edgenet2.py), `run_devnet5.py` plus the changes in [run_edgenet2.diff](edgenet2/run_edgenet2.diff): `--resume-after-checkpoint` (skip AS2I, Registry V1, deposits and checkpoint, recompute the eight deterministic notes per pool offline, read checkpoint 0 from the chain), `--stage-tag-prefix`, `--adopt-settled`, and a `simulateTransaction` call just before each settlement. Edgenet transaction metadata has no `logMessages` and no `returnData`, so the runner's 888-byte return-data hash check reads the simulation's return data (taken immediately before the send, same transaction bytes); the state-delta, marker and replay checks are unchanged. The first settlement landed in the first invocation (`SPL-transfer-fee0`, `4U4fy...`) and the invocation then stopped on the missing return data; that case was adopted from the chain in the second invocation, so its return-data hash was **not** checked, and its staging time is not recorded (staging took `8.91` s for 19 transactions in the first invocation). Its replay negative ran in the second invocation. The final `ops/recover.py` step failed after closing the SPL token accounts, test SOL accounts and staging accounts, because `solana program show --buffers` is not supported by Edgenet RPC (`Method not found`); the runner's own evidence file was therefore not written and [edgenet2_evidence.json](edgenet2/edgenet2_evidence.json) was built from the log and RPC by [collect_edgenet2.py](edgenet2/collect_edgenet2.py). The sanitised log is [run2.log](edgenet2/run2.log).

## 3. Eight-payment matrix (measured, one transaction per payment after staging)

Explorer link for a signature `SIG`: `https://explorer.solana.com/tx/SIG?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com`. CU is `computeUnitsConsumed` from the chain, equal to the log value for all eight. The last column of CU difference is against the LiteSVM `v2_pin5_lifecycle_matrix` value (Registry V2 branch; the run uses Registry V1).

| Case | CU | Headroom below 1,300,000 | CU minus LiteSVM | Slot | Signature |
|---|---:|---:|---:|---:|---|
| `SPL-transfer-fee0` | `1,234,581` | `65,419` | `-8,746` | `2558386` | `4U4fyLxAbE1NCqya5r3rxF1VfQdKk2WpAnwHvBqfWUQ8ePurtgwkidP98AVAQwZGueeqvpXh5TjbywcTAm1WzAog` |
| `SPL-transfer-fee37` | `1,247,052` | `52,948` | `-7,423` | `2559081` | `9YpG8rztZ6SGx4ifmBF1VaNunF4P4bkAArrmBGwyVfas1nQQD3HX6Yi3o96AUtZDogcaGF3TqaZvoPfokdnCaf5` |
| `SPL-withdrawal-fee0` | `1,244,404` | `55,596` | `-10,005` | `2559221` | `AZ4S1QogJLifccTPLHV3LwHEkCZXbxRnwchhFox78Sq6F4UozxeSw7ERzspRN2wWnMGMm1nuwAJrGwwUT5wdYEu` |
| `SPL-withdrawal-fee37` | `1,255,388` | `44,612` | `-7,218` | `2559394` | `2SW4Y3BLpKZ337qirLNwcXvh7HCwZoUqaNXwXmJph4ta73YHvbKTAhKMbwTponf7YZLTZr5EvyjzH55u8bki3CyC` |
| `SOL-transfer-fee0` | `1,236,839` | `63,161` | `-4,536` | `2559524` | `mV3zZ8pSkLE5PL2NqQ5aLWHoSEjApv7c1QcbNQSjJobkFbbUV33JdVVmhyPiU68CTrBAtyigKrXvWkgWN1gNfYq` |
| `SOL-transfer-fee37` | `1,242,077` | `57,923` | `-1,964` | `2559634` | `5N918xFo9XDMGpMwswSERf9VZo19dxtP1bFDd7JznxCADjWswGgb2FiiwxxiT5FSvAtyTyu5jbgEbSqZXHhQFdiD` |
| `SOL-withdrawal-fee0` | `1,239,243` | `60,757` | `-4,555` | `2559755` | `4xrQNjchdTdx8seJwnZh7Pg1636A7cy5fqvRwPxu6aG6RoNk3emryzohc4N9aLpeNx3fWCctWxow5ZMNbgKqDojs` |
| `SOL-withdrawal-fee37` | `1,241,803` | `58,197` | `+124` | `2559926` | `3BekPgKzqGbyEN3f8GCaG6iT1qxvXEDB46CT86dcP3GMAEDzJ3yHYTkFsrExUTdiRzbgJML5ptX9jMEPDWhVGQZw` |

Peak `1,255,388` CU (`SPL-withdrawal-fee37`). Each proof is `65,372` bytes, staged in `19` transactions (`8.9`-`12.3` s with two workers). For seven cases the pre-send simulation returned the expected 888-byte binding digest, and vault, destination and fee-payout deltas equalled the expected values; the eight cases' nullifier markers were checked as `48`-byte `ASNF24V1`. Every settlement transaction has the carrier instruction first, addressed to `H6mpx...` with 400 data bytes (`ASC8`, version 2, kind 1 for transfers and 2 for withdrawals), as read back through `getTransaction`.

## 4. Negative tests (12 as DEVNET5, `skipPreflight`, protected accounts byte-identical before and after)

Errors are `InstructionError` at instruction index 1 (the Pool); instruction 0, the carrier, succeeded in each. `1095966758` is `0x41532026` (replay), `1095966770` is `0x41532032` (wrong destination).

| Case | Kind | Error | CU | Signature |
|---|---|---|---:|---|
| `SPL-transfer-fee0` | `replay` | `{[1, {Custom: 1095966758}]}` | `19,036` | `BYznPQNPG1mtcDNteuQkw1tpjHV1HfLwDW1pXdiXxtngfxw1fm9qWVC9i7h8ixm64k8fbo3z3oysKRLYFwZGDKs` |
| `SPL-transfer-fee37` | `replay` | `{[1, {Custom: 1095966758}]}` | `26,508` | `3s3RrqV66qRnD4QMV3VygkFrRSMx8wjHMLvq96GnQ36SJoJCHdFMdGYSwTKBqysDxA9GHSK922KyeDQrpXvbWJpz` |
| `SPL-withdrawal-fee0` | `replay` | `{[1, {Custom: 1095966758}]}` | `26,145` | `2XvDVn4ZKAfVs8BfuVviJHEyegoQVtiixRpJ2QnxfjTX4KcgrZbPStjszo1G6xncWJKFB7ZNeb2QKKJNS4JJHiSp` |
| `SPL-withdrawal-fee37` | `wrong_destination` | `{[1, {Custom: 1095966770}]}` | `21,880` | `3aP5ZSTzkwroXRqXZFZ2XQ4VifdNyxCaGCFzXsgLKqhA48RtZVHoH7GpLgXEnVcQhkC3M3g4ejYcfr5cf2cXt6Fp` |
| `SPL-withdrawal-fee37` | `altered_proof` | `{[1, InvalidInstructionData]}` | `1,170,873` | `36djMqcwDge8YScbh7javzKJgBSTs3t2BKcw4hSBcMuX86m3AKRd4b9wwRVwRoNHM63jrzoqGxpbSG1iwPh8QjW8` |
| `SPL-withdrawal-fee37` | `replay` | `{[1, {Custom: 1095966758}]}` | `32,429` | `5sG6mG7x99rkF3cApJMcCKyyDzDFRQCigmZ6RB7SyBzjZRPSp1Rn34Cb8NtCxnwW76QSMmDuuumJgMyQ2CVa79AV` |
| `SOL-transfer-fee0` | `replay` | `{[1, {Custom: 1095966758}]}` | `19,052` | `2kTpmoj2b4CwwTjzPuWcU7AN5LV2MjMcyCQNbTWtT8zvjgVCWfD3R4oeAqhC9v45s4miLnRJ22RkqEFf1mpXqBbj` |
| `SOL-transfer-fee37` | `replay` | `{[1, {Custom: 1095966758}]}` | `21,797` | `3QefuHRJ4h5i7iq5XSe9kY3nXWx6LhnJMjZqTXBm3DC5rTEbz5R9Hnb7YZsdLe6196hvKHm64ef9M83pqSEvsfn5` |
| `SOL-withdrawal-fee0` | `replay` | `{[1, {Custom: 1095966758}]}` | `21,695` | `29jJnDYFHGKV4NWW6JxeCB96hb8JeXh52VCVXndJ3n6jYikkUz9rRowakMUfRgNBQUincsEz22dmHU3PN9q4bNvK` |
| `SOL-withdrawal-fee37` | `wrong_destination` | `{[1, {Custom: 1095966770}]}` | `20,440` | `fUqTJdZDHvPoN9ciuMFj42NhuzVfYSRoaaZw5YwugFHLjtPtJFyYzf8YwWPpFEJKU5sSfwmYZkD4vvhHGTZdfh2` |
| `SOL-withdrawal-fee37` | `altered_proof` | `{[1, InvalidInstructionData]}` | `1,164,485` | `4gxK3apS5Y7Uqhhiqvfm1w8qToNZEbdPgmj8A75BBYmXQN4gGWiZWfhWmXEzMpQBc4zQbsJMyJr4cdb2ALE7wuGZ` |
| `SOL-withdrawal-fee37` | `replay` | `{[1, {Custom: 1095966758}]}` | `24,422` | `2tTkXRHCmbgVDn9u6KdZaDYgHg1h1UzqZsemzPqAn8mLdMj4nUJVc7XEtEXPHWw7dekXVownP4kg9U9aABNJdZfW` |

Two further negatives for the carrier check ([edgenet2/edgenet_carrier_negative.py](edgenet2/edgenet_carrier_negative.py), [carrier_negatives.json](edgenet2/carrier_negatives.json); the `SOL-withdrawal-fee37` statement re-staged, state unchanged in both):

| Carrier address | Result | Signature |
|---|---|---|
| a second copy of the no-op ELF at `Gs1LC2bDTkpRYeNhCqk5igZnSL4BNocuiStAr5A7BHVA` | Pool rejects with `Custom(1095966776)` = `0x41532038` `InvalidDeliveryCarrier`, `18,368` CU | `5kQDD2jDRDbAZXk2rALirk99s2Q6QSkJ967hdMHphUhrTEb2K4ofacvUoXajrqRCv9ot4ZepxvZ56C221B3a7Pvk` |
| the SPL Noop ID | rejected at load with `ProgramAccountNotFound`, `0` CU; this shows only that the old address is absent, not a Pool check | `5DgepY2vdJPea5X711XxPJNphJ6Q4iCyNwpDtq6Lis6GTW35ouScwNDWDaHfEP16mNAAqimLKuqYp6Ne8aze2z63` |

The variant Pool therefore accepts the new carrier and rejects another program in the carrier position. A test that the variant Pool rejects the old SPL Noop ID in a LiteSVM run was not performed.

## 5. Stretch: ML-DSA-44 transaction (SIMD-0759): not attempted

A search found reports that v2 transactions run on Edgenet and that wallets and libraries are adding ML-DSA-44 signers, but no public CLI or SDK release that signs one. A v2 transaction with an ML-DSA-44 signer uses about `3,734` bytes of the `4,096`-byte limit (per press reports, not verified here), which leaves about `362` bytes for the message, far below our settlement transaction (`1,461`-`1,659` bytes with Ed25519 signing). We did not test it.

## 6. Delivery check

The matrix harness fills the carrier with the placeholder byte `0x33` (`make_carrier_payload` in `devnet5/v2_devnet5_helper.rs`); the Pool only hashes those bytes against the statement's delivery digest. The carrier bytes delivered on chain are therefore not encryptions of the output notes and no recipient wallet can decrypt them. We confirmed only that the carrier instruction reaches `H6mpx...` with the bound 400 bytes. Decryption by a wallet scan needs a real wallet transfer through `cli_wallet_v2` and `relayer_v2`, with the carrier ID changed in the wallet-side copies too: `docs/v2-128/cli-wallet/src/main.rs:114` and `v2-browser-wallet/src/balance_v2.rs:39` (string `NOOP_PROGRAM`), and `crates/aspis-pool-wallet-v1/src/tx_v1_ciphertext_carrier_v2.rs:55` (`POOL_V1_TX_V1_CIPHERTEXT_CARRIER_PROGRAM_V2`). The variant is therefore one constant for the Pool and the harness, and further literals for the wallet clients; we did not build or run those clients.

## 7. Remaining state and open items

Edgenet now holds the variant Pool, both pools with four spent notes each, the carrier and a second no-op program, all upgradeable under the throwaway payer. The upload program, verifier and registry are as in EDGENET.md. `recover.py` did not complete its buffer listing. Open: wallet delivery check (section 6), ML-DSA-44 stretch, a LiteSVM negative for the old ID, and the open obligations in V2-PIN-5.md.
