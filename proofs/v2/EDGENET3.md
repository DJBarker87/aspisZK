# V2-PIN-5-EDGENET: wallet payments with note delivery on Edgenet

Label: **V2-PIN-5-EDGENET, not the proven pin.** This record concerns the encrypted command-line wallet (`cli_wallet_v2`), the spend relayer (`relayer_v2`), the deposit cosigner, the checkpoint keeper and the delivery carrier of [EDGENET2.md](EDGENET2.md), run against the public Edgenet RPC with throwaway keys. Nothing under `pin5/` or its overlay chain was changed, no V2-PIN-5 artefact is replaced, and nothing was sent to devnet or mainnet. This is a deployment and runtime record. The security target, the Lean refinement obligations of [V2-PIN-5.md](V2-PIN-5.md), and any claim about the privacy or soundness of the wallet path are not addressed here.

Quantities are measured unless marked. The wallet, relayer and keeper ran on `BUILD_HOST` inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes with `-j3` or less. The RPC endpoint is `https://edgenet.solana.com`, passed to the programs from a mode-`0600` file.

## 1. Result

The question left open by EDGENET2 (section 6) was whether a recipient wallet decrypts a note delivered through the carrier. It does. On two freshly set-up pools (native SOL and SPL), wallet A deposited 2,000 units, sent 500 units with relayer fee 37 and 400 units with fee 0 to wallet B, and wallet B then withdrew 200 units with fee 37 and 150 units with fee 0. Each of the eight settlements, verification and pool update included, was one transaction after proof staging, with the real carrier instruction (`ASC8` version 2, 1,608 data bytes for transfers and 360 for withdrawals, addressed to `H6mpxYJ8neJVDgANajj94TRssbaybkcTCMbug7a7Wdbq`) in front of the Pool instruction. Wallet B's `scan` recovered both received notes from chain data alone on each pool (900 units, `skipped_payloads` 0), and fresh stores created from the same identity seeds recovered A = 1,063 and B = 513 on both pools by a full rescan.

| Item | SOL pool | SPL pool |
|---|---|---|
| Wallet A after payments (live store) | 1,063 | 1,063 |
| Wallet A, fresh store, full rescan | 1,063 | 1,063 |
| Wallet B after receiving (scan, before withdrawals) | 900 (500 + 400) | 900 (500 + 400) |
| Wallet B after withdrawals (live store) | 513 | 513 |
| Wallet B, fresh store, full rescan | 513 (263 + 250) | 513 (263 + 250) |
| Destination of the fee-37 withdrawal | 200,000,000 lamports | 200,000 raw units |
| Destination of the fee-0 withdrawal | 150,000,000 lamports | 150,000 raw units |
| Vault after the run | 9,510,890,880 lamports, see section 6 | 1,584,000 raw units |

On the SPL pool the vault equals `(8 + 2000 - 37 - 200 - 37 - 150) x 1000` raw units, where 8 units were provisioned by setup. Peak compute use was `1,262,493` CU (SPL withdrawal, fee 37), `37,507` below 1,300,000.

## 2. What was changed, all Edgenet-only

All patches are reproducible Python overlays that refuse to run unless each old text occurs exactly once. They are applied to copies; no file of the repository outside this directory was edited.

| Overlay | Applied to | Change |
|---|---|---|
| [edgenet2/edgenet_carrier_overlay.py](edgenet2/edgenet_carrier_overlay.py) (unchanged) | `crates/aspis-statement/src/pool_v1/delivery_digest.rs` of both trees | carrier ID constant, as in EDGENET2 (SHA-256 `f656878c...`, identical in both trees) |
| [edgenet3/edgenet_wallet_overlay.py](edgenet3/edgenet_wallet_overlay.py) | `v2-browser-wallet/src/balance_v2.rs:39`, `v2-browser-wallet/src/bin/wallet_v2.rs:103`, `crates/aspis-pool-wallet-v1/src/tx_v1_ciphertext_carrier_v2.rs:55`, and a copy of `cli-wallet/src/main.rs:114` | the SPL Noop ID string `noopb9bk...` replaced by the carrier ID (each file: old ID exactly once) |
| [edgenet3/edgenet_cli_overlay.py](edgenet3/edgenet_cli_overlay.py), diff in [cli_overlay.diff](edgenet3/cli_overlay.diff) | copy of `cli-wallet/src/main.rs` | Edgenet answers `getProgramAccounts` with `-32601`. The lane snapshot now uses `getMultipleAccounts` on the eight lane PDAs. The spent-note set is the stored set plus the nullifier of each successful `ASQ2` request met in the scanned transactions. `verify_settlement_24` reads the expected nullifier-marker PDA with one `getAccountInfo` (field `marker_hint`) instead of the bulk marker scan |
| [edgenet3/edgenet_relayer_overlay.py](edgenet3/edgenet_relayer_overlay.py) | `v2-wallet-service/src/bin/relayer_v2.rs` of the prepared wallet tree | Edgenet transaction metadata has no `returnData`. `send_v1_tx` now calls `simulateTransaction` on the same wire bytes just before `sendTransaction` and uses the simulated `ASR24V01` return data when the finalised metadata has none (the relayer then still decodes it as `PairForestTerminalResult24`) |

Two consequences of the CLI overlay. First, the wallet reveals one nullifier-marker address per spend to the RPC; the bulk scan it replaces was designed to avoid that, so the privacy of RPC queries is weaker on Edgenet than in the pinned client. Second, "spent" for a wallet note is derived from finalised settlement transactions rather than from marker accounts; for a transaction that finalised without error the two coincide, and each of the eight settlements was also checked through the marker account by `verify_settlement_24`. No negative test was written for either replacement.

The relayer, cosigner, keeper and `setup_v2` are the V2-PIN-5 wallet-tree binaries; the carrier constant reaches the relayer through `aspis-statement`. The CLI is built from the repository's client-only source (V2-PIN-5R9, the tree `docs/v2-128/cli-wallet` already builds against), the services from the tree produced by `wallet/prepare_v2_wallet.sh`.

## 3. Fresh deployment (why EDGENET2's pools were not used)

`relayer_v2` and `setup_v2` use Registry V2, whose initialisation requires an immutable registry program (error `0x4153301b`, `VerifierNotImmutable`, on the first attempt against the EDGENET pools); the EDGENET and EDGENET2 deployments are upgradeable and use the V1 registry lifecycle. A second deployment was therefore made with `ops/deploy_v2.py` (default finalisation) from fresh program keys:

| Program | Program ID | ELF SHA-256 | State |
|---|---|---|---|
| `aspis_registry` | `14rRE8vcSwmxpunSfC64uuiTUW9AEWEV6qGViTtGX5jW` | `c0327271...` | immutable |
| `aspis_upload` | `3JyqScqfsTjPD7jGiBh2P9fquePCtGjTHzNZgGQTnvFM` | `aea11f3e...` | immutable |
| `aspis_pool` (EDGENET carrier variant) | `DCHSF47df9XJrRTNiXpPvE8iLGuWQjQZvUJkv5JLUQRG` | `e8832892...` (the EDGENET2 variant ELF) | upgradeable under the throwaway payer |
| `aspis_r1_cost_probe_program` (verifier, bound to the two IDs above) | `36pYa6HG4U4GL6F1LRyU9nWwRYtiTTkBJXMrwEyqAhs3` | `e77f91e8...` (1,761,064 bytes) | immutable |

The verifier was built from a copy of the EDGENET2 pristine V2-PIN-5 tree (`sha256sum -c pin5-sources.sha256`: no failing line) with `ASPIS_R1_POOL_PROGRAM_ID` and `ASPIS_R1_REGISTRY_PROGRAM_ID` set (55.4 s, 635,612 KiB peak). Deployment took 31.6 s ([deploy_manifest.json](edgenet3/deploy_manifest.json), [deploy3.log](edgenet3/deploy3.log)). `setup_v2 setup` then created Registry V2 (schedule, activate, freeze), `AS2I`, eight provisioning deposits and checkpoint 0 for an SPL pool (new mint `41yoTBzbP777MbnfWRHX4EqeEHkzsYr4rYuvnCCD2gGf`) and a SOL pool:

| | `AS2I` CU | `AS2D` peak CU | `AS2C` CU |
|---|---:|---:|---:|
| SOL | `91,684` | `741,699` | `265,583` |
| SPL | `103,860` | `752,121` | `265,568` |

(The SOL figures are from the first successful setup invocation; [setup_sol.log](edgenet3/setup_sol.log) is the later idempotent invocation and reports zeros.)

## 4. Operations, CU and signatures (measured; one run, SOL pool then SPL pool)

Chain CU is `computeUnitsConsumed` from `getTransaction`; for all eight settlements it equals the relayer's figure. "Wall" is the whole CLI invocation (scan, proof, staging in 19 transactions by the relayer, settlement, scan). Raw data: [results3.json](edgenet3/results3.json), [edgenet3_evidence.json](edgenet3/edgenet3_evidence.json), [run3.log](edgenet3/run3.log). Settlement signatures were found through the signature list of each nullifier-marker account.

| Pool | Operation | CU | Below 1,300,000 | Proof (s) | Wall (s) | Slot | Signature |
|---|---|---:|---:|---:|---:|---:|---|
| SOL | transfer 500, fee 37 | `1,246,174` | `53,826` | 6.295 | 20.7 | 2569678 | `5MUw498nAQx7qB5Txa43A8nKyHjbK2qochXudCZkwfMPUSy8akqqjgaYZ1AYLFdtEZUBZwjUjCcJhzSpRhd1FYcE` |
| SOL | transfer 400, fee 0 | `1,243,834` | `56,166` | 8.979 | 22.2 | 2569802 | `5RRLn3ohf7ALG9XEM9CkYcg5hBnQyD5AZ76joTW681McSx45pgBHnuKZxZDZNULxfgcdmBPGzZpbRs4gxo4bjS58` |
| SOL | withdrawal 200, fee 37 | `1,246,707` | `53,293` | 11.420 | 23.4 | 2569950 | `Mq5KkTqT65KfHbf5hQmtoekzohc6upFYBj4UQFZoJwMBfrAnrh9RiKonTesLpCNHswGyXtF1jJsBPgc859gjx4Y` |
| SOL | withdrawal 150, fee 0 | `1,238,593` | `61,407` | 6.839 | 19.8 | 2570142 | `3ig8kTZCAm8jaGXUutToUZaGKEVujagbex1dpaUHauUvKHx21Wxoio6yR7tkYy6qZswiWfP569gMYjQ6aMtW1ve7` |
| SPL | transfer 500, fee 37 | `1,251,703` | `48,297` | 6.304 | 19.5 | 2570332 | `3S64cpdpJiSS2gdjazbWQPqrPmdAWrCbWd9Hj3X3ogdJpAkiW1uqcz5RWbrRWxKtxvPQP5du7aB8e2W68ZbToWQv` |
| SPL | transfer 400, fee 0 | `1,241,242` | `58,758` | 8.702 | 20.3 | 2570446 | `3JxnnzacjokLgv2UZsPyTvbJz5tB2WvyjBF1xdKMnmhJ2eBJwUVCGDgMKjnqN8hGvKtq4DC8WguyyiaeR9eA13gy` |
| SPL | withdrawal 200, fee 37 | `1,262,493` | `37,507` | 6.418 | 17.8 | 2570558 | `85nvRG2gNs8J2nnWpxuBiF4SafdetCb4mFuwAsh5q1eWHxwACoMtktmQCiM7w2zWRLGWDUHvNspjumeN7yQ2nYW` |
| SPL | withdrawal 150, fee 0 | `1,251,199` | `48,801` | 8.890 | 20.6 | 2570752 | `4SE3BVLd2fpccfVLCBsvmkx2jHPvPBdSt4os7futpxT88VQfYsn4pNoXCWvb2zJAWDNb58jBBmBmUodPfDe5Spvc` |

| Pool | Deposit of wallet A (2,000 units, lane 0) | CU | Slot | Signature |
|---|---|---:|---:|---|
| SOL | direct, payer signs | `739,936` | 2569465 | `3mcknMXLcQoaNhhVXM1ahrH7ASJqUQKBMBGCdPFMBvF4q1f4akqw9fTNPJwvCNP4SPeL8dCqKzSsQATKQcXbMuLb` |
| SPL | sponsored through `cosigner_v2` (two signers) | `750,040` | 2570216 | `3FDNE9T2scVQkRi6H2tFhgvFzfFvBT1FbrYwabDXsvWPwzr2na3DarBxQvquUshUDPjMmh48Df8gNPEE4EfkeQyX` |

Checkpoints (`AS2C`, by `keeper_v2 once`; each spend needs a finalised checkpoint of the lanes first): SOL sequences 6 and 7 at `265,511` and `265,425` CU, SPL sequences 1 to 3 at `265,625`, `271,617` and `268,619` CU; signatures are in the evidence file. In 3 of 11 driver calls to the keeper (each after a spend) the outcome was `superseded` and the next call `no_progress`, with the checkpoint already on chain; we did not investigate this.

## 5. Delivery, decryption and rescan

Each transfer carried two ciphertexts (recipient and change) in the carrier instruction, each withdrawal one (change). Wallet B, holding only its own identity and no information from wallet A, ran `scan` after the two transfers on each pool and listed two unspent notes of 500 and 400 units (`ciphertexts` 13 and 5 respectively, counting every carrier seen, `skipped_payloads` 0, `warnings` empty). Wallet B then spent those notes. Full rescans from an empty store (`init` with the same identity seed, then `scan`) reconstructed all eight lane forests, matched every lane's leaf count and root against the finalised snapshot, and reproduced the live balances (section 1) and the same spent/unspent classification of every note.

The SOL pool also holds the notes of four earlier aborted driver runs (section 7): their deposits, two landed transfers (second and fourth runs) and the carriers of all of these are in the scanned history (`ciphertexts` 13 to 15 for the SOL pool), and none of them belong to the identities of the final run, which the scan classified as not matching.

## 6. SOL vault reconciliation

The SOL vault holds `890,880 + 9,510 x 1,000,000` lamports. This is `890,880` lamports of rent minimum plus `8 + 5 x 2,000 - 37 - 37 - (37 + 0 + 37 + 0) - (200 + 150) = 9,510` units: the eight provisioning units, five 2,000-unit deposits (four from earlier aborted runs), the fees of two earlier landed transfers (37 each), the four fees and two withdrawals of the final run. The count of five deposits was inferred from lane 0's leaf indices (deposit leaf indices 1, 2, 3, 4, 5) and the logged runs, not read from an independent ledger; the SPL pool, which saw only the final run, reconciles exactly.

## 7. Failures, in order

1. **`getProgramAccounts` not found** (first CLI run, `deposit`): Edgenet returns `-32601`. Replaced by the CLI overlay. The deposit had apparently landed before the scan failed (inferred from lane 0's leaf indices).
2. **`relayer_v2: missing ASR24V01 return data`** (second run): the first transfer landed on chain but the relayer failed it, classifying the outcome as `already_spent` after sweeping its staging account, because the finalised metadata has no `returnData`. The wallet of that run was lost with its seed file, so its 2,000-unit deposit and the transfer's change and recipient notes are unrecoverable (throwaway faucet funds). Fixed by the relayer overlay (simulated return data).
3. **`keeper returned non-final outcome`** (third and fourth runs): the keeper returned before Edgenet finalised its checkpoint, and the CLI makes one keeper call. The driver now calls the keeper until it returns `finalized` or `no_progress` before each spend. The fourth run landed one fee-37 transfer before this failure; its wallets were lost likewise.
4. **`0x4153301b` registry error** and **`ActivationDelayNotElapsed` (`0x41533012`)** during setup: the first needs an immutable registry (section 3); the second came from `--activation-delay 12` on the SPL pool (the same value worked for the SOL pool moments later), and `--activation-delay 400` was used afterwards.
5. A first CLI build failed with `E0061` (five arguments passed to `prove_f5w24_with_nonce_store`, which takes four in the prepared wallet tree): the CLI belongs to the client-only R9 sources, so it was rebuilt from the repository sources instead.

No failure was a rejection by an on-chain check of a payment that should have been valid.

## 8. Open obligations

- Browser wallet: not attempted.
- No negative test was run on this deployment (replay, wrong destination, altered proof, wrong carrier). EDGENET2 did so for the Pool variant; the wallet, relayer and keeper were not given new negative tests, and the overlays of section 2 have none.
- The vault of the SOL pool carries leftovers of aborted runs (section 7); the earlier EDGENET and EDGENET2 pools are untouched.
- The program set of section 3 is deployed on a test cluster with an upgradeable Pool and a throwaway authority. The 100- and 128-bit claims, the Lean obligations, and all privacy claims for the wallet transcript remain as in [V2-PIN-5.md](V2-PIN-5.md).
- The ML-DSA-44 stretch of EDGENET2 was not attempted.

## 9. Provenance

Source: branch `v2-128-edgenet3`, base `archive/128-bit` at `a4ffe9541d8`; base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`; `bash docs/v2-128/pin_check5.sh .` passed (38/38) before any other step. Built with Rust `1.94.1`, `--release --offline -j3` (services 83.3 s, 546,092 KiB; final incremental CLI build 3.3 s, 332,328 KiB; the first full CLI build log was overwritten), inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`. Binary SHA-256: `cli_wallet_v2` `b7a637e5...`, `relayer_v2` `960d69a7...`, `cosigner_v2` `df01929d...`, `keeper_v2` `ff192935...`, `setup_v2` `46353c03...`. Patched sources: `main.rs` `96716e00...` (carrier overlay only: `265ccec5...`), `relayer_v2.rs` `578c1dcf...`. The driver run (both pools) took 254 s of wall time. [run_edgenet3.py](edgenet3/run_edgenet3.py) is the driver and [collect_edgenet3.py](edgenet3/collect_edgenet3.py) the evidence collector. Keys: throwaway payer, governance, funding, payout and user keys generated for this job and funded from the Edgenet faucet; no other key was used. The build host's target directories of this job were deleted afterwards; keys, binaries, ELFs and results remain.
