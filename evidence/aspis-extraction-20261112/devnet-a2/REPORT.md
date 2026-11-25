# DEVNET-A2 round 1 — lead handoff

Status: target not yet established.

The existing-program runner is implemented and the new-pool local flow passed: **427 transactions finalized successfully**, including deposit, transfer and withdrawal with real pin-prover proofs. **The required old-spend rejection was not established:** the valid old-pool control still simulated successfully after the exact Pool upgrade. No old spend was sent. No devnet/mainnet endpoint was accessed and no devnet/mainnet transaction was sent. Nothing in this record is a proof.

[Usage and exact lead commands](USAGE.md), [offline plan](PLAN.json), [full CU/signature/hash table](CU.tsv), [structured result](SUMMARY.json), [old-spend control](OLD-SPEND.md), [attempts/resources](ATTEMPTS.md), [source and ELF inputs](INPUTS.json).

## Runner and plan

Code: `crates/aspis-wallet/examples/devnet_a2.rs`, `examples/devnet_a2/support.rs`, `examples/devnet_a2_rpc.py`. The optimized binary remains at `W/devnet-a2/target/release/examples/devnet_a2`; SHA-256 `dc437c6d1f07d5cd121616be390120ab4c28167f9db34902dfb13eae45f36ade`. Rust 1.94.1, release, locked. The resolved prover configuration is the default features plus `r1p-check`; no `aspis`, `trace` or observer features. Pinned programs/prover/core/statement source matches `25693841f3e5e57814811a6a05ccb14d4147b957`.

The lead sets the endpoint only through the process environment variable `ASPIS_RPC_URL`. With the explicit retained payer path in `PAYER_KEYPAIR`, a fresh output path in `NEW_KEY_DIRECTORY`, and `BIN` set as in USAGE.md:

```sh
"$BIN" --plan "$PAYER_KEYPAIR" "$NEW_KEY_DIRECTORY"
# External pinned Pool upgrade and verifier deployment/finalization happen here.
"$BIN" --run "$PAYER_KEYPAIR" "$NEW_KEY_DIRECTORY"
```

The saved endpoint-free sample plan has **288 steps** and an offline conservative budget of **36.92976 SOL**, including external deployment allowances (2.6 SOL Pool, 30 SOL verifier). It ran with `ASPIS_RPC_URL` unset. It uses retained local sample identities; the lead regenerates it with the actual explicit payer and fresh key directory. The local-run plan has 289 steps because the independently drawn notes select a different provisioning path. Runtime proof/base/lookup accounts are labeled as derived during proving; upload-write steps are repeated per generated chunk. These are estimates, not devnet rent/fee quotations.

The runner creates no program deployment. It verifies existing program bytes/immutability, creates a new test mint and pool, initializes/schedules/activates/freezes the new pool registry entry, provisions keeper pages, deposits 1,000, transfers 600 with 400 change, and withdraws 250 with 350 change. Every transaction is simulated with signature verification before submission, finalized sequentially, and recorded with signature, slot, CU and signed-byte SHA-256. A failure stops execution; a partial run is not auto-resumed.

Compared with local.rs: no genesis program loading, airdrop, local resume modes, deliberately failed terminal, or reproof-budget demonstration; explicit payer/output paths; freshly retained verifier identity; current Pool hash preflight; fresh blockhash per sequential upload transaction; offline planning, structured results and final inventory. The sampler/prover and on-chain instruction construction are unchanged.

## Local rehearsal

All work used W/devnet-a2 and capped fv_slot scopes. Agave CLI/test-validator reports 2.3.0. The validator began with frozen Pool ELF `0553a8bd5ef5c5ff93023b1923f96f9651a23f5aa4e50855baebe29109799cec` at 4hxEyoU8… and frozen immutable verifier ELF `6f53dc5a923ad2beecc9ee11f59ce2f1c16ac388a82a5cfcd7855f31994d5890` at 8EEVxFAX…. Registry, upload and carrier were preloaded from their recorded exact artifacts. This is a local mirror with freshly constructed old-pool state, not a clone or read of actual devnet pool accounts.

DEVNETA2-local-03 established the unsent old-spend positive control. DEVNETA2-local-04 extended the Pool by 6,672 bytes, upgraded it in place, deployed the unchanged 956,048-byte verifier at fresh address `Hn59XwV3udcvEKbdCQKk5S1XEtq5N7HyMPCmpwwcCmic`, and finalized its upgrade authority to None. Loader writes were simulated before send and finalized in groups of 16 independent writes; the wallet runner itself finalizes each transaction before the next. The old-spend rejection assertion then failed.

The legacy ExtendProgram instruction failed simulation because this runtime requires ExtendProgramChecked (tag 9, authority signer). That failed instruction was not sent. A restart read initially lagged the verifier-deployment finalized slot 9,285; the corrected continuation waited for that slot. No loader transaction was rerun to recover the missing read-back. DEVNETA2-local-06 read the exact hashes, repeated the old simulation once to investigate the identified cache/restart question, then independently completed the new-pool run.

| Operation | Finalized CU | Slot |
|---|---:|---:|
| pool-init | 98,474 | 9,695 |
| deposit | 931,210 | 9,764 |
| checkpoint-0 | 187,949 | 18,688 |
| transfer | 1,227,976 | 22,396 |
| checkpoint-1 | 190,934 | 23,132 |
| withdrawal | 1,252,896 | 26,796 |
| verifier-refund | 1,447 | 27,480 |

Transfer prover time: 60.992 s; withdrawal: 58.758 s. Both are optimized honest-run fixture measurements, not bounds or security results. Checkpoint-1 succeeded on the current pin; the earlier wallet-4 checkpoint failure was not replayed on unchanged bytes.

Post-upgrade read-back, confirmed again by the final inventory:

| Program | ELF bytes | SHA-256 | Upgrade authority |
|---|---:|---|---|
| Pool | 346,992 | `9bfa408ab9f819cd75ce765921fda4adc25015d7850588665235207c8728c873` | retained local payer |
| Fresh verifier | 956,048 | `ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9` | None |
| Registry | 209,280 | `7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab` | None |
| Upload | 25,992 | `9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874` | None |

Read-back records: `records/post-upgrade-readback.json`, `records/new-pool/program-hashes.json`, `records/AUDIT-ALL.json`. The Pool capacity is 346,992 ELF bytes after extension. Both loader buffers have zero lamports after successful upgrade/deploy. The fresh verifier program key remains retained even though its upgrade authority is None.

## Balances and retention

New test mint: source **743**, vault **1,007**, destination **250**, sum **2,000**. The vault comprises **750** in retained unspent user notes and **257** keeper tokens. Verifier checkpoint buffer: **0 lamports** after refund. Both new proof bases, proof upload accounts and lookup tables were refunded and checked by the flow; transaction evidence and final account inventory remain in `records/new-pool/`.

Local public refund destination: `AMUDhHRfDfiiHZHu6aa12e6qdFmahottYrvgSjsHvSxc`; final payer balance **499,999,992,433,406,960 lamports**. Every refund signature/slot/CU/signed-byte hash is in CU.tsv and transactions.json. The final verifier-buffer refund is `UmBirkLwdKZjbZ47toTtt7g1cacMSk9symDSAruZQRroj71m3F2JvNU41Nx2qf39JMoyimyTgqpMLZ92JxcUJEh`.

The old control remains funded because it was intentionally not broadcast or cleaned up. Its old test mint retains source 1,000 and vault 1,000, destination 0. Its uploaded proof holds **394,151,760 lamports**, old lookup table **3,730,560**, retained proof base **4,640,000**, and old verifier checkpoint **13,196,160**. These are retained accounts, not completed refunds. `records/AUDIT-ALL.json` captures 74 keypair/derived/program accounts, including old proof/lookup accounts; `records/new-pool/final-balances.json` captures the new run. All keys, note secrets, ledger, anchors and validator ledger remain under W/devnet-a2; none was deleted, burned or unlinked, and none was exported to Git.

## Validation and remaining obligation

Focused adapter checks first fire on a planted simulation rejection (no send, no second transaction) and a wrong ELF hash, then pass on the positive format control. Adapter-03 also checks non-HTTP URL redaction. The record-completeness check fires on a planted missing checkpoint and passes on the 427 finalized new-run rows. The final adapter logging-only change was covered by that focused check; the E2E transaction flow was not rerun unchanged. Build and all runtime receipts include command, exit, wall, peak RSS, cgroup peak, caps and swap. The E2E scope used 8 GiB MemoryMax / 6 GiB MemoryHigh / no swap, exited 0 in **15:34.21**, peak RSS **2,403,904 KiB**, cgroup peak **5,243,994,112 bytes**, swap **0**. No formal target ran; #print axioms is not applicable.

The overall A2 expectation is not cleared: the valid old spend succeeded before upgrade at 1,230,987 CU and after the exact upgrade/restart at 1,229,904 CU. The original rejection gate remains a recorded failure; the separate new-pool success does not turn it into a pass. Scope and raw simulations are in OLD-SPEND.md and records/.

Next: zk-73 must reconcile the owner decision’s expected old-pool rejection with this control before representing that migration consequence as established. Actual devnet deployment/execution remains for the lead; this lane performed none.
