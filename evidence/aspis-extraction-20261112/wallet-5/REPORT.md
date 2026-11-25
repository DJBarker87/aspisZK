# WALLET-5 — lead zk-1a, 18 November 2026

Status: target not yet established. Nothing in this record is a proof.

Source: wallet commit `5deb2bfe467b48ecd3adf0f8c357ac2a96535436`, parent `c812eca913dfe4469337a31bf4d25e23a63576df`, already merging current pin `25693841f3e5e57814811a6a05ccb14d4147b957`. Only wallet code/tests/examples and this evidence directory changed. The later handoff also corrects two legacy rehearsal recovery strings; tested library and `redeem.rs` bytes remain exactly those at `5deb2bfe467`. No program, prover, statement/witness-compiler, root manifest or lock change. No deployment, devnet/mainnet transaction or key cleanup.

## Step 1: accepted domain and interface

Read-only `git show` excerpts, including the surrounding functions, are in [PIN-READING.md](PIN-READING.md). PIN3's `/Users/dominic/aspis-streamb-infra/PIN3-REPORT.md` identifies client source `aee17fea8c4c1a015fe04de70cef1a283be2519e`, C1/C2/C3.

At the assigned pin, `crates/aspis-statement/src/pool_v1/pair_forest_trace.rs:657–663` says:

```rust
if witness.recipient.value == 0
    || witness.recipient.value >= VALUE_LIMIT
    || witness.change.value >= VALUE_LIMIT
    || witness.recipient.value.checked_add(witness.change.value)
        != Some(witness.input.pair.value)
```

Thus transfer change may be zero, recipient may **not** be zero. Withdrawal lines 709–712 say:

```rust
if witness.change.value >= VALUE_LIMIT
    || public.amount.checked_add(witness.change.value) != Some(witness.input.pair.value)
```

Zero change with withdrawal equal to the input is accepted. `payment_relation.rs:239–244` still requires `public.amount != 0` and `< VALUE_LIMIT`; input positivity remains in `pair_trace.rs:508`. This is the forest merged-C1 compiler called by wallet `spend.rs:37,61`, not the untouched legacy compiler's positive-change path.

Canonical input: `pair_forest_trace.rs:577–627`, called at 636 and 688, checks every raw digest limb `< P` before lane hashing/trace work: input key/salt, both commitments, occupancy/inverse, both paths, output owner/salt, snapshot root/frontier and asset. Its exact refusal is `if valid { Ok(()) } else { Err(PoolV1PairTraceErrorV1::WitnessDigest) }` (627). No signature/new error variant. Wallet still maps compiler refusal to `Error::Failed`.

Error-to-retry: `prover.rs:400`: `if e==SError::ActivePole || e==SError::EqualCirclePoints { return Error::Rejected; }`; :407: `if e==Error::Transcript { return Error::Rejected; }`, applied to query exhaustion at :465. Existing retry loop :959–966 advances only on `Rejected`, capped at eight. Other errors still abort. `RealR1_client::prove_for_publication_os` and wallet's request/publication interface did not change. These internal retries consume one library call, not another session call. This reading permits step 2.

## Implementation and new checks

`notes::generate_change` generates a full independent OS-key/salt note at value zero; `change_value` permits `[0, VALUE_LIMIT)` only. `PreparedSpend::{withdrawal,transfer}` now use that check only for change. Input, recipient, deposit and withdrawal amount stay positive; compiler conservation, canonicality and commitment checks still apply. `seal_note` accepts zero so the same HPKE opening/commitment binding and ASC8 delivery operate; no output is omitted. C2 limb-7 salt resampling remains unchanged. Zero change still has spend authority and is retained, although it carries zero tokens and cannot itself be spent as a positive input.

New `examples/redeem.rs` is a fresh-pool local-only flow using the loopback-checked existing adapter: deposit 1,000; eight public value-one keeper deposits (one per lane); transfer 600 with change 400; redeem both user outputs and all eight keeper notes. Each withdrawal generates and durably retains a fresh zero change record before proving, then delivers it through ASC8. All notes, proof-base keys, ledger, anchor and validator ledger stay under `W/wallet-5/local-01`. The new full-redemption runner replaces the old “retain: compiler requires positive withdrawal and change” handling **for these ten funded input notes only**. The old local/devnet rehearsal runners still retain every unredeemed note; their recovery text alone is corrected to “retain: this rehearsal does not redeem keeper notes; current pin supports full redemption”. Their partial-redemption behavior is unchanged and was not rerun. Existing retained files were never edited. The new full-redemption flow is `redeem.rs`.

Four new wallet tests (fixtures, not exhaustive claims over values): `wallet5_full_value_one`, `wallet5_full_larger`, `wallet5_refusals` (overdraw of one and 1,000, zero amount, underconservation), and `wallet5_zero_change_delivery` (HPKE recovery/authority plus preserved positive-note and upper-limit refusals). `WALLET5-plants-01` first fires both redemption tests with the old positive-change guard, the refusal test with its fixture preparation bypassed to accept an invalid spend, and delivery with the old positive-value seal guard. The refusal plant is a check-sensitivity control at the fixture boundary, not a modified pinned compiler. See `host-plants.sh` and `plant-*.log`.

`WALLET5-build-02`: **56 passed, 0 failed, 1 ignored**, optimized locked wallet library suite, once. The pre-existing ignored `upload::tests::wallet_only_overhead_without_prover` is the timing fixture; it stays ignored, as required by the no-timing-rerun instruction. Its library bytes equal the final commit. Example-only restart-safe ledger opening changed afterward and was rebuilt in `WALLET5-example-04`; no unit suite was repeated.

## Local end-to-end result

**PASS for this fixture:** `WALLET5-local-08`, exit 0, 27:41.98 wall, peak RSS 2,401,376 KiB, cgroup peak 6,077,566,976 bytes, swap 0. MemoryHigh/Max 8 GiB, MemorySwapMax=0, 256 tasks, slot CPU affinity restored. The four genesis-loaded ELFs matched their hashes before execution (Pool `9bfa408ab9f819cd75ce765921fda4adc25015d7850588665235207c8728c873`; verifier `ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9`; upload and registry as DEVNET-A2). No ELF was rebuilt or deployed.

**889 successful finalized transactions**, including one deposit, eight keeper deposits, one transfer, ten full withdrawals and all checkpoint/upload/refund steps. All raw transaction receipts remain under the retained host root. [All signatures, slots, CU and signed-byte hashes](records/CU.tsv), [structured transactions](records/transactions.json), [terminal records](records/terminals.json), [final account reads](records/result.json), [retention counts](records/retention.json), [every host job](ATTEMPTS.md), [startup failures](EXECUTION-NOTES.md).

| Operation | CU | Finalized signature |
|---|---:|---|
| Deposit 1,000 | 935,683 | `4uexZGqEbBNsDMG5yj3e3pfNSzvyamDW7wnBAVqNnRHPaaNyskQ6e2GDiDCwHZEwmJTNpCnhJBQsozMw3No4jtzm` |
| Transfer 600 / change 400 | 1,233,520 | `4g7PBx5NQZSWjRcMmgPgaabSXQiJsdpn2cP26dpEJCBegEVW9ukQ7RefTEoC4DafmZrEUmvKTc46eJf9Jr2KCFuD` |
| Full withdrawal 600 | 1,246,334 | `3bk2pdJoDMSF4pcQUYYf8FcpWos4VtecPau3wxXGMMNH4P3QfWtTZBCcfzBFwtX94eYtZmpbqcS5W27dhNkmdDuE` |
| Full withdrawal 400 | 1,246,429 | `5aLa2QMhqTy3e6BVWiJmwHVUU4Q95TWSZFadefjb9cpDJgYbsejwHgC233pP4vzMVjn6V2mTZvmPmXwWsUK8p3qH` |
| Full withdrawal 1 (keeper 1) | 1,249,269 | `3HZPDSKzDphCXYAGcxQ6ACHAhSZDK8P3D85ZNfP1TH5krGxxqUHATANK2dRxgWJyiKLoTVdk6ctB6dos1V6xyTv7` |
| Full withdrawal 1 (keeper 2) | 1,246,418 | `f81pNEit7R121ikeK4AeVqUig3nkgmUuPKFMdUQc3sJvXG6GnRfmu1QDxa1ey3EC4JhkwFNH3MKbykbSbe91T8d` |
| Full withdrawal 1 (keeper 3) | 1,248,369 | `3s5fhYGSqXNkZ2bJsdggEUmGamMYKpj7zHgJxdNE2pKoxAL3PvoV3w8ArFbzvqdAFzZQaCdbbtjJ2eto6z4jz71E` |
| Full withdrawal 1 (keeper 4) | 1,249,535 | `4g9GJ3fNQYftiM64t6pHMf97oh4GcnxTfcsgCvkTZC2N59cngkpMAPMWbW2m5PawkTv6gFZWwnfdfFkbX6AxZqzF` |
| Full withdrawal 1 (keeper 5) | 1,249,378 | `4x8VEtNNvtHZtNTxR9huRyuEJG3yQ8vFqdncSzz4Lgw5vLr7bWX6anE8pGWRXGZoGuoGoyob49YzawPKH59CT5jq` |
| Full withdrawal 1 (keeper 6) | 1,248,494 | `3NNjatp2EkrkuXjAHBS9YBp9YZJAettKPgtFkVaScwgnGau5SPHiiYjC8jt5sm9z7Lv4ZCNfsjByiihyggmVWB7y` |
| Full withdrawal 1 (keeper 7) | 1,243,018 | `3GfkoD6ZSmWGfpfLqW8ZnMhWR3d7Krzv5USZSxnagzJ3EqdAsaLpNNqhbEEbpte3UPuFHRBGEJ6AJnVD1UM3jQXH` |
| Full withdrawal 1 (keeper 8) | 1,245,396 | `3hXLFFFDkeURG1bDdxurAGZ2ZqDCnPdn8jq2jJLBPdWBG9mWSFCVYoUt2ciD782PyBJ83Yo1gJ6iQ7sZEkkM54WA` |

Final token balances: **source 992, vault 0, destination 1,008**, sum 2,000. Destination is exactly 600 + 400 + eight × 1. Unspent funded user-note value **0**, keeper-note value **0**; **ten retained zero-change records of value 0**. No token remainder. The 992 source tokens were never deposited; they are not stranded shielded funds. Pool/mint/history/token-account rent was not reclaimed or claimed zero.

Public SOL refund destination: `FRbVZHWsdBiFb1vWZP5VUgvrAardVjeDKsYapPUb1sNN`. Payer at final asset read: **500,000,019,411,552,560 lamports**. `submission.rs` checks every used proof account, lookup table and base at zero after its finalized refund before returning; verifier buffer is also read back at **0 lamports**. Final verifier-refund signature `3JERc6VvJbV2uBSx3SZWBmSE7Aygf4o7zSyDDtib8dheaSD9K9xE7w1N1w4bQyYh3uXxjD59j3corT9MUGp8bTPA`, CU **1,447**, slot 31740. The full CU table records the other refund signatures. All 11 base keys/candidate recovery records, all note keys/openings, anchors and both validator ledgers remain retained; no key/account cleanup occurred.

The runner's `timings` are elapsed real-prover fixture observations, not paired G-SIZE measurements. Its inherited `same_semantic_inputs` / `fresh_distinct_nonces` logger fields do **not** mean a direct/wallet pair was run; there was no direct prover baseline or fresh performance gate. Only the actual commands and receipts establish what ran.


## (a) Keeper compute — read-only fixture measurements

Sources: `origin/future-version:evidence/aspis-extraction-20261112/lead-pin-checks/devnet-a2-run3-20261118/run3-public/transactions.json` and local `../devnet-a2/CU.tsv`. [keeper-fixture.tsv](keeper-fixture.tsv) has additional indices. No keeper-cost experiment ran.

| Next leaf index before deposit | Devnet CU | Prior local CU |
|---|---:|---:|
| 0 (keeper-1-0) | 929,529 | 931,087 |
| 1 | 1,333,519 | 1,336,725 |
| 127 | 1,338,412 | 1,341,531 |
| 254 | 1,343,284 | 1,346,442 |
| 255 (rollover, maximum) | **1,352,285** | **1,355,553** |

The devnet first lane already held the user deposit, so its keeper starts at index 1; the local first lane starts at 0 (932,703 CU). Index means lane leaf index, not attempt number.

Cost comes from current-state validation, append, encoded-state validation, root-page validation and genesis/rollover allocation, token CPI, and PDA searches. `pair_forest.rs:1066–1123` uses strict decode and encode on deposits; the checkpoint-only invariant optimization at this pin does not remove these. `incremental_merkle.rs:325–375,403–431` reconstructs a nonempty/nonfull tree through depth 20 during validation. Genesis skips old-root reconstruction. Append at :139–170 performs trailing-one carries followed by the remaining levels, **20 total parent hashes**, not an ever-growing walk beyond depth 20. Final-full-state validation has its separate shortcut. `history.rs:149–217` scans the filled roots (up to 256) and unused tail; `pair_forest.rs:1163–1188` chooses and prepares genesis/current/rollover page mode. Hence the page-position slope and rollover spike; reaching a higher carry level alone does not add another 20-level append.

**Whether any reachable pool state exceeds 1,400,000 CU is not established by these records.** The observed headroom is 47,715 CU devnet / 44,447 local. Deeper indices do not create unbounded tree-depth work, but these two fixtures do not cover all PDA bump-search outcomes, page addresses, account states or runtime conditions. There is neither a demonstrated over-limit keeper state here nor an exhaustive/analytical upper bound. Treating the measured maximum as a protocol-wide ceiling would be unsupported. No new run was authorized for this question.

## (b) HW-SPEC read-only source attachment

HW-SPEC read from local `future-version` on 18 November (Git blob `57c256378379501a8956ae176ac72b4f24252800`). “Tested” below refers to existing native fixtures, not a distributional or formal result. No implementation or new run for this table.

| Requirement | Source lines and exact qualification | Status |
|---|---|---|
| ≤8 attempts/call; ≤2 calls/payment session | `prover.rs:695,949–968` caps attempts; wallet `spend.rs:167–171` checks returned count. `session.rs:26–37,67–85` rejects zero calls but **does not reject calls >2**; `spend.rs:65–78` likewise takes a caller budget. The local runner passes 2, and prior WALLET-3 tests exercise exhaustion, but the API does not enforce a universal two-call cap. | Eight: holds by construction / tested (reused). Two: **untested and not enforced as a fixed maximum**. |
| Salt seed uniform over full width, independent of history (§13 E3') | `RealR1_publication.rs:37–44,139–145` calls the OS provider per entered attempt; `state_only_entropy.rs:80–86,383–408` draws 64 bytes, splits into two 32-byte seeds, then accepts only when **both are nonzero** (:398). Actual width is 256 bits; accepted salt seed support is `2^256−1`, not all `2^256`. Under independent uniform OS draws it is uniform on the nonzero support; history independence is an OS/environment assumption, not tested or proved. | Full-width uniform law as written **does not hold by construction**; independence untested. Lead/RR must reconcile CoinLawK2; no prover edit here. |
| Instance ownership (§11), numeric reuse k | `spend.rs:99–126` creates fresh call keys and uses the supplied anchored ledger; `RealR1_client.rs:10–19`; `prover.rs:293–324,949–968` reserves fresh attempt material and constructs a new backend, no cached backend crosses retries. `state_only_entropy.rs:1360–1399` create-new reservation survives rejection/failure. One shared device ledger is an operating obligation: the API accepts a caller-selected ledger, so one-device uniqueness cannot be inferred merely from a single call. HW-SPEC §11 sets **reuse parameter k=1** conditional on O1–O5; the numeric substitution is in the RR coverage term quoted by §11, `C(264,22)/C(2^18,22)`, not the runtime retry index `k` or a wallet numeric argument. That conditional spec expression is not established here. | Fresh backend: holds by construction / ledger/freshness tested in WALLET-1–3. Global ownership and source-to-model attachment **untested**, conditional on E2/O5. |
| ≤66 attached opening events per call | `prover.rs:586–600` has 22 query positions, opening C1, C2 and folded data at each: `3×22=66` logical opening events, possibly duplicate positions. `:509–517` serializes them after acceptance checks, with the backend owned by this attempt. `:949–968` returns only the accepted attempt; refused attempts expose no saved output. Six multiproof node slots are not six additional leaf-opening families. | Serialization count holds by construction. **Formal attachment of those events to RR instances is untested here**; no new event census/replay. |

## Reuse, timing and release

No G-SIZE rerun, full prover/statement suite, SBF build, extraction, Lean replay or axioms audit. Cite WALLET-1/2/3 conformance/plants, WALLET-3 REPORT.md/SIZE.md (maximum wallet overhead +0.557%), WALLET-4 REPORT.md (privacy-lead guard4 median +0.83%), PIN3-REPORT.md C1/C2/C3 receipts, and DEVNET-A2 pinned-ELF and program-readback receipts. Hash checks authenticate the reused four ELFs, with the current Pool hash `9bfa408a…` rather than WALLET-4's old Pool. Host dependency sources matched `pinned-source.sha256`; wallet bytes are in the pre-example and tested-final manifests; `wallet-source-handoff.sha256` also includes the two later recovery-string corrections.

The paired timer in `examples/paired.rs:443–444` wraps `PreparedSpend::prove`; neither that function, `CallKeys::fresh`, ledger checks nor the publication wrapper changed. Modified `PreparedSpend::{transfer,withdrawal}` and note generation run before that timer; `seal_note` runs after proving. **No timed prover-call function changed in this wallet patch.** Full-redemption inputs have no fresh paired timing receipt; any requested fresh comparison is owed in a quiet window, not run in this lane. Prior timings do not establish performance of every new input shape. The current pin itself also has different prover/compiler bytes from the old paired baseline; a fresh current-pin paired performance claim remains owed in a quiet window, independently of this patch. No such timing was started.

`broadcast_supported()` remains false. Keeper dust is addressed only to the extent the local result below demonstrates; it is not the sole remaining qualification now that HW-SPEC §§11–13 have added obligations. Release still needs production UI, secure keychain/storage, production RPC/signing integration, E2 device/rollback operating controls, reconciliation of C1's obsolete positive-change wording with approved PIN3, fixed two-call policy disposition, the exact salt-seed-law correction, and RR ownership/opening/source-refinement attachment. Two further source-read qualifications prevent treating the prior native matrix as coverage of every later HW-SPEC addition: `examples/redeem.rs::main` (like the reused local runner) installs no Q1 silent process panic hook, and `upload.rs:34–91` has no zeroizing `Drop` for `CallKeys`/its unused seeds; the diagnostic example additionally retains candidate seeds on-device through `RetainBase::retain_call`. Freshness/nonpublication tests do not test wiping. These are pre-existing path gaps exposed by reading the current spec, not changes to the prover. No secret/key was wiped in this lane. No redirect-resistance, privacy or security theorem follows from this run.
