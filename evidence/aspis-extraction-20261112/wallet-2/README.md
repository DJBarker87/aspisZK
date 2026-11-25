# WALLET-2 lead record — 17 November 2026

Status: target not yet established. Lead: zk-73. Tool record, nothing proved.

The client now assembles AS8D with its K6 payload, generates E1″ seeded proof
addresses, uploads only the selected proof with parallel fixed-offset writes,
and submits one terminal transaction containing adjacent ASC8/ASQ8 with the
Pool's account list. Real pinned verification accepted a local transfer and
withdrawal after a deposit. This is a working local integration with explicit
genesis provisioning, not a completed production release: G-SIZE has failing
individual pairs, production history-page provisioning and payment-level
approval across re-proofs remain open, and operational/proof obligations remain.
`broadcast_supported()` therefore remains false.

Base: WALLET-1 `2b872224dde73844397b16f7d23bcf9d5c3cef2c`.
Design committed first at `505b13418f2`; implementation `bd35dda4dbc`, runtime
corrections `ff5d55f6979`. The final source manifest records the remaining import
fix and exact file hashes without claiming that intermediate uncommitted
development snapshots were frozen release revisions.

## What ran

All chain operations used a fresh/retained LOCAL solana-test-validator ledger on
the dedicated Linux build host, through loopback-only clients. No remote cluster
was queried, cloned, funded or sent a transaction. RPC endpoints exist only in
the process environment. The native validator is Agave 2.3.0; its RPC listener
bind behavior is not used as an endpoint authorization check: both adapters
validate loopback and bypass proxies. The four pinned ELFs were copied, never
rebuilt, and both file bytes and actual loaded ProgramData ELF tails matched.

| Program | Pinned and loaded SHA-256 |
| --- | --- |
| Verifier | `ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9` |
| Pool | `ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e` |
| Upload | `9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874` |
| Registry | `7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab` |

These are the hashes in future-version's ASPIS-PIN-RECORD for pin
`ea976ef67b607cd4895de3663cc24d4e05965f87`. Hash-mismatch plants modified one
byte only in memory, fired, then passed against the real loaded bytes
(`public/loaded-programs-33.json`, also checked in38). The ancillary official
`spl-noop 1.0.0` was built separately: SHA-256
`79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9`.

The harness initialized the SPL mint/accounts, registry, verifier checkpoint
buffer and Pool through actual local instructions. It generated notes of 1000,
600,400 and350 base token units without lane selection; deposited 1000,
transferred 600 with 400 change, then withdrew 250 with 350 change. The mint has
six decimals. Final checked balances (`public/result.json`): source 0,
Pool custody 750, withdrawal destination 250; retained unspent private notes total 750.

| Operation | Finalized slot | Signed transaction bytes SHA-256 |
| --- | ---: | --- |
| Deposit | 520 | `e8de0bfb595b1abe4ce7c3fe0ae1ed58fe53099b0aef4f24eae3ce1f29e0e06b` |
| Deliberately rejected transfer | 1232 | `242ac3fcbe548f61df7ac8b9f42f9f0bddcb9ce5f921171bb159ada3c59bb4c9` |
| Transfer after fresh re-proof | 3043 | `596259a0da1494a6727ef2490093f7ecd2d111f72f10cea73ab5b7d9cd0d2ab0` |
| Withdrawal | 4087 | `1d5db7d95e54ff4a02b1fcc6840f0891dd0d54e437a96f6842728bf304d7ab03` |

Signatures, in the same order:

```
5ZaoMUv6GMQEk5nQ4bP7SQTLX4Moo4DuPLkHY2B54ZbaapFT4D9naWunEiFMSVh8Eoes8kFDVusUEPFnsfCYUaDY
4DHwuTpFrLw5AC1cUCJe6gtxqtcZ2qC5ae6rwPVPUFZgKdDrjvQdj1vrHqGmNw1Cqj2xnfJVwkNWfyddTs4MRQLW
23svxeLiud1KdQKZ6DBAPWioCAfDfkEPkJxDSeUV81cmpcMJMNo7PE93oGf8ZNuoneqoVTB4xdx4wK8VUbcCU1FJ
4DXKGeVPTVCwb2GEVmeZU9VBN5zpVTcH49qqq2tmhhBmYuUccswfRdnZvQkoLyfQb5WNUxodYYXoD8HgfpdZeCVY
```

Each signature indexes raw signed bytes and finalized getTransaction metadata
under `public/`. The failed transfer intentionally used compute limit 1. A fresh
entry call later proved the exact same 320-byte request, with fresh OS nonce
material, and succeeded. Transport/preflight failures during development are
also retained and are not mislabelled as finalized chain rejection. A separate
real OS-entry nonce-reservation refusal test returns no artifact and has an empty
network transcript. No chain operation occurs for that failed entry call.

The transcript audit scans every signed transaction, including unsent/preflight
records, against all on-device unused seeds and addresses. It checks terminal
order, packet size, bytes hashes, nullifier-key absence, and nondeposit-salt
absence. An independent RFC9180 reference decrypts ten recorded deposit/transfer/
change payloads and reconstructs their public commitments; tag and position
plants fire before each pass. It also reconstructs five uploaded proof accounts
from public writes. Raw proof bytes are those returned by the unchanged entry.

## Local provisioning qualification

The local genesis explicitly preallocated eight zero-filled Pool-owned page0
accounts at canonical history PDAs. AS8I does not allocate pages; AS8D allocates
only its deposit lane's page, while ASQ8 requires an existing Pool-owned output
page. Choosing note secrets to hit an allocated lane would violate K3. Thus the
test did not demonstrate a fresh production pool's general page/rollover path.
Correction proposed to the lead: specify an authentic production provisioning
contract or approve a separate allocator/pin change. No on-chain patch or
secret-conditioned lane selection was made in this lane.

Agave 2.3.0's CLI `--upgradeable-program ... none` encodes Some(default authority),
which the pinned registry correctly rejects. The harness therefore constructs
immutable loader-v3 genesis Program/ProgramData metadata explicitly and verifies
the actual loaded authority is None and ELF bytes unchanged. The issue is visible
in the primary [test-validator implementation](https://raw.githubusercontent.com/anza-xyz/agave/v2.3.0/test-validator/src/lib.rs)
and [CLI argument handling](https://raw.githubusercontent.com/anza-xyz/agave/v2.3.0/validator/src/bin/solana-test-validator.rs).
This is local harness configuration, not a redeployment or pin change.

## Gates and remaining deviations

| Gate | Recorded result |
| --- | --- |
| G-ONCHAIN | PASS for unchanged source boundary and exact four pinned ELF hashes, including loaded-byte audit. |
| G-PROVER | PASS for unchanged prover/statement/cost-probe and root Cargo source. Actual publication entry and pinned verifier exercised. Resolved client features recorded separately. |
| G-SPEC | Finite test evidence: 42 release unit tests pass; 18 new compiled FIRE/PASS plants plus 16 inherited W1 plants. K8/E3 and operational E2 include explicitly labelled source/document checks and trust assumptions. Full formal/operational conformance is not established. |
| G-E2E | Deposit→transfer→withdrawal accepted locally with real prover, qualified by explicit history-page genesis provisioning. Final balances and refunds checked. |
| G-SIZE | Fails the individual-pair +10% reading. All pilot and prespecified paired results are in SIZE.md; aggregate diagnostics do not erase individual failures. |

The prespecified run completed 20 calls in 20m12.79s, exit 0, peak process RSS
2224712 KiB, cgroup peak 3221934080 bytes, zero swap and no OOM/max events.
The scope did encounter memory.high pressure (3473 events). Aggregate ratios
are 0.981243 for transfer and 1.021097 for withdrawal; two transfer pairs and
one withdrawal pair exceed +10% (largest +18.05%). All 20 used one attempt.

One approval callback funds and authorizes each successful entry call's base and
used-only lookup table; remaining transactions use that ephemeral signer. Writes
are sent in parallel batches (the runtime serializes conflicts on the one proof
account). A re-proof currently requests a new funding callback. Proposed
correction for one approval across an entire payment: a bounded retained payment
session explicitly binding the immutable request, total fee/rent allowance and
finite call budget, with a production signer adapter. This lane supplies no
production UI, keychain or remote RPC adapter and makes no claim that a headless
test callback constitutes a completed user-consent UI.

E1″ is implemented as written; its privacy-lead review is external. The durable
ledger enforces lock/path identity and pinned sync reservations, but no test
proves OS durability, one ledger per actual device, path stability or anti-rollback.
The correction is an explicit deployment/backup contract plus extraction and
operational review; do not replace freshness or silently restore ledger backups.

Proof timing remains outside the +10% gate for some pairs despite one attempt
per call. Further work should isolate wrapper time from the unchanged entry's
randomized proof cost under a new prespecified diagnostic; do not reuse nonce
material, discard failed pairs or change the gate after seeing results. No claim
of RR, witness hardness, privacy composition or extractor acceptance follows
from these native tests. See [EXTRACTION-READINESS.md](EXTRACTION-READINESS.md).

## Keys, refunds and reproducibility

Retained refund destination:
`A2Jg9ji9SheMLEHc31Jnr6QzTiBY9uUFaVDuk4aGz9eF`.
After finalized outcomes, selected proof accounts close to their bases; lookup
tables close after deactivation cooldown; bases refund their balances less exact
fees to the retained payer. The runner verifies all three are zero. Previously
funded accounts from preflight failures were reconciled with their saved public
plans, closed/refunded, and checked zero; signatures and before/after balances
are in `public/pending-recovery-*.json`. The global verifier buffer was separately
closed with its required 256 KiB heap and verified zero. Permanent Pool/mint/token/
history accounts and their refundable rent/authorities remain retained.

ALL task keys, note openings, device-ledger records and local ledgers remain on
the host in `W/wallet-2/local-*`; private directories 0700, files 0600. No key was
deleted, burned, unlinked or exported in this record. Even zero-funded benchmark
bases are retained. Do not delete these directories as build cleanup. Early
unfunded unit fixtures used the host default temporary directory; later tests
set TMPDIR to W/wallet-2/tmp. Those fixtures were not removed.

Rust 1.94.1, release profile, separate target/cache and fv_slot scopes were used.
Every cap/swap reservation, command, exit, wall time and cgroup peak is retained
in [ATTEMPTS.md](ATTEMPTS.md) and `receipts/`. No Lean replay was run;
`#print axioms`: not applicable. The source manifest and public evidence hashes
bind the final files. See [CONFORMANCE.md](CONFORMANCE.md) for per-item plants,
[G-SIZE-PROTOCOL.md](G-SIZE-PROTOCOL.md) for the fixed measurement protocol,
and [SIZE.md](SIZE.md) for all timing results.

The on-device export audit44 passed for all intended public/receipt/plant files
against private keys, unused candidates and nondeposit salts; no private pattern
was found. The audit exports hashes and counts only (`public/export-audit.json`).
Attempt43 was a driver syntax error before execution, corrected in44.
