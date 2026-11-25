# WALLET-3 lead report — 17 November 2026

Status: target not yet established.

Assigned base 60e225c892914872e420e31456c801a370b2cc1e, branch
aspis/wallet-20261117. Final wallet/benchmark source is recorded in
SOURCE-MANIFEST.json; local binary snapshots in final-binaries.sha256,
resume-code.sha256 and paired-code.sha256. No Lean or extraction run occurred;
`#print axioms`: not applicable. Redirect resistance of observed proofs remains
not established.

| Gate | Result and scope |
| --- | --- |
| G-ONCHAIN | PASS: no programs/ change; actual loaded immutable program bytes match all four assigned ELF hashes, plus the ancillary noop. Bit-flip plants FIRE. |
| G-PROVER | PASS against assigned ea976ef67b6: no prover/statement/R1-client changes; 457 host source hashes match. Copied-source hash plant FIRE/PASS. The later dd3a383a63f8 client pin is not covered. |
| G-SIZE | PASS: all ten prescribed alternating pairs, identical WALLET-2 request/compiled-public hashes. Maximum ratio 1.005571 (+0.5571%). No pair omitted or repeated. |
| G-E2E | User deposit, transfer, failed-terminal/fresh re-proof, withdrawal and keeper rollover PASS on a fresh pool with zero genesis history pages. Keeper redemption remains OPEN separately. |
| G-SPEC delta | 15 compiled plants in plants-13 FIRE/PASS; strengthened transfer/withdrawal missing-page fixture replanted in plants-18. Inherited finite-test/operational qualifications remain. |

## G-SIZE and host conditions

The full ten-row table, clocks and admission loads are in SIZE.md, with raw
rows and every uptime/scope snapshot in size/. Every measured pair had load
below 4 (1.35–2.55), no other heavy scope and the other three shared slot locks
held. FV_CAP_G=8; MemoryHigh=MemoryMax=8 GiB; swap disabled; four pinned CPUs,
Rayon=2. high/max/oom/oom_kill events are all zero. WALLET3-size-34 exits 0,
wall 14:10.58, peak RSS 2,235,612 KiB, cgroup peak 3,623,559,168 bytes, swaps 0.

WALLET-2's three failed individual pairs and pressure result remain unchanged.
Scopes16,27,32 ran zero proof calls: snapshot startup failed, then two admission
waiters were corrected to queue at kernel lock release. None supplies a timed
sample. Scope34 is the sole measured run. No pair failed, so the conditional
prover-free diagnostic was not run; the +10% rule was never changed.

## Keeper and local transaction evidence

`keeper::provision_step` uses only public AS8D deposits from operator authority,
value one, and a bounded operator-only lane search. It authenticates public
master/lane/page state and requires durable note retention before returning an
instruction. Re-read after finalization; provision missing genesis pages and
near-full pages until healthy. User notes are drawn once; no user lane selection
or rerandomization was added. KEEPER.md records the exact public-state check.

The missing-page transport plant covers transfer and withdrawal and has no
funding/upload trace. The first fresh pool (local04) also observed a missing
output page before proving. Its rollout then found a client flag error: the old
full page must be RO, rather than RW, during rollover. A heap-only diagnostic
reproduced the rejection. Both deposit/terminal builders were corrected and
planted. The corrected fresh pool (local10) naturally had coincident initial
input/output lanes; no secret was rerolled. It filled page0, keeper-deposited at
index255 to allocate page1, then the successful transfer wrote pair256 there.

Final local10 balances: source 744, vault 1006, destination 250 asset units;
user unspent notes 750, keeper notes 256. The 504 finalized transactions and
signed-byte hashes are in public/; key operation hashes are in TRANSACTIONS.md.
The independent RFC9180 audit checks 262 payloads with corrupted-tag and
wrong-position FIRE before PASS. Three proof accounts reconstruct exactly.
Every signed wire is scanned for unused seeds/addresses, nullifier keys and
nondeposit salts; none was found. These are finite scans, not privacy proofs.

Refund destination: `CRe453TCoWP6C9NBH3FF9bawwmefnnTcG4MidsEKFita`.
Proof/base close/refund signatures and finalized positive-to-zero balances are
in public/refund-summary.json. The code also checks every lookup table and the
verifier buffer zero after close. ALL keys, notes, ledgers and anchors remain
retained on the host, including the failed pool and the unfunded aborted proof.
No account/wallet key was deleted, burned or unlinked.

## One approval across re-proofs

PaymentSession owns the immutable PreparedSpend and binds payer, gross lamport
allowance and finite call budget in one approval. Each fresh call consumes the
budget, including failures. Submission accepts only that session's unconsumed
artifacts, checks request/payer, debits proof funding, table rent and funding
fees before signing, and calls fund_authorized without another approval.
Refunds never replenish the allowance. Tests plant binding/counter/allowance
bypasses and an extra approval. SESSION.md states the trusted signer boundary.

The local fixture first failed closed before funding: its 0.1 SOL allowance
was below the 394,151,760-lamport proof rent. That aborted approval remains.
A guarded pre-upload resume proves no terminal or funded proof/base exists,
keeps the same notes/ledger/pool, and obtains a NEW 2 SOL approval. The executed
transfer's two funded proofs share that approval; withdrawal has one separate
2 SOL approval. Thus three approvals are recorded in total, including the
aborted test session; no budget was silently reset. Sessions are memory-only;
a crash requires reconciliation and a newly approved replacement session.

## E2 coverage and limits

An exclusive ledger lock and separate anchor lock, private/no-symlink paths,
inode checks, append-only filename/length/content-hash inventory and pre/post
sync now run on the wallet path. Explicit external-anchor enrollment is
create_new; a missing anchor fails closed. Older/missing/truncated-record
fixtures are rejected; the current ledger reopens. The subprocess harness kills
after all eight actual generic-ledger filesystem effects; after create_new,
even an empty/partial record refuses reuse. Both sync calls have compiled plants.

Code cannot enforce one physical device, prevent privileged/path races inside
the pinned path-based backend, prove hardware fsync/power-loss semantics, or
detect coordinated rollback of both ledger and anchor. Locks are advisory.
Use one exclusive ledger and an independently retained anchor; never restore
older backups or run concurrent clones. E2.md distinguishes these operating
requirements from the single-device tests.

## Remaining deviations and corrections

1. **Keeper redemption blocks release.** A value-one note cannot satisfy the
   pinned single-input compiler's positive withdrawal AND positive change
   conservation check (`pair_forest_trace.rs:468–472`). Value two still leaves
   one unit locked. The lead needs an approved full-redemption path and the
   corresponding HW-SPEC/compiler/pin checks, or explicit owner disposition of
   permanent retained dust. This lane changes neither the amount nor the pin.
   Keeper withdrawal has no PASS; every affected authority is kept.
2. The live pin record advanced to dd3a383a63f8 while this lane retained its
   explicitly assigned ea976ef67b6 baseline and exact WALLET-2 timing inputs.
   Land/rebase client-only wallet changes onto the newer pin with the relevant
   focused checks before claiming coverage of that prover/compiler.
3. E2 operating assumptions above, production UI/keychain/RPC integration and
   wallet extraction/source refinement remain. No RR sampler, binding,
   transcript, entropy or composition theorem follows from these native tests.

`broadcast_supported()` therefore remains false. The successful local flow and
G-SIZE gate do not close keeper redemption or qualify the later client pin.

Tooling exception: a copied export scanner initially created a new public audit
file in WALLET-2. Birth/content were verified; only that newly created public
file was removed. No predecessor key, note, ledger or pre-existing file changed.
The corrected root is pinned and a stale-root plant FIRE precedes PASS. The
invalid export result is excluded; the independent HPKE result from that scope
remains valid. Details are in README.md and export-routing-error.json.

32 of 80 scoped attempts were used; all exits, commands, source qualifications,
wall/RSS/cgroup/swap evidence and failures remain in ATTEMPTS.md and receipts/.
No mainnet/devnet transaction, deployment, on-chain/prover change or key cleanup.
