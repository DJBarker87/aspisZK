# WALLET-3

Status: target not yet established.

Continues WALLET-2 at 60e225c892914872e420e31456c801a370b2cc1e on
aspis/wallet-20261117. Client-only changes; no pin move, on-chain deployment,
prover/statement change, Lean work or remote-chain transaction is authorized.

Implementation: public-page keeper and preflight, bounded payment sessions,
append-only record inventory with an optional independently retained rollback
anchor, and subprocess-kill tests at all eight pinned ledger filesystem steps.
Results and remaining gates will be recorded after the admitted host jobs.
All keys, notes and ledgers are retained under W/wallet-3. Nothing is cleanup.

A new conflict requires lead disposition: the smallest positive keeper deposit
is one asset unit; the pinned compiler requires strictly positive withdrawal
and change, so it cannot withdraw that note. The keeper never deletes that
note's authority. An amendment permitting a full-value withdrawal (with proper
pin gates), or a separately approved recoverable keeper funding policy, is
needed. A value-two deposit recovers only one unit and still leaves one locked;
it does not solve full recovery. No silent amount or compiler change is made.

`broadcast_supported()` remains false pending all gates and the recovery issue.
No source refinement or redirect-resistance result is claimed.

The first fresh-pool run (WALLET3-local-04) reached a full page with 255
finalized keeper deposits, then its rollover simulated `InvalidAccountData`.
WALLET3-rollover-11 repeated it with the allowed 256 KiB heap: same rejection.
The cause is client flags: `require_program_account` checks exact writability;
`validate_lane_current_page(..., false, ...)` requires the old full page RO.
Both deposit and terminal builders had always marked it RW. The correction
uses RO for the old page only during rollover and RW for the new page. The
failed transactions and public page snapshot remain in the record. The old
pool, all 256 planned keeper notes (one unsent), user notes and keys remain
retained; no cleanup is authorized by this correction.

The corrected fresh run WALLET3-local-10 finalized the keeper rollover and
proved the transfer, then stopped before funding with `SessionAllowance`:
its initial 100,000,000-lamport allowance was below the pinned proof account's
394,151,760-lamport rent (56,503 bytes). This is retained as a fail-closed test,
not a successful payment. The local harness now uses an explicit 2,000,000,000
lamport gross allowance per actual payment session, still with two calls.
`resume_before_upload` refuses any prior terminal or funded proof/base, reuses
retained notes/keeper leaves and the already synced ledger, and records a NEW
approval rather than resetting the aborted session. It skips setup and deposits.
Build20 found a scoped verifier-buffer variable; build22 moves it outside the
setup-only block. No funded key, note, page or ledger is removed or truncated.

WALLET3-resume-23 completed the retained fresh-pool run: deposit, 256 keeper
deposits (including rollover), finalized rejected transfer, fresh proof of the
same request, successful transfer and withdrawal. The final successful transfer
writes pair index 256 on page 1. Final source/vault/destination token balances
are 744 / 1006 / 250; user unspent notes total 750 and keeper notes total 256.
Verifier buffer, funded selected proofs, lookup tables and bases were closed
and checked zero; all keys remain retained. Refund destination is
`CRe453TCoWP6C9NBH3FF9bawwmefnnTcG4MidsEKFita`.

The public audit counts 504 finalized transactions, three delegated fundings,
three approvals (one aborted 0.1 SOL session, then two 2 SOL payment sessions),
three published calls and one successful-but-unfunded proof call. The actual
transfer re-proof uses one approval across both funded calls. It reveals no
unused seed/address, nullifier key or private note salt in any signed bytes.
The independent RFC9180 audit decrypts 262 payloads with tag/position plants:
256 keeper deposits, user deposit, two recipient/change pairs (failed/successful
transfer) and withdrawal change; three proof accounts reconstruct exactly.

Tooling errors are retained explicitly. The first export scan kept WALLET-2's
root and created one NEW public audit file there. Its birth time and content
were checked, recorded in export-routing-error.json, then only that new public
file was removed to restore the predecessor namespace. No predecessor key,
note, ledger or existing artifact was modified. The corrected scanner pins the
WALLET-3 output root; a stale-root mutation FIRE precedes restored PASS in
WALLET3-export-plant-26. WALLET3-audits-24's HPKE result is valid; its export
result is invalid. WALLET3-export-25/26 are the corrected export results.

WALLET3-size-16 generated no proof: copied fast-snapshot absolute paths failed
validator startup. The snapshot/account files remain preserved in WALLET-3;
WALLET3-size-27 uses the portable archive and enforces admission before pair 1.

Pin-drift qualification discovered while cross-checking the four ELFs: the live
future-version ASPIS-PIN-RECORD now lists client pin
`dd3a383a63f81e33cd14c9b36a846dd8580a1aa7` (CAND2/guard4), succeeding the assigned
`ea976ef67b607cd4895de3663cc24d4e05965f87`. Its on-chain ELF hashes are unchanged
and match this run. This lane deliberately keeps the prompt's ea976ef67b6 prover,
statement/compiler and the exact WALLET-2 timing inputs; it makes no claim that
the wallet was built or extracted against dd3a383a63f8. The lead should land or
rebase client-only wallet changes onto the new pin with the relevant focused
integration/measurement checks; do not silently relabel these old-pin receipts.

Final outcome: WALLET3-size-34 completed all ten alternating pairs with the
original WALLET-2 request/compiled-public hashes. Every pair passes the unchanged
+10% rule; maximum ratio 1.005571. Admission load ranged 1.35–2.55, no other heavy
scope, three other slot locks held, MemoryHigh=MemoryMax=8 GiB, swap disabled,
zero pressure/OOM events. Scope exit0, wall14:10.58, RSS2,235,612 KiB, cgroup peak
3,623,559,168 bytes. No failed pair triggered the prover-free diagnostic.

The exact assigned-pin host audit matches 457 source/manifest files, with a
copied-source mutation FIRE/PASS. The newer dd3a383a63f8 client is not covered.
All final results, limits and corrections are in REPORT.md; SIZE.md has the
complete timing table. 32 of 80 scoped attempts were used, with every exit and
resource receipt retained. `broadcast_supported()` stays false: keeper unit-note
redemption still needs lead/owner disposition, and newer-pin integration and
wallet extraction/refinement remain. No key cleanup or proof claim.
