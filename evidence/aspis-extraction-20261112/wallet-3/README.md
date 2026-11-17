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
