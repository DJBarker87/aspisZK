# WALLET-6 — lead zk-1a, 18 November 2026

Status: target not yet established. Nothing proved.

Implemented/tested wallet revision `b6603e5b334` (parent `3f0d1069bd0`); exact hashes in [wallet-source.sha256](wallet-source.sha256). Wallet-only code/tests/examples; evidence here. No pin/dependency/lock changes or push.

| Gap | Change and final test | Plant output before restoration |
|---|---|---|
| Two calls | `lib.rs:63–71` exports `MAX_PROVER_CALLS_PER_PAYMENT_SESSION=2`; typed refusal enforced in `spend.rs:25,51,72`, `session.rs:33,76`. `wallet6_call_cap`, `wallet6_session_call_cap`, `wallet6_third_prove_refused`: **ok** (3 refused, 1/2 accepted, third prove refused). | WALLET6-cap-01 removes upper check: `wallet6_call_cap ... FAILED`, cargo **101**. |
| Wiping | `upload.rs:29,93`, `notes.rs:160,353`, `spend.rs:553` add wiping; already-wiping envelope types included. `wallet6_wiping_types`, `wallet6_public_seed_buffer_wipe`: **ok**. Existing zeroize reused. Example candidate-seed persistence removed; durable bases and selected public recovery plans retained. | WALLET6-wipe-02 removes CallKeys wiping-drop derive: **E0277**, `CallKeys: ZeroizeOnDrop` unsatisfied, cargo **101**. |
| Quiet hook | `quiet.rs:8`; first statement of `local/redeem/devnet_a2.rs:161`, `paired.rs:192`. `tests/quiet_panic.rs`: forced retention-callback panic inside prove; **exit=73 stdout=0 stderr=0 PASS**. | WALLET6-panic-03 omits child installation: nonempty `child stderr`, cargo **101**. |

[Final receipt](receipts/WALLET6-final-04/stdout.log): **61 passed, 0 failed, 1 existing timing test ignored**; subprocess passes; all release examples compile. [Commands/resources/revisions](ATTEMPTS.md), [plant logs](plant-cap.tail.txt), [wipe](plant-wipe.tail.txt), [panic](plant-panic.tail.txt). All four scoped jobs exit 0 after checking expected plant failures; swap 0.

[Every budget, seed and prove occurrence](INVENTORY.txt); [type inventory, recovery cost, hook-refusal rationale and limitations](DETAILS.md). Unused-seed recovery is disallowed by E1''(d); interrupted unrecorded selection now requires fresh re-proving. Existing retained files untouched. Tests do **not** prove memory was never copied elsewhere or cover OS crash reporters.

Timed `CallKeys::{fresh,draw,select}` changed: paired timing **owed**, not run. No E2E/G-SIZE/prover suite/transaction/deployment/key cleanup; prior receipts cited in DETAILS.

`broadcast_supported()` stays false: production UI/keychain/RPC, E2 operations, C1/spec reconciliation, salt-law correction and RR ownership/opening/source attachment remain. Prove-time hook refusal omitted to avoid changing that timed entry; binary hook ownership remains mandatory.

Record form (18 November 2026, lead): this directory keeps the report, the attempt table, exit status, wall time,
peak memory, limits, test output and the last 25 lines of each plant log. Full build logs, launcher and admission
logs and recorded command lines are not committed; they are kept off the repository by the lead. The plant `.sha256`
files are the hashes of the full plant logs. Host paths are written relative to the lane's host directory (`W6/`),
with `BUILD_USER` and `BUILD_HOST` as placeholders.
