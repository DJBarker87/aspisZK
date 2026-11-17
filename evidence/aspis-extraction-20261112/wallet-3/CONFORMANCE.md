# WALLET-3 conformance delta

Status: target not yet established.

The unchanged K1–K8, E1″, E3, R1–R2 and C1–C3 mappings/plants remain in
`../wallet-2/CONFORMANCE.md`; no entropy law, privacy theorem or source refinement
is inferred from these tests. `FIRE/PASS` means a compiled assertion failure
(exit 101, not a compilation failure), followed by restored-source exit 0.

| Requirement | Implementation / test | New compiled plants |
| --- | --- | --- |
| B1: exact rollover account flags | `deposit_instruction`, `build_terminal`; deposit/layout tests check old page RO, new page RW | plants-13 DEPOSIT-rollover-flags, TERMINAL-rollover-flags FIRE/PASS; first real failure and heap diagnostic retained |
| B1: missing output page | `keeper::check_output_lane`, `check_page`; `keeper_missing_page_stops_before_funding_and_upload` | plants-13 KEEPER-preflight FIRE/PASS; plants-18 strengthens fixture to both transfer and withdrawal, FIRE/PASS, no funding/upload trace |
| Public keeper, K3 exclusion | `operator_note_for_lane`, `provision_step`, `needs_provision`; minimum/lane/schedule/page tests | plants-13 KEEPER-minimum, lane, full-page, schedule FIRE/PASS. Operator sampling is separate; user generator unchanged |
| P1: finite session | `PaymentSession`, `SessionBudget::begin_call/debit`, `submit_session`; allowance and two-call tests | plants-13 SESSION-calls, allowance FIRE/PASS; exhausted call and gross outlay fail closed |
| P2: immutable payment | request/payer binding and one-use registered artifact in SessionBudget | plants-13 SESSION-binding FIRE/PASS; amount, payer and repeated artifact rejected |
| One approval across re-proofs | `approve_payment`, `fund_authorized`; two finalized synthetic outcomes in one session | plants-13 SESSION-one-approval FIRE/PASS. Local approval records distinguish an aborted underfunded session from replacement payment sessions |
| E2: exclusive lock | existing ledger lock plus independent anchor lock; exact-path and alternative-anchor tests | plants-13 E2-lock FIRE/PASS; advisory/one-filesystem limitation explicit |
| E2: no removed/truncated records; older backup | append-only filename/length/content hash anchor; older/mutated separate fixtures | plants-13 E2-rollback FIRE/PASS; current directory reopens. Missing anchor and double enrollment rejected |
| E2: sync before publication | pinned NonceLedger file+directory sync, wallet pre/post inventory sync | plants-13 E2-sync-file, E2-sync-dir FIRE/PASS, isolated negative prover tree only; production prover unchanged |
| E2: crash interpretation | real subprocess killed after all eight filesystem effects | `e2_kill_every_ledger_step`: completed create_new burns nonce even for empty/partial files; earlier kills publish nothing. Sync-removal plants exercise the same actual generic ledger |

The final production-library unit run is WALLET3-build-12: 52 passed, one
ignored prover-free diagnostic. The test-only transfer missing-page expansion
was focused and replanted in WALLET3-transfer-plant-18; it does not change the
production submission body. No unchanged full regression is repeated afterward.

Earlier plants-06 recorded seven FIRE/PASS pairs, then correctly refused to
count its weak full-page fixture as FIRE. plants-08 strengthened that fixture
and the alternative-anchor lock fixture, then recorded six FIRE/PASS pairs.
plants-13 repeats the final relevant cases and adds exact rollover flags.
Those earlier results are retained, not substituted for final results.

The keeper withdrawal requirement is OPEN: its one-unit note cannot support a
positive withdrawal plus positive change under the pinned compiler. No recovery
PASS is claimed. E2 filesystem/device clauses that code cannot enforce are in
E2.md; a process-kill test is not a power-loss or hostile-OS test.
