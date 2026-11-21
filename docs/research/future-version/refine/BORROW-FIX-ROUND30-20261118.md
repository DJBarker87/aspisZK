Consumer: Layer 2, through `deposit_layer2_plug11` for the deposit as before; for the rollover mode with the System-created next page the tail is `layer2_of_local26` through the new `deposit_layer2_plug30` (AspisRolloverStatement30.lean), whose Layer 1 input is the proved `deposit_layer1_30`.

Answer (3): **handler success holds relative to** the adopted rows, the domain conditions, the candidate premises named below and the observation list `Obs30`, **and `Obs30` is consistent** (`ObsConsistent30`). One eleven-account tuple (lane at index 255 with a full frontier, current page with 256 filled roots, System-owned empty next page, payer, System program, one `create_account` call) satisfies the emitted handler, the whole `Antecedent30`, `CpiFrames26` and `SystemBodies26` (`rollover_whole_and_consistent30`, AspisRolloverWhole30.lean). Not UNSATISFIABLE. Every clause of the conclusion of `Statement26 .rollover` is proved from `Antecedent30` for the System-call preparation (`deposit_layer1_30`), with row S (candidate, not adopted) and two further named candidate premises. Not covered: the program-owned-zeroed rollover preparation.

# Round 30 -- the FreshRollover deposit (System-created next page): witness and clauses

21 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND30-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND30-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND30-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND30-20261118-evidence/AXIOMS.md).

## Computation targets (new, none evaluated)

* Lane at index 255 (AspisRolloverTargets30): a valid tree after 255 appends exists by induction from `append_coherent3` (`valid_at30`); its lane codec, counter word (`lane_counter30`, little-endian 255) and the next append through the unchanged `PrepareAppendGoal12` (`rollover_lane_targets30`: leaf index 255, sequence 256, canonical root).
* The 96-byte one-root prefix for page 1, first sequence 256 (AspisRolloverPrefix30: `header_probe30`, `prefix_one30`).
* The full current page, 256 filled roots (AspisRolloverPageBytes30, PageDecode30, PageValidate30): symbolic image of 64 header bytes and 256 blocks; the 256-iteration root loop through `loop_trace3` (`page_roots30`); `page_header30` (`validate_root_page_bytes`) and `page_read30` (`read_retained_root` at sequence 255).
* New opaque declarations reached: `Rent.get`, `Rent.minimum_balance`, `create_account`, `invoke_signed_copy_v1` (each as one observation), three clones.

## Witness (item 1)

Tables30 (eleven accounts; the eight-account view `V30` of round 13 serves plan and settlement), Load30, Select30 (`validate_current30`, `select_rollover30`), Prepare30 (`payer30`, `create_or_allocate30`, `require_copy30`, `prepare_rollover30`), Plan30, Write30, World30, Sites30 (`AtSuccessfulSites26`: one System call, one Token call, two writes), Antecedent30 (`SystemMetas30`, frames, row S), Satisfier30 (`Antecedent26 .rollover`), Pda30 and Consistency30 (`ObsConsistent30`), Separation30, Witness30 (`Obs30`), Extras30 and SysEq30 (the four added conjuncts), Whole30 (`rollover_whole_and_consistent30`).

## Clauses (item 2)

| Clause | Result | Theorem |
|---|---|---|
| depth, vault PDA, TransferChecked and fields, SourceSites26 | proved | `depth30`, `vault30`, `transferChecked30`, `source_sites30` (Clauses30) |
| scopedReceipts16 | proved (row S, `system ≠ token`) | `receipts30` |
| RootSuccess, Endpoints4, Nested4 | proved (row S, `system ≠ pool`) | `rootSuccess30`, `endpoints30`, `nested30` (PhysClauses30) |
| TokenEffects4, Scope4 | proved; vault unchanged across the System call by `SysMetas30` | `tokenEffects30`, `scope30` (Frames30) |
| Frames4 | proved: METAS clause at the Token call, row S and `SysMetas30` at the System call, lane length from the entry state, page length from `ReadBack30` | `frames30` |
| whole conclusion, Layer 2 | proved | `deposit_layer1_30` (`Statement30`), `deposit_layer2_plug30` (Statement30.lean) |

## Premises (item 3)

See PREMISES.md. Row S: candidate, not adopted. Also candidate, not adopted: `ReadBack30`, `SysMetas30`, and `SystemMetas30` on the witness builder instruction. Domain: `pool ≠ system`; restriction `PageSystemOwned30`. Finding: without a link between the System call's physical post-state and the helper's copy, the write guard for the page prefix is not derivable from `Antecedent26`; the added `ReadBack30` is that link.

## What this round does not establish

The rollover with a program-owned zeroed next page; transactions with several roots; other execution kinds; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; the corrected failed-transaction relation. The result is conditional on the adopted rows, row S and the named candidates; the witness shows the antecedent is satisfiable relative to `Obs30`, not a model of the opaque externals. No suspension is lifted.

## Validation

Merged `origin/future-version` (up to date). Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (ordered list in LEAN-PATH.txt, SHA256 `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`). Thirty-one modules (thirty Lean modules and one contract file) were compiled in dependency order in one replay against the final objects; every attempt exit 0, capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, one job at a time, Lean with one worker and 7000 MiB). Peak RSS at most 5,779,044 KiB, cgroup peak at most 1,466,916,864 bytes, swap 0, wall time at most 8.59 s. No memory kill, no raised limit. Earlier focused attempts (corrections of tactic shapes and statements) are superseded. Reused unchanged: all round 13 to 29 and POOL-HASH objects. No byte list, tree or hash was evaluated; no package-wide build or adversarial suite was run.

## Handoff

Established: the relative joint witness for the rollover deposit (System create call), `ObsConsistent30`, and every clause of `Statement26 .rollover` for that preparation. Added candidates: `ReadBack30`, `SysMetas30`. Remaining: adoption decisions on row S and the two candidates; the program-owned rollover preparation.

landing check exits 0.

Status: target not yet established.
