Consumer: Layer 2, through `deposit_layer2_plug11` for the deposit as before; for the genesis mode with the program-owned page the tail is `layer2_of_local26` through the new `deposit_layer2_plug29` (AspisGenesisWitness29.lean:29), whose Layer 1 input is now the proved theorem `deposit_layer1_29`, not a hypothesis.

Answer (3): **every clause of the conclusion of `Statement26 .genesis` is proved from the same antecedent for the program-owned zeroed preparation, and the antecedent is satisfiable relative to the round 28 rows and observations.** No clause is false there. `deposit_layer1_29` (AspisGenesisStatement29.lean:99) proves `Statement29`: `Antecedent26 .genesis` plus the added conjunct `PageProgramOwned29`, together with `CpiFrames26 root`, give `LocalPhysical10` (RootSuccess, Endpoints4, Frames4, Nested4, TokenEffects4, Scope4), `depth = 1`, the source-determined values, the one scoped receipt and the vault PDA. `genesis_witness29` (AspisGenesisWitness29.lean:53) reads round 28's tuple as a satisfier of `Antecedent29 ∧ CpiFrames26`. Not decided and untouched: the system-owned (System-call) genesis preparation and the rollover mode.

# Round 29 -- the conclusion of Statement26 .genesis, clause by clause, for the program-owned zeroed page

21 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND29-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND29-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND29-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND29-20261118-evidence/AXIOMS.md).

## What the statement is, and how it differs from Statement26 .genesis

`Statement26 .genesis` quantifies over every fresh-page preparation: a program-owned zeroed page (no System call) or a system-owned empty page (one to three System calls, which need the candidate row S). The first case is what round 28 witnessed, and it is the case treated here. `Statement29` (AspisGenesisStatement29.lean:30) is the same proposition with three changes, stated as before and after:

1. the antecedent is `Antecedent26 .genesis`, every conjunct unchanged, plus `PageProgramOwned29` (AspisGenesisSites29.lean:25): `(root.pre (a 2).key).copied_owner = pool`. With `pool ≠ system` this is exactly the zeroed disjunct of `PageFresh26` (`zeroed_page29`, :71: the page is 8256 bytes, all zero); it fixes the preparation as `ProgramOwnedZeroed` (`select_ten29`).
2. the hypothesis `SystemBodies26 system root` is not taken: there is no System call in this mode. `Statement26` still takes it.
3. the conclusion is verbatim, with the preparation instantiated to `ProgramOwnedZeroed` in the existential.

The antecedent still contains the source-supplied occurrence `AtSuccessfulSites26` and the handler equation; the conclusion's clauses are derived from them, not assumed. `PageProgramOwned29` follows from the page info's owner field and the adopted entry-owner row (`page_owned_of29`, :86).

## Source stages, from the handler success (AspisGenesisStages29, Write29, Sites29)

The converse of round 28's forward construction. `handler_decompose29` (Stages29:111) splits the emitted `process_pair_forest_deposit_with_runtime_v1` success on the ten-account slice into load, selection, plan, preparation and write results. `plan_count29` shows the plan count is ten (the exact-count check). `select_ten29` (:42): a selection that returns count ten is `FreshGenesis` at start three, and its preparation is `ProgramOwnedZeroed` when the page's owner field is the pool (`plan_fresh_zeroed29`, :26). `prepare_zeroed_inv29` (:92): the zeroed preparation returns page index two and no created length. `write_genesis_inv29` (Write29:20): from write success, the prefix computation, both length reads, both fit guards (0 ≤ 768, 768 − 0 = payload length, 768 ≤ lane length; 0 ≤ 128, 128 − 0 = prefix length, 128 ≤ page length) and both primitive write successes. `stages29` (Sites29:61) combines them from `Antecedent29`. `plan_identity29` and `plan_facts29` (:114, :126) reduce the ten-account plan to round 14's eight-account view (`plan_reduce28`) and reuse `identity_token16` and `identity_vault16`. `shape29` (Shape29:28) applies the source-supplied occurrence to the derived `SourceSites26` and obtains the tree: with the zeroed preparation the prefix shape is empty and the chain is trivial, so the root is the Token call followed by the lane write and the page-prefix write.

## Clauses, in the requested order (all from the same antecedent)

| Clause | Result | Theorem |
|---|---|---|
| depth = 1 | proved | `depth29` (Clauses29:30) |
| vault PDA derivation | proved | `vault29` (:61) |
| TransferChecked10 and its fields (program id, source, mint, vault, authority, amount) | proved | `transferChecked29` (:68), from `shared29` (:40) |
| SourceSites26 | proved | `source_sites29` (:82) |
| scopedReceipts16 | proved | `receipts29` (:91); `receipts_at29` (Statement29:58) at any source tuple, by uniqueness (`source_sites_unique28`) |
| RootSuccess | proved | `rootSuccess29` (Physical29:29) |
| Endpoints4 | proved | `endpoints29` (:38) |
| Frames4 | proved, takes `CpiFrames26 root` (the METAS-form clause at the Token call) | `frames29` (Frames29:40) |
| Nested4 | proved | `nested29` (Physical29:52) |
| TokenEffects4 | proved | `tokenEffects29` (:83) |
| Scope4 | proved | `scope29` (:66) |
| whole conclusion | proved | `deposit_layer1_29` (Statement29:99) |

`Frames4` is the clause that was false from the bare antecedent in the existing-page case (round 16). Here the lane write [0,768) and the page-prefix write [0,128) need their numeric guards. They are derived: the emitted fit checks give start, size and `stop ≤ length read at the helper`; `entry_length29` (Sites29:44) links that read to the entry state through the adopted entry-data and carried-borrow rows; `CpiFrames26` at the one Token call keeps the lane and page unchanged because they are not among the four instruction metas (`transfer_metas29`, Frames29:24, and key distinctness); the first write's own frame (an `AccountWriteBoundary` consequence under its derived guards) carries the page length to the second. No `WritePhysicalAdmission` premise is added.

## Non-vacuity and Layer 2

`genesis_witness29` (Witness29:53) has the hypotheses of round 28's `genesis_whole_and_consistent28` and concludes, under the same carried, clone and `Obs28` implication, `HandlerSuccess28`, `Antecedent29` and `CpiFrames26` for the same tuple. It is a satisfier of the antecedent relative to the adopted rows and observation list; it is not a model of the opaque externals. `deposit_layer2_plug29` (Witness29:29) composes `deposit_layer1_29` with `layer2_of_local26`: for a committed single-root transaction whose root is such an execution, with the existing transaction premises (`PoolCalls11 pool root = 1`, preprocessing, threading, receipt assembly), `PhysicalTransaction` and `SolvencyConclusion4` hold for the vault `(a 6).key`.

## Hypotheses

See PREMISES.md. Added this round: `PageProgramOwned29` (a restriction of the statement, derivable from the page owner field and `EntryOwner`). Dropped relative to `Statement26`: `SystemBodies26`. Retained: every adopted row of round 28 for the antecedent, and `CpiFrames26`. No axiom, no `sorry`, no `native_decide`; the printed axioms are `propext`, `Classical.choice`, `Quot.sound` and the same 55 pinned emitted external declarations as round 28 (AXIOMS.md).

## What this round does not establish

`Statement26 .genesis` itself: its system-owned-page case (one to three System calls) needs candidate row S, which is with the owner, and the frame at a System call. `Statement26 .rollover` is untouched. The result is conditional on the adopted rows and on the source-supplied occurrence in the antecedent; the witness shows that antecedent is satisfiable relative to round 28's observation list, not that a deployed execution exists. No suspension is lifted (P1-ACC, STATE-RAW, VAULT-CONFIG, the corrected failed-transaction relation and the other execution kinds are out of scope). The earlier statements `Statement16` and `Statement17` are unchanged.

## Validation

Merged `origin/future-version` (up to date). Source revision at compile time: the worktree head recorded in COMPILES.json; the nine new modules were uncommitted, each with its source hash there. Environment: X21, pin 25693841f3e, the lane overlay first, then the read-only POOL-HASH, rekey, vault, vcons and sraw overlays and reference roots (ordered list in LEAN-PATH.txt, SHA256 `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`, the same list as round 28). Nine modules, each with one accepted exit-0 attempt against the final objects of its imports (the last five were recompiled after `#print axioms` lines were added to `AspisGenesisClauses29`). Each compile used the capped slot: MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, one job at a time, Lean with one worker and a 7000 MiB limit. Peak RSS at most 4,805,264 KiB (cgroup peak at most 460,062,720 bytes), swap 0, wall time at most 2.83 s. No memory kill, no raised limit. Superseded attempts, all focused corrections of a source error or an intermediate version, or recompiles after the `#print axioms` lines were added: Stages29 01 to 05, Write29 01 and 02, Sites29 01, Clauses29 01, Physical29 01, Frames29 01, Statement29 01 and 02, Witness29 01 and 02. Reused unchanged: all round 28, 27, 26, 16, 17, 14, 13 and POOL-HASH objects. No byte list, tree or hash was evaluated; no package-wide build, manifest replay or adversarial suite was run.

## Handoff

Established: every clause of the conclusion of `Statement26 .genesis` for the program-owned zeroed preparation, from the same antecedent (`deposit_layer1_29`), with the Token-call frame as the only addition to the antecedent beyond the page-owner restriction; a Layer 2 plug whose Layer 1 input is proved; the round 28 tuple satisfies the restricted antecedent. Remaining blocker: the system-owned-page genesis preparation and the rollover mode (candidate row S, the System-call frame, the rollover lane at the carry index and the 256-root page image).

landing check exits 0.

Status: target not yet established.
