Consumer: Layer 2, through `deposit_layer2_plug11` for the deposit as before; for the rollover mode with the System-created next page the tail is `layer2_of_local26` through the new `deposit_layer2_plug32` (AspisRolloverStatement32.lean), whose Layer 1 input is the proved `deposit_layer1_32`.

Answer (3): **`SystemBuilderAccounts31` is not derivable from the existing `SdkInstructionBuilders` contract files, but only half of it is used by Layer 1, and that half is the metas projection of the adopted row's own wording. `HelperLink31` cannot be computed from the emitted code; it is the System-call member of the occurrence class that `AtSuccessfulSites26` already instantiates for the Token call (join statement identification 4(c)).** `deposit_layer1_32` proves every clause of the conclusion of `Statement26 .rollover` (System-created page) from `SystemBuilderBound32` (no meta outside the payer and the target; the existence conjuncts are dropped), `Antecedent31`, `CpiFrames26`, candidate row S and the adopted `poolSystemTokenDistinct`. One tuple, the round 30 witness trace, satisfies the whole conjunction `HandlerSuccess30 ∧ Antecedent31 ∧ CpiFrames26 ∧ SystemBodies26 ∧ SystemBuilderBound32` together with `ObsConsistent30` (`rollover_joint_witness32`, AspisRolloverJointWitness32.lean), with `HelperLink31` computed from the observations and `LastSystemCopyRow31` derived from the observed call plus the interpretation hypothesis `OkOnlyAt32`.

# Round 32 -- the two round 31 facts checked against the adopted rows; the joint witness

21 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND32-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND32-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND32-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND32-20261118-evidence/AXIOMS.md).

## Item 1: `SystemBuilderAccounts31` against the existing contracts

Read: every file `contracts/SdkInstructionBuilders_*.lean` (thirteen), the census rows of the seven System builders (JOIN-STATEMENT-CENSUS, class "SdkInstructionBuilders", wording of the adopted row: "produce the stated instruction bytes and metas, or abort on allocation failure"), and the join statement line 110.

| Contract file | What it states about the four unseeded builders |
|---|---|
| `poolCreateAccount`, `poolAllocate`, `poolAssign`, `poolTransfer` | on success the instruction's `program_id` is the System program id; nothing about the account list |
| `unseededWritable6` (create_account, allocate, assign), `transferWritable` | on success every WRITABLE meta is the payer or the target (target only for allocate, assign) |
| `poolAccountMeta` | the `AccountMeta::new` / `new_readonly` constructors set `is_writable` true / false; no builder output |
| the `*WithSeed*` files | the seeded builders; not used by the helper |

Result. **No existing contract file states the account list of any of the four builders.** The missing clauses are, for each of `create_account` (payer, target), `transfer` (payer, target), `allocate` (target), `assign` (target):

* (a) the bound: every meta of the instruction addresses the payer or the target (target only for allocate, assign), read-only metas included;
* (b) existence: the payer and the target do appear among the metas.

Compiled: `contracts_leave_existence_open32` (an instruction with no metas at all satisfies the program-id consequent and the writable-set consequent and violates (b)) and `contracts_leave_bound_open32` (round 31's `adopted_rows_leave_metas_open31`: one extra read-only meta violates (a)). What the existing files do give, compiled: `helper_writable32` (from `unseededWritable6` and `transferWritable`, every writable meta of every instruction the helper builds is the payer or the new page).

Which half Layer 1 needs. `sysmetas_of31` uses only (a); (b) is used by `sys_frame30` on the witness side only. `SystemBuilderBound32` is (a); `bound_of_accounts32 : SystemBuilderAccounts31 → SystemBuilderBound32`; `antecedent30_of32` is `antecedent30_of31` with the bound in place of the full row. This is a genuine weakening of the premise of round 31 (existence conjuncts removed), not a rename.

Class. The adopted row's wording covers "metas". The pinned crate source (solana-system-interface 1.0.0, `src/instruction.rs`: `create_account` lines 414-415, `assign` 622, `transfer` 817-818, `allocate` 1014) builds exactly `new(from,true), new(to,true)`; `new(pubkey,true)`; `new(from,true), new(to,false)`; `new(pubkey,true)`. That is a source reading, not a Lean proof. The gap is a missing contract-file projection of an adopted row (a file such as `contracts/SdkInstructionBuilders_unseededMetas32.lean`, not created this round), not a new row; whether (a) is accepted as an instance of the adopted row is the lead's classification. Not derivable by any other route: the four builders are opaque externals of the emission.

Option not taken: restating candidate row S and the chain frame in the writable form (the adopted `readonlyAccountsAt18`, "no writable meta permits a physical change") would let `helper_writable32` replace (a). It changes the wording of candidate row S and redoes `chain_frame30`, `atoms_frames30` and the Frames4 assembly; it is listed for the lead's decision.

## Item 2: `HelperLink31`

`HelperLink31` says the entry body's System calls, in order, are the instructions `create_or_allocate_pda_copy_v1` builds. The tree `Execution21` of the entry body is a physical-execution object; the emitted helper reaches the runtime only through opaque externals (`invoke_signed_copy_v1`, the builders) that have no call trace in the emission. `helper_shape31` computes everything the emitted code determines (the instruction list as a function of the rent value, the two amounts and the arguments, and the final call). The identification of the tree's calls with that list is not computable from any emitted definition: it is the statement that the calls the emitted function makes under I_e are e's calls, in e's order, i.e. identification 4(c) of the join statement, in the same class as the Token site inside `AtSuccessfulSites26` (the call carries `plan.instruction`). It therefore is not a new candidate row; it should be stated as the System-call member of that occurrence class.

Compiled: `helperInstrs_unique32` (`HelperInstrs31` determines the list, so the `∀ is` in `HelperLink31` is one equation of lists and cannot contradict itself); `helper_link_witness31` (round 31: it holds on the witness trace, from the observations; used in item 3).

## Item 3

`deposit_layer1_32 : Statement32` (AspisRolloverStatement32.lean): the conclusion of `Statement31` (every clause of the conclusion of `Statement26 .rollover`, System-created page) from `poolSystemTokenDistinct`, `SystemBuilderBound32`, `Antecedent31`, `CpiFrames26 root` and `SystemBodies26 system root`; it applies `deposit_layer1_30` to `antecedent30_of32`. `deposit_layer2_plug32` consumes it. Premises of `deposit_layer1_32` by class:

* adopted rows and instances: `Fixed10`, the borrow, clone, entry data, lamports, owner and metadata rows, the copy-two and amount instances of the Token site, `CpiFrames26`, `poolSystemTokenDistinct`, `LastSystemCopyRow31` (instance of the adopted copy-out row);
* source-supplied occurrence facts: `AtSuccessfulSites26`, handler equation, mode entry, key distinctness, depth equations, and `HelperLink31` (item 2: identification 4(c));
* the metas projection of the adopted builder row: `SystemBuilderBound32` (item 1; contract file not yet written);
* candidate: row S (`SystemBodies26`), with the owner;
* domain and restriction: `pool ≠ system`, `PageSystemOwned30`.

`rollover_joint_witness32` (AspisRolloverJointWitness32.lean) is the one-tuple witness: on the round 30 witness trace, with the real flow data of `rollover_whole_and_consistent30` (lane at index 255, 256-root page, one `create_account` call), `HandlerSuccess30`, `Antecedent31` (in particular `HelperLink31`, proved by `helper_link_witness31` from the observations, and `LastSystemCopyRow31`), `CpiFrames26 root`, `SystemBodies26 system root` and `SystemBuilderBound32` hold on the same `root`, with `ObsConsistent30`. `LastSystemCopyRow31` is derived (`last_copy_row_of_env32`, AspisRolloverJoint32.lean) from the observed `invoke_signed_copy_v1` result plus `OkOnlyAt32`, the statement that the opaque external returns `Ok` only at the call the execution made (join statement 4(a), the interpretation I_e given by e's actual environment). Hypotheses of the witness theorem, beyond the round 30 list: `SystemBuilderAccounts31` (the stronger form; its existence half is needed by the witness side), the observed builder equation `builderEq` (the same equation as the builder conjunct of `ObsCreate30`), and `OkOnlyAt32` (a statement about I_e, satisfiable by the interpretation that returns an error at every other argument; not a row). `SystemBuilderBound32` is obtained from the first by `bound_of_accounts32`. The witness is relative to the observation list `Obs30` and these hypotheses; it is not a model of the opaque externals.

## What this round does not establish

Adoption of `SystemBuilderBound32` as an instance of the adopted builder row, and of `HelperLink31` as the 4(c) member for the System calls (both are the lead's classification); candidate row S; the program-owned zeroed rollover preparation; transactions with several roots; other execution kinds; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; the corrected failed-transaction relation. No suspension is lifted.

## Validation

Merged `origin/future-version` (already up to date). Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (ordered list in LEAN-PATH.txt, SHA256 `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`, the list of round 31). Four new Lean modules, each compiled once in its final form against the objects of its final dependencies; every final attempt exit 0, capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, one job at a time, Lean with one worker and 7000 MiB). Peak RSS at most 4,792,080 KiB, cgroup peak at most 437,387,264 bytes, swap 0, wall time at most 1.98 s. No memory kill, no raised limit. One unchanged recompile of AspisRolloverBuilders32 (attempt 02, exit 0) was made by mistake; the receipt cited is attempt 01. Reused unchanged: all round 13 to 31 objects. No byte list, tree or hash was evaluated; no package-wide build or adversarial suite was run.

## Handoff

Established: the item 1 gap compiled and the half Layer 1 needs isolated (`SystemBuilderBound32`, `bound_of_accounts32`, `antecedent30_of32`, `helper_writable32`, `contracts_leave_existence_open32`); `helperInstrs_unique32`; `deposit_layer1_32` and `deposit_layer2_plug32`; the one-tuple joint witness `rollover_joint_witness32` with `last_copy_row_of_env32`. Added hypotheses: `OkOnlyAt32` (witness only). Removed as premise: the existence conjuncts of `SystemBuilderAccounts31`. Remaining: the lead's classification of `SystemBuilderBound32` and `HelperLink31`; adoption decision on row S; the program-owned rollover preparation.

landing check exits 0.

Status: target not yet established.
