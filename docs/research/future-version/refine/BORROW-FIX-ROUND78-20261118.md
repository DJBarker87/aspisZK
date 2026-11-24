# BORROW-FIX round 78 — checkpoint gates and writes

Status: target not yet established. This is partial work on the one requested deliverable. No successful checkpoint handler or composed withdrawal witness is established.

## Established local source helpers

[`checkpoint_alias_free78`](../lean/refine/AspisCheckpointAlias78.lean:10) proves the emitted alias gate for the twelve-account table's master, eight lanes, and checkpoint. It assumes injectivity of the twelve supplied keys and the SdkTypeModels key equality and byte contracts; these are the same table and row hypotheses used by `checkpoint_table_unique74`. It does not prove the remaining planner operations succeed.

[`checkpoint_zeroed78`](../lean/refine/AspisCheckpointZeroed78.lean:12) proves the reuse branch's zeroed-account validation and length result for a 192-byte all-zero image. Its hypotheses are `Fixed10` (the adopted SDK/core contracts), owner equality, writable and non-executable flags, successful borrow and read of that zero image, and lamports and rent-exemption observations. The zero scan is discharged by `page_zero3`. This result does not construct a physical account or establish the observations are jointly inhabited.

[`checkpoint_writes78`](../lean/refine/AspisCheckpointWrites78.lean:8) unfolds the emitted write function, proves both range checks using the 192-byte checkpoint and 384-byte master lengths, and composes the two primitive write observations. Its hypotheses are a successful master borrow and read of a 384-byte image and successful primitive writes of the two supplied images. It does not prove the primitive writes' physical effects or their observation consistency with a later read.

All three are local emitted-source helpers, not a successful handler, a source-to-model refinement, or a security theorem. Their complete statements and hypotheses are in [STATEMENTS.md](BORROW-FIX-ROUND78-20261118-evidence/STATEMENTS.md).

## Evidence and trust boundary

[Compile receipts](BORROW-FIX-ROUND78-20261118-evidence/COMPILES.json) and [ordered search path](BORROW-FIX-ROUND78-20261118-evidence/LEAN-PATH.txt) record the source-matching X21 attempts at pin `25693841f3e`. Each attempt used a separate eight-GiB, zero-swap scope. The final three compiles exit 0; failed elaborations remain in the receipt ledger and their `sorryAx` outputs are not proof evidence. The revision is the source base; new source bytes are identified by their hashes. Earlier dependencies were reused. No unchanged failed compile was repeated, and no limits were raised.

The accepted outputs contain the standard logical axioms and emitted externals. Pubkey and its operations are SdkTypeModels; Rc, Ref, RefCell, borrow, dereference and lamports are S2TrustedSdkBorrow; the write is the checked-write row; Rent and `is_exempt` are the Rent row; slice-array comparisons are CoreArraySliceOps; option/result operations are CoreOptionResultCombinators; chunks and iterator operations are CoreSliceIteratorModel; account-meta constructors are SdkInstructionBuilders. The inherited `Fixed10` closure accounts for externals not reached by the selected zeroed branch. The detailed external-site and trust-row maps are in [round 12](BORROW-FIX-ROUND12-20261118-evidence/EXTERNAL-SITES.md) and [round 28](BORROW-FIX-ROUND28-20261118-evidence/AXIOMS.md). Owner item 32 adopts row R and item 33 adopts the array rows; neither is used to derive a physical call-tree claim here.

## Item 31 scope and stopping point

Item 0(a) remains open beyond the alias gate: the pure positive plan, address/fresh-PDA selection and encodings have not been joined to the master and lane results. Items 0(b) and 0(c) are established under the explicit observations above, on the program-owned reuse branch. Item 1, `checkpoint_run_success77`, was not reached. In particular, `checkpoint_run_stored60` is not used to manufacture a successful run. Item 2 was not reached: `joint_load64` still requires that run and its stated observations and validity premises, and the later withdrawal stages have not been composed over the same table. Item 31 remains suspended. No counterexample is claimed.

The next deliverable is positive planning on the same table, including the pure plan and encoders, followed by the handler join and only then the item-31 withdrawal composition. No background job remains.

landing check exits 0.

Status: target not yet established.
