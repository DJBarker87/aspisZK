# BORROW-FIX round 99

Status: target not yet established.

No new theorem is claimed. The requested two-transaction witness is not established. The source-shaped first-checkpoint run remains `checkpoint_run_observations91` ([statement](../lean/refine/AspisCheckpointRunObservations91.lean#L17)); its result gives planned encodings and a successful handler return conditional on the two write observations. Its return does not contain a physical transaction post-state. The two invocation witnesses must remain separate, as directed in the rounds 96–97 review.

The existing `checkpoint_two_writes98` ([statement](../lean/refine/AspisCheckpointPhysical98.lean#L11), [receipt](BORROW-FIX-ROUND98-20261118-evidence/COMPILES.json)) establishes the two images for a post-state explicitly constructed by applying the write interpretation twice. Its hypotheses include successful writes, full lengths, distinct keys and the adopted write row. That row ([definition](../lean/refine/contracts/AccountWriteBoundary_poolWriteData.lean#L16)) specifies the effect of a supplied occurrence on a supplied state; it does not identify the constructed state with a transaction endpoint. The round 91 handler result and the row do not alone supply the ordered physical occurrence trace, exclude intervening effects, or identify the committed endpoint. The copy-one row ([definition](../lean/refine/contracts/RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne.lean#L24)) relates a successful invocation copy to its invocation post-state; that is not itself an identification of the two direct writes with the checkpoint transaction endpoint.

`Transactions13` ([definition](../lean/refine/AspisVaultTransactionSequence13.lean#L33)) threads supplied transaction endpoints; it does not construct their source execution. `sequence_solvency58` ([statement](../lean/refine/AspisCheckpointClass58.lean#L130)) additionally requires a threaded history and transaction-class evidence. Neither has been instantiated here for the checkpoint and withdrawal. The ordered execution model and its separate source-realisation obligation are visible in [AspisTransactionRealisation21.lean](../lean/refine/AspisTransactionRealisation21.lean#L10). The existing `RuntimeFaithful31` proposal describes a selected terminal instruction, is marked unadopted, and is not a checkpoint endpoint theorem. Item 32 adopts the runtime-call row and item 33 adopts the array rows; neither is used here as a substitute for a proved checkpoint endpoint link.

The incomplete premise audit retains the prior domain, account, PDA, rent, allocation, codec, array and write observations, along with the physical trace and transaction-class obligations. No joint satisfier or cross-transaction observation consistency is claimed. The next concrete obligation is to connect the actual checkpoint invocation's ordered write occurrences and any intervening effects to its committed physical endpoint using applicable adopted runtime and copy rows, then establish the withdrawal's separately scoped observations at the threaded state and apply the two-transaction solvency theorem. An endpoint equality assumed as a premise would not discharge that obligation.

## Item 31 scope

Item 31 remains suspended. No compiled witness connects the actual checkpoint post-state to the withdrawal pre-state and then to the two-transaction history. The existing results are conditional source helpers and model results, not a composed source-to-model refinement or solvency witness.

## Validation

No Lean file was changed and no compile was launched. The round 91 and 98 theorems and their existing receipts were reused; no unchanged compile was repeated.
