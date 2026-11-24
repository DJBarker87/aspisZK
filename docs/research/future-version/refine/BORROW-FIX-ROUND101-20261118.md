# BORROW-FIX round 101

Status: target not yet established.

The committed checkpoint endpoint and item-31 witness remain open. No new theorem or compile is claimed. The branch was merged with `origin/future-version` before inspection; it was already up to date.

The requested inference from the listed transaction facts to the written checkpoint images is false for the present interfaces. As recorded in [round 100](BORROW-FIX-ROUND100-20261118.md), a successful Pool root can have an atom body and a tentative state with different checkpoint bytes. The one-root transaction can satisfy `committed`, `rootEnumeration`, `soleRoot`, `threading`, `receiptAssembly` and `onlyPool` while committing that state. This is a counterexample to the inference from those interfaces, not to the real checkpoint execution.

The deposit template confirms the missing step: [deposit_layer2_plug17m](../lean/refine/AspisWithdrawLayer2Plug18.lean#L82) consumes `Statement17m`; [deposit_layer1_17m](../lean/refine/AspisDepositLayer1Statement17m.lean#L34) proves that statement using the invocation antecedent and `TokenFrame17m`, supplying `LocalPhysical10` before transaction assembly. A checkpoint analogue must establish the actual ordered write occurrences and preservation of their effects at the root endpoint. The adopted [write boundary](../lean/refine/contracts/AccountWriteBoundary_poolWriteData.lean#L16) specifies each supplied occurrence, but does not identify occurrences in an `Execution21` body. [checkpoint_two_writes98](../lean/refine/AspisCheckpointPhysical98.lean#L11) establishes the images on the constructed two-write state, not on an arbitrary root post-state. Its [receipt](BORROW-FIX-ROUND98-20261118-evidence/COMPILES.json) is reused.

[checkpoint_run_observations91](../lean/refine/AspisCheckpointRunObservations91.lean#L17) gives the first-checkpoint handler result conditional on its account, domain, codec, PDA, rent, allocation, array and write observations. It does not connect the successful function evaluation to a physical execution tree. Item 32 adopts runtime-call row R; item 33 adopts the `Array::each_ref` and `Array::map` rows. Those adoptions alone have not been shown to supply the missing ordered direct-write trace. No new hypothesis is introduced and no observation consistency is claimed.

## Item 31 scope

Item 31 remains suspended. A compiled witness linking the committed checkpoint images to a separate withdrawal invocation and the two-transaction history has not been established. The withdrawal observations, `Transactions13` link, transaction classes, and application of [sequence_solvency58](../lean/refine/AspisCheckpointClass58.lean#L130) remain uninstantiated. Existing results are conditional source helpers and model results, not a composed source-to-model refinement.

## Validation and next step

No Lean source was changed and no compile was launched; unchanged compiles were not repeated. The next deliverable is a justified checkpoint source-to-execution trace interface proving the ordered writes and the root post-state frame, followed by the committed endpoint and separate withdrawal composition. The source revision inspected was `bc97e572118d55aca271a71ca3364ea944d6a622`.
