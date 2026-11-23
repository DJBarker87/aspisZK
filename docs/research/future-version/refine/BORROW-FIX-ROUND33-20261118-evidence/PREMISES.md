# Round 33 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit.

## Hypotheses of `deposit_layer1_33` (`Statement33`, AspisRolloverStatement33.lean)

`poolSystemTokenDistinct`; `AspisContracts.SdkInstructionBuilders.systemMetas33`; `Antecedent33`; `CpiFrames26 root`; `SystemBodies26 system root`.

| Premise | Class | Change against round 32 |
|---|---|---|
| `Antecedent26 .rollover` conjuncts | adopted rows, runtime rows, source-supplied occurrence and argument-determined facts | none |
| `CpiFrames26 root`, `poolSystemTokenDistinct` | adopted rows | none |
| `systemMetas33` | projection of the adopted `SdkInstructionBuilders` row (every meta of a successful result of `create_account`, `transfer`, `allocate`, `assign` addresses the payer or the target); source lines quoted in the contract file | `SystemBuilderBound32` is now the contract (`systemBuilderBound_of_contract33`, `contract_of_systemBuilderBound33`); the file exists |
| `HelperLink31` | source-supplied occurrence fact, join statement identification 4(c) | none |
| `LastSystemCopyRow33` | instance of the adopted copy-out row `copyOneStateAt` at the last System call, at that call's own seeds and index | replaces `LastSystemCopyRow31` (seeds and index over all values); `row33_of_row31` shows the new row follows from the old one |
| `SystemBodies26 system root` (row S) | candidate, not adopted | unchanged |
| `pool ≠ system`, `PageSystemOwned30` | domain condition; restriction of the statement | unchanged |

## Hypotheses of `rollover_joint_witness33` (AspisRolloverJointWitness33.lean)

| Hypothesis | Class |
|---|---|
| `fixed : Fixed10`, `keyReturnTotality`, `chunks` (`poolChunksM31_12`), `systemTokenRow`, `builderRow` (`poolCreateAccount`), `separation` (`poolAccountsAt30`), `PoolBorrowCarried`, `poolAccountInfoClone` | adopted rows |
| `boundRow : systemMetas33` | projection of the adopted builder row |
| `existRow : systemMetasExist33` | projection of the adopted builder row (the payer and the target occur among the metas); used on the witness side only, to give the System call of the tree metas covering the payer and the page; no Layer 1 theorem uses it |
| `programsDifferent : pool ≠ token`, `poolNotSystem`, `distinct`, `tokenKey`, `systemKey`, `nonzeroKeys`, `nonzeroBindings`, `zeroLamports` | domain conditions and key choices of the tuple |
| `builderEq` (the `create_account` call returns `ix`) and `Obs30` | observations: the results of the calls the execution makes, at their own arguments (the tuple). No statement about any other argument of any opaque function |

Removed against round 32: `OkOnlyAt32` and `SystemBuilderAccounts31` (replaced by `boundRow` and `existRow`).
