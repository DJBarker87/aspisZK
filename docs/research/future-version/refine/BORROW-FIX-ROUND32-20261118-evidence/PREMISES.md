# Round 32 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit.

## Hypotheses of `deposit_layer1_32` (`Statement32`)

`poolSystemTokenDistinct`; `SystemBuilderBound32`; `Antecedent31` (= `Antecedent26 .rollover` plus `pool ≠ system`, `PageSystemOwned30`, `HelperLink31`, `LastSystemCopyRow31`); `CpiFrames26 root`; `SystemBodies26 system root`.

| Premise | Class | Change against round 31 |
|---|---|---|
| `Antecedent26 .rollover` conjuncts | adopted rows, runtime rows, source-supplied occurrence and argument-determined facts | none |
| `CpiFrames26 root`, `poolSystemTokenDistinct`, `LastSystemCopyRow31` | adopted rows / instance of the adopted copy-out row | none |
| `HelperLink31` | source-supplied occurrence fact: the System-call member of the class of `AtSuccessfulSites26` (join statement identification 4(c)); not computable from the emission (opaque externals, no call trace) | reclassified, text unchanged |
| `SystemBuilderBound32` | metas projection (no meta outside payer and target) of the adopted `SdkInstructionBuilders` row wording ("stated instruction bytes and metas"); no existing contract file states it | replaces `SystemBuilderAccounts31`; existence conjuncts dropped |
| `SystemBodies26 system root` (row S) | candidate, not adopted | unchanged |
| `pool ≠ system`, `PageSystemOwned30` | domain condition; restriction of the statement | unchanged |

## Additional hypotheses of `rollover_joint_witness32` (witness only)

| Hypothesis | Reason |
|---|---|
| `SystemBuilderAccounts31` | the stronger builder statement; the witness side (`sys_frame30`) needs the existence conjuncts; gives `SystemBuilderBound32` |
| `builderEq` | the observed `create_account` equation, the same as the builder conjunct of `ObsCreate30`, needed before the observation list is introduced |
| `OkOnlyAt32 ix (SysSlice30 a) (SignerSeeds30 seeds) 1` | interpretation I_e of the opaque `invoke_signed_copy_v1`: `Ok` only at the call the execution made; gives `LastSystemCopyRow31` on the tuple |
| the round 30 list (`Fixed10`, `PubkeyBytesTotality14`, `poolSystemTokenDistinct`, `poolCreateAccount`, key and separation conditions, `poolChunksM31_12`, `PoolBorrowCarried`, `poolAccountInfoClone`, `Obs30`) | as in round 30 |
