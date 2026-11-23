# Round 41 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit.
Classes as in round 40: ADOPTED row, PROJECTION of an adopted row, CANDIDATE (not adopted), OCCURRENCE,
DOMAIN, DERIVED.

## `Tx41` constructors (AspisAllKinds41.lean)

Each constructor takes the execution data of its kind and exactly the hypotheses of that kind's plug.

| Kind (constructor) | Plug it feeds | Kind-specific premises | Shared (`TxFacts41`) | Vault key |
|---|---|---|---|---|
| `existingSamePage` | `deposit_layer2_plug17m` with `deposit_layer1_17m` | `Antecedent16` (a : Fin 8), `TokenFrame17m root` | yes | `(a 6).key` |
| `genesisProgramOwned` | `deposit_layer2_plug29` | `Antecedent29`, `CpiFrames26 root` | yes | `(a 6).key` |
| `rolloverProgramOwned` | `deposit_layer2_plug34` | `Antecedent34`, `CpiFrames26 root` | yes | `(a 7).key` |
| `genesisSystemCreated` | `deposit_layer2_plug40_genesis` | `AdoptedRows41`, `Antecedent40` (genesis), `CpiFrames26 root`, `SystemBodies26 system root` (row S) | yes | `(a 6).key` |
| `rolloverSystemCreated` | `deposit_layer2_plug40_rollover` | `AdoptedRows41`, `Antecedent40` (rollover), `CpiFrames26 root`, `SystemBodies26 system root` (row S) | yes | `(a 7).key` |
| `withdrawal` | `withdraw_layer2_with_debit25` | `poolThenSomeUsize24` (row E), `WithdrawAntecedent18` (a : Fin 17) | yes | `(a 12).key` |

Row S appears only in the two System-created constructors. Row E appears only in `withdrawal`.

## `AdoptedRows41` (two fields, both ADOPTED/PROJECTION)

| Field | Class |
|---|---|
| `poolSystemTokenDistinct` | ADOPTED |
| `systemMetas33` | PROJECTION of the adopted `SdkInstructionBuilders` row |

The other adopted rows are conjuncts of the antecedents:

| Antecedent | Adopted rows and other conjuncts it contains |
|---|---|
| `Antecedent16` | `Fixed10` (= `poolPubkeyEq`, `poolPubkeyBytes`, `poolAccountMeta`, `poolSliceArrayEq`, `poolSliceArrayNe`, `poolIsOkAnd`, `poolResultOk`, `poolDeposit10`, `poolAsRef10`, `poolFind10`, `poolChunks10`); `EntryData`, `EntryLamports`, `EntryOwner`, `PoolBorrowCarried`, `poolAccountInfoClone`; DOMAIN (`pool ≠ token`, injective keys, lane and page owner, `SamePageEntry10`, `NonNative3`); OCCURRENCE (`AtSuccessfulSites10`, `ReachedInvocation`, stack height, `AllCallsSucceeded`, the handler success equation) |
| `Antecedent26 .genesis/.rollover` (inside `Antecedent29`, `Antecedent34`, both `Antecedent40`) | the same adopted rows with `Fixed10`; `ModeEntry26`; `AtSuccessfulSites26`; system program id equation; the same OCCURRENCE clauses |
| `Antecedent29`, `Antecedent34` | `Antecedent26` and `PageProgramOwned29`/`34` (DOMAIN) |
| `Antecedent40` (both) | `Antecedent26`, `pool ≠ system`, `PageSystemOwned` (DOMAIN), `HelperLink40` (CANDIDATE, identification 4(c)), `LastSystemCopyRow40` (PROJECTION of the adopted copy-out row) |
| `WithdrawAntecedent18` | `Fixed10`; DOMAIN (data tag, key separation, owners, `SamePageEntry10`, zeroed marker, `NonNative3`); `EntryData`, `EntryLamports`, `EntryOwner`, `PoolBorrowCarried`, `poolAccountInfoClone`; OCCURRENCE (`AtSuccessfulSites18`, `ReachedInvocation`, stack height, `AllCallsSucceeded`, the terminal handler success equation) |

## `TxFacts41` (eight fields, the same for every kind)

`system ≠ token`; `preprocess13 system t.1`; `t.1.committed = true`; `t.1.instructions = t.2.map Prod.fst`;
`t.2.map Prod.fst = [root]`; `Thread21 ...`; `rss = t.2.map (fun r => scopedReceipts16 token [] r.1)`;
`PoolCalls11 pool root = 1`. In the plugs these are the premises after the Layer 1 antecedent. The counter is
`BorrowFix11.PoolCalls11`; for the four fresh-page kinds the plugs state `BorrowFix16Plug.PoolCalls11`, which
`poolCalls_eq41` proves equal on every tree.

## Before and after, per kind

Before: six separate plug theorems, each with its own premise list. After: the same premise list per kind,
regrouped as constructor fields. Nothing is removed and nothing is added; no quantifier, carrier, failure event
or conclusion changes, except that the withdrawal's third conjunct (a positive debit) is projected away.
