# Round 34 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit.

## Hypotheses of `deposit_layer1_34` (`Statement34`, AspisRolloverOwnedStatement34.lean)

`Antecedent34`; `CpiFrames26 root`.

| Premise | Class |
|---|---|
| `Antecedent26 .rollover` conjuncts (`Fixed10`, `EntryData`, `EntryLamports`, `EntryOwner`, `PoolBorrowCarried`, `poolAccountInfoClone`, key separation, non-native vault, `ReadMetadata10`, stack heights, `AllCallsSucceeded`, `pool ≠ token`, System and Token identifiers) | adopted rows, runtime rows, SDK constants, domain conditions |
| `ModeEntry26 pool system .rollover` | guard on the entry image (pure branch condition; the handler equation also implies it) |
| `AtSuccessfulSites26 .rollover` | source-supplied occurrence of this execution's successful snapshots (the Token call rows `copyTwoDataAt`, `amountEffectAt`, the two write sites). With the zeroed preparation `PrefixShape26` is `sys = []`, which is what the emitted code does (no System call; record, item 1) |
| handler equation `process_pair_forest_deposit_with_runtime_v1 ... = .ok (.Ok (), runtimeOut)` | the success of the emitted entry code on the supplied tuple |
| `PageProgramOwned34` | restriction of the statement: the entry owner of the next page (index 3) is the pool (the program-owned zeroed preparation) |
| `CpiFrames26 root` | adopted RuntimeCpi METAS-form unpassed-account clause at the one Token call |

Not taken (all present in `Statement33`): `poolSystemTokenDistinct`, candidate row S (`SystemBodies26`), `systemMetas33`, `HelperLink31`, `LastSystemCopyRow33`, `pool ≠ system`, `PageSystemOwned30`, `ReadBack30`, `SysMetas30`.

## Hypotheses of `rollover_owned_witness34` (AspisRolloverOwnedWhole34.lean)

| Hypothesis | Class |
|---|---|
| `fixed : Fixed10`, `keyReturnTotality` (`PubkeyBytesTotality14`), `chunks` (`poolChunksM31_12`), `separation` (`poolAccountsAt30`, the eleven-info occurrence of owner decision item 13) | adopted rows |
| `PoolBorrowCarried cells`, `poolAccountInfoClone` (premises of the final implication) | adopted rows |
| `programsDifferent : pool ≠ token`, `distinct` (eleven distinct keys), `tokenKey`, `systemKey`, `nonzeroKeys`, `nonzeroBindings` | domain conditions and key choices of the tuple (real deployment keys supplied as hypotheses) |
| `Obs34` (premise of the final implication): load, selection (including the borrow and dereference of the next page), plan, settlement, preparation (the borrow, dereference and balance of the next page, and the Rent exemption check at that balance), the two write observations, the per-account length, emptiness and balance tables, stack heights, System and native-loader identifiers | observations: results of the calls the execution makes, at their own arguments (the tuple). No statement about any other argument of any opaque function |

The next page of the tuple is owned by the pool (`Accounts34`), is writable, not a signer, not executable, and its cell image is 8256 zero bytes (`EntryImages34`); this is built into the tuple, not assumed. The fields `lam`, `required` and `ix` of `Ctx30`, which describe a System call, are set to constants and are not used by `OwnedRoot34`.

Removed against `rollover_joint_witness33`: `poolNotSystem`, `systemTokenRow`, `builderRow`, `boundRow`, `existRow`, `zeroLamports`, `builderEq`, `metas`, and every System-call observation (`ObsCreate30`). Added: the exemption observation of the next page's own balance, and the borrow of the next page (three call sites, one observation).
