# Round 26 premises

Every hypothesis of Statement26 (both modes) and of the Layer 2 plugs, with its class. No hypothesis carries a conclusion of the statement. No new axiom, no `sorry`, no `native_decide`.

## Statement26 m (AspisDepositLayer1Statement26.lean:156), antecedent

| Premise | Class |
|---|---|
| `Fixed10` (eleven rows) | adopted, unchanged |
| `entryIx.data.slice = data`, `pool ≠ token`, `solana_sdk_ids.system_program.id = .ok system` | stated domain conditions and one SDK constant |
| distinct keys over the layout's account indices (`i, j < count`) | stated domain condition (the emitted `require_unique_accounts` enforces it; round 23's item-13 encoding supplies per-handle distinctness in the witness) |
| `ModeEntry26` | pure branch guard on the entry image (replaces `(a 2).owner = pool` and `SamePageEntry10`, which cannot hold for a system-owned genesis page) |
| `NonNative3 token (root.pre vault)` | as round 10 |
| `PoolBorrowCarried cells`, `poolAccountInfoClone`, `EntryData`, `EntryLamports`, `EntryOwner`, `ReadMetadata10` | adopted entry, borrow, copy rows, over the ten- or eleven-account entry slice |
| `AtSuccessfulSites26` | source-supplied occurrence, guarded by the successful source snapshots, as round 10; its System-call shape (`PrefixShape26`) names emitted builders through `systemCall5` |
| `LEGACY_SPL_TOKEN_PROGRAM_ID`, `ReachedInvocation`, `stackHeightAt`, `TRANSACTION_LEVEL_STACK_HEIGHT`, `depth = top = 1`, `AllCallsSucceeded`, handler equation | as round 10 |
| `CpiFrames26 root` | ADOPTED RuntimeCpi METAS-form unpassed-account clause (`unpassedAccountsAt18`), taken once per direct CPI child of the entry body: the Token call and each System call |
| `SystemBodies26 system root` | **CANDIDATE row S, not adopted.** Plain wording: "A call to the System program changes only the accounts named in that call, and the program makes no further calls." Compiled evidence that it is needed: `metas_clause_not_frames26` |

## Layer 2 plugs (AspisDepositLayer2Plug26.lean)

`deposit_layer2_plug26 m` takes `Statement26 m` as a hypothesis (the target, not proved), the Statement26 antecedent and frames, and the round-11 transaction facts: `system ≠ token`, `preprocess13`, committed, root enumeration, sole root, `Thread21`, receipt assembly, one Pool invocation in the full tree. `onlyPool` is carried for parity with round 11 and is not used by the tail.

## Not assumed

No write-admission premise (to be derived, as in round 17m). No joint satisfier. No claim that the handler succeeds for any execution.
