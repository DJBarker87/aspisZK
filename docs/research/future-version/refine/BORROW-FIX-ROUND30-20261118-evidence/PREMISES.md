# Round 30 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit.

## Hypotheses of `deposit_layer1_30` (`Statement30`)

`Antecedent30` = `Antecedent26 .rollover` (22 conjuncts, unchanged) plus four named conjuncts; further hypotheses `CpiFrames26 root`, `SystemBodies26 system root`, `poolSystemTokenDistinct`.

| Premise | Class |
|---|---|
| `Fixed10`, `PoolBorrowCarried`, `poolAccountInfoClone`, `ReadMetadata10`, `EntryData`, `EntryLamports`, `EntryOwner`, SPL-LEGACY copy-two and amount-effect rows inside `AtSuccessfulSites26`, `ReachedInvocation`, `stackHeightAt`, `AllCallsSucceeded` | adopted rows / runtime rows, as in `Antecedent26` |
| `AtSuccessfulSites26`, handler equation, `ModeEntry26`, `NonNative3`, key distinctness, depth equations | source-supplied occurrence and argument-determined facts, as in `Antecedent26` |
| `CpiFrames26 root` | adopted RuntimeCpi METAS-form unpassed-account clause at the System call and the Token call |
| `poolSystemTokenDistinct` | adopted SdkConstant row |
| **`SystemBodies26 system root` (row S)** | **candidate, not adopted** (owner decision pending) |
| **added `pool ≠ system`** | domain condition (round 28 satisfier already needed it) |
| **added `PageSystemOwned30`** | restriction of the statement: the next page's entry owner is System; selects the create-or-allocate preparation |
| **added `ReadBack30`** | **candidate, not adopted**: the copy returned by `create_or_allocate_pda_copy_v1` at the actual source values (selection, lane key slice, page number, bump) is the post-state, at the new page, of the last System call. Occurrence form of the adopted copy row (`copyOneStateAt`) lifted over the helper; the lift is a source obligation |
| **added `SysMetas30`** | **candidate, not adopted**: every meta of every System child addresses the payer or the new page (builder metas of the unseeded System builders; the adopted builder row bounds only writable metas) |

## Why the three added candidates are needed (finding)

* Frames4 at the page write needs `96 ≤ length` of the page state before the write. After a System call nothing in `Antecedent26` links the physical post-state to the helper's copy (the copy row is stated only for the Token call), so the guard of `WriteAt10` is not derivable: a tree with a shorter created page and a vault-changing `w2` satisfies `Antecedent26`, `CpiFrames26` and row S but violates `Frames4`. (Argued from the definitions; no counterexample was compiled.) `ReadBack30` closes it.
* Row S as stated (`AtomsFrame26`) speaks of keys outside `ix.accounts`; excluding the vault needs the metas bound, `SysMetas30`.

## Witness (`rollover_whole_and_consistent30`)

Hypotheses: `Fixed10`, `poolChunksM31_12` (item 11), `PubkeyBytesTotality14` (item 12), the item 13 occurrence form for eleven infos (new contract file `contracts/EntryAccountSeparation_poolAccountsAt30.lean`), `poolSystemTokenDistinct`, `poolCreateAccount` (adopted builder row: program id), domain conditions (`pool ≠ token`, `pool ≠ system`, eleven distinct keys, role keys at indices 8 and 10, nonzero keys and bindings, `lamports` of the next page is 0), the named `SystemMetas30` on the builder's instruction (candidate, not adopted), and the observation list `Obs30` with `PoolBorrowCarried`, `poolAccountInfoClone` as antecedents. `ObsConsistent30` is the finite functionality check (four FIND and six CREATE address entries, borrow, metadata, write, clone, constant, Rent and System-call tables).
