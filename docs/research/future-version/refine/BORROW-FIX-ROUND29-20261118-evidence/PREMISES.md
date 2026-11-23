# Round 29 premises

Every hypothesis of `deposit_layer1_29` (`Statement29`, AspisGenesisStatement29.lean) with its class. No hypothesis carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit.

## Hypotheses of Statement29

`Antecedent29` is `Antecedent26 .genesis` (22 conjuncts, unchanged) plus one conjunct; the second premise is `CpiFrames26 root`.

| Premise | Class |
|---|---|
| `Fixed10` (eleven rows) | adopted, unchanged |
| `entryIx.data.slice = data`, `pool ≠ token`, `system_program.id = system`, the ten keys pairwise distinct, `depth = top`, `top = 1`, the legacy Token id equation | domain and argument-determined facts of this execution, as in `Antecedent26` |
| `ModeEntry26` (lane owner and index 0; `PageFresh26`) | entry-image guard, as in `Antecedent26`; not used by any clause proof |
| `NonNative3 token (root.pre vault)` | SPL-LEGACY-EXEC21 domain, as in `Antecedent26` |
| `PoolBorrowCarried`, `poolAccountInfoClone`, `ReadMetadata10` | adopted S2 rows, as in `Antecedent26` |
| `EntryData`, `EntryLamports`, `EntryOwner` | adopted runtime rows (owner decision 7, item 3.2), as in `Antecedent26` |
| `AtSuccessfulSites26` | source-supplied occurrence, as in `Antecedent26`: the shape of the tree for the successful source snapshots, with the copy-two and amount-effect rows and the two `WriteAt10` occurrences |
| `ReachedInvocation`, `stackHeightAt`, `AllCallsSucceeded` | runtime rows, as in `Antecedent26` |
| handler equation | the emitted `process_pair_forest_deposit_with_runtime_v1` on the ten-account slice returns `Ok ()` |
| **added:** `PageProgramOwned29` | the page's owner in the entry state is the pool. With `pool ≠ system` it selects the zeroed disjunct of `PageFresh26` (`zeroed_page29`); it makes the preparation `ProgramOwnedZeroed` (`select_ten29`) and so excludes every System call |
| `CpiFrames26 root` | the adopted RuntimeCpi METAS-form unpassed-account clause (`unpassedAccountsAt18`) at the one Token call, as in `Statement26` |

## Not hypotheses of Statement29

* `SystemBodies26 system root` (candidate row S): not taken; no System call occurs in this mode. It is still a hypothesis of `Statement26`.
* `pool ≠ system`: no clause uses it. Round 28's satisfier needed it to drive the constructive selection; here it appears only in `zeroed_page29`, where it turns `PageProgramOwned29` into the zeroed-page disjunct.
* Owner decision items 12 and 13 (key bytes, account separation): used only by the round 28 witness, not by the clause proofs. The clause proofs use key distinctness from the antecedent (`Distinct28` is definitionally the antecedent clause).
* No `WritePhysicalAdmission` premise: the write guards are derived (see the record).

## Witness (genesis_witness29)

Same hypotheses as round 28's `genesis_whole_and_consistent28` (see round 28 PREMISES.md); its conclusion now reads `Antecedent29` and `CpiFrames26`, so the hypotheses of `Statement29` are satisfiable relative to the round 28 rows and observation list `Obs28`. It is a joint satisfier of the antecedent, not a model of the opaque externals.
