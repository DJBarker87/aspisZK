# Round 58 premises

Classes: ADOPTED (an owner-adopted row or contract, unchanged), DOMAIN (a fact about program identifiers, keys or the account set of the execution), SOURCE (success of an emitted function), OCCURRENCE (a link between the run's CPI log and the physical call tree),
EMITTED-CHECK (an equation the emitted code itself compares), NEW-LOCAL (a hypothesis introduced by this round, with its justification). No hypothesis carries the vault frame, the log property or the class membership it is used to derive.

## `checkpoint_step58` and `TxClass58.checkpoint` (AspisCheckpointClass58.lean)
* `initialOwner : initial.copied_owner = token` (from `Initial11`, as in every class of `TxClass51`): the vault was Token-owned initially.
* `poolToken : pool ≠ token` (DOMAIN).
* `isPool : ix.program_id = pool` (DOMAIN): the root call is a Pool call.
* `fo : ForeignOnly43 pool token body` (NEW-LOCAL, derived in `tx_class58_checkpoint` from the log, row S and the builder rows): no call to the Pool or the Token program below the root.
* `ab : AllCallsSucceeded root` (ADOPTED: the error-abort row, owner item 9).
* `tr : Raw6 writes exec root` (ADOPTED form: the complete-trace relation, as for the class `foreign`; instantiated separately).
* `rules : ForeignRules44 token ix.program_id body` (ADOPTED: the owner-only data frame `RUNTIME_CUSTODY21.rawForeignWrite16` and the RuntimeOwnerChange8 projection at every atom, with the program of the enclosing call; the row has no exclusion of the Pool: its condition is `current ≠ token`).
* `inv : Inv44 initial key root.pre`; the transaction-level fields of `TxClass58.checkpoint` (`committed`, `rootEnumeration`, `threading`, `receiptAssembly`, `preprocess` = the adopted `preprocess13`, `systemDifferent`, `aborts`, `roots`) are those of the class `foreign` of `TxClass51`, unchanged.
No statement about which accounts the Pool instruction names is used. In particular "the vault is not among the twelve accounts" is not a premise and is not claimed.

## `class_facts58`, `physical_seq58`, `sequence_solvency58`
Those of `class_facts51`, `physical_seq51`, `sequence_solvency51` (init `Initial11`, `before key = initial`, the thread, and the list of classes), with `TxClass58` in place of `TxClass51`.

## `sys58_*`, `checkpoint_log_system58` (AspisCheckpointLog58.lean)
* `h`: the emitted function (or its plain run) returned `.ok (answer, out)` (SOURCE); `hi : SysLog58 runtime` for the inner lemmas. Nothing is assumed about the runtime `inst`, the accounts, the data or the rent.

## `sys4_program58`
* The four adopted SdkInstructionBuilders rows `poolCreateAccount`, `poolTransfer`, `poolAllocate`, `poolAssign` (ADOPTED).

## `foreignOnly_of_log58`, `tx_class58_checkpoint` (AspisCheckpointWitness58.lean)
* the four builder rows (ADOPTED); `systemId : system_program.id = ok system` (DOMAIN: the System program identifier); `poolNotSystem`, `systemDifferent`, `poolToken` (DOMAIN: the three program identifiers differ).
* `run : process_pair_forest_checkpoint_with_runtime_v1 inst pool accounts data rent r = ok (answer, out)` (SOURCE): the emitted instruction succeeded. NOT shown satisfiable by any concrete input in this round (see the record).
* `occurrence : ∀ log, logged run = ok (answer,(out,log)) → LogCalls58 log body` (OCCURRENCE; NEW-LOCAL): every direct CPI of the root's body is the instruction of a record of the run's log. This is one direction of the proposed, not adopted `RuntimeCpi.children28` row, restricted to one function; equality of the two lists is not needed. It is the only premise connecting the source run to the physical tree.
* `rowS : SysBodies26 system body` (ADOPTED: row S, owner decision of 23 November 2026, "System call bodies"): a System call changes only the accounts it names and makes no further calls. Used for exactly one purpose: no call below a System call, so `ForeignOnly43` holds for its body.
* `succeeded : AllCallsSucceeded body` (ADOPTED, as above).
* `writes`, `exec`, `trace`, `rules` (ADOPTED forms, as above). `fp`, `prior`, `nonce`, `nonceSystem` (DOMAIN: the fee payer, its prior balance, the optional durable-nonce account, System-owned in the entry state; as in `preprocess42`).

## `checkpoint_class_satisfier58` (AspisCheckpointSatisfier58.lean)
* The three program identifiers distinct, `systemId`, one account `k1` that is not Token-owned in `s` (DOMAIN). Nothing else; the vault `key` is arbitrary.

## `leaf_to_global58` (AspisLeafToGlobal58.lean)
* Those of `leaf_membership56` (canonical `leaf`, `frontier`, `empty`; the successful emitted append at index 1) (DOMAIN, SOURCE), plus `hG : Global57 r G` and `hlane : r lane = next.root` (NEW-LOCAL). Neither is derived from a checkpoint run in this round.
