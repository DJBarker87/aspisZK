# Round 59 premises

Classes: ADOPTED (an owner-adopted row or contract, unchanged), DOMAIN (a fact about program identifiers, keys or the account set of the execution), SOURCE (success of an emitted function), IDENTIFICATION (the shape of the physical root's direct children stated for the successful source run, the class of `AtSuccessfulSites26`; not derived from the observation hypotheses),
DRAFT-ROW (a contract text drafted this round for a row that exists in the trust map, taken only as a hypothesis, not adopted), EMITTED-CHECK (an equation the emitted code itself compares). No hypothesis carries the vault frame, the stored value or the class membership it is used to derive.

## `tx_class59_checkpoint`, `foreignOnly_of_sysChildren59` (AspisCheckpointSites59.lean)
* `run : process_pair_forest_checkpoint_with_runtime_v1 inst pool accounts data rent r = ok (answer, out)` (SOURCE). Not shown satisfiable by any concrete input in this round.
* `sites : AtSitesCk59 ... root` (IDENTIFICATION; replaces the round 58 premise `occurrence`): conditional on that run, the root is a Pool call whose body is at most three successful System calls followed by a remainder with no CPI. This is the class of `AtSuccessfulSites26` (AspisDepositLayer1Statement26.lean:64, with `PrefixShape26`), which the round 32 review accepted as identification 4(c) of the join statement. It does not mention the run's log. It is NOT obtained from the observation hypotheses of rounds 23 and 53; `occurrence_not_forced59` compiles why those cannot supply it.
* `rowS : SysBodies26 system body` and `succeeded : AllCallsSucceeded body` (ADOPTED: row S, owner decision of 23 November 2026, and the error-abort row). `systemId`, `poolNotSystem`, `systemDifferent`, `poolToken` (DOMAIN). `writes`, `exec`, `trace`, `rules` (ADOPTED forms, as in round 58). `fp`, `prior`, `nonce`, `nonceSystem` (DOMAIN, as in `preprocess42`).
* Removed relative to round 58: the four builder rows, `occurrence`, the log.

## `global_root_of_ok59` (AspisGlobalOk59.lean)
* `h : pool_v1_pair_forest_global_root_v1 roots = ok g` (SOURCE). No canonicality premise.

## `plan_stage59`, `checkpoint_run_plan59`, `plan_value59`, `lane_seq_val59`
* `h`: the emitted function returned `.ok (.Ok ..)` (SOURCE). Nothing else; every external call appears as the value it returned.

## `plan_stage_rows59`, `checkpoint_stored59`
* `eachRef : arrayEachRef59` (DRAFT-ROW; contracts/CoreArraySliceOps_arrayEachRef59.lean). The Pool trust map lists `core::array::{[T; N]}::each_ref` under the adopted row CoreArraySliceOps ("members incl. new: array each_ref"); no Lean contract existed. Text: "Taking a reference to every element of an array returns, without failing, the references to those elements in the same order."
* `mapRow : arrayMapPool59` (DRAFT-ROW; contracts/CoreArraySliceOps_arrayMapPool59.lean): the text of the adopted `arrayMap` stated for the Pool's own constant `AspisX2.core.array.Array.map`.

## `same_account59`
* `find : poolFind10` and `asRef : poolAsRef10` (ADOPTED), `hmb` (SOURCE observation: the master key's bytes), `haddr` (SOURCE: the emitted address function returned `(addr, bump)`). Success of `find_program_address` at these seeds is not given by the row (the search can fail); it is the observation `haddr`.

## `fresh_key59`, `checkpoint_run_stored59`
* `eqRow : poolPubkeyEq` (ADOPTED), the two draft rows above, and the run (SOURCE).

## `master_checkpointed_not_M12`, `checkpoint_value56_unreachable59`, `checkpoint_value56_sequence59`
* Hypotheses are the facts they conclude from: `has_checkpoint = true`; the lane's `next_leaf_index = 2` with the stored lane sequences equal to the lanes' indices; a stored sequence 0. No row.
