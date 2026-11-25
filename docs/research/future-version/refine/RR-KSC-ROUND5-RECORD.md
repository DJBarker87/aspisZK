No new event or undischarged protocol premise; capMax and verifierCharge40 are unchanged. Proved single_pass_final at NodeDec and iv0. The final campaign specialisations are next; implementation refinement remains open.

# RR-KSC round 5: final campaign

Obligation: advances the D4 campaign theorem for the verifier decision at the item-29 node format. This is a model theorem, not a statement about the real program. No accepted honest run at this format is exhibited.

Read the round-3 and existing round-4 records first. Closed round 4 with the outstanding receipts and moved its unfinished erased-row attempt outside the Lean module set. Its middle-row work was superseded by the other lanes. Fetched origin and merged origin/aspis/rr-ksh-20261125 and origin/aspis/rr-ksp-20261125 with merge commits; origin/future-version was already included. The independent R1 theorem at 8c5ac132f5b is merged, while the final proof uses the full forty-row theorem from rr-ksh.

RoundKS23.node is the same node used by NodeDec, wordsFromRun and decision separatedNode. The shared decoder interface is used without any name, type or argument-order repair. There is no event change from the corrected round-3 interface.

## z1

AspisRRKSC5Final.lean:20, namespace AspisRR.RoundKSC5:

```lean
abbrev iv0 : State := SelectedTranscriptParams.params.iv

theorem single_pass_final : SinglePassDecAt NodeDec iv0 :=
  AspisRR.RoundKS117.single_pass_NodeDec iv0 AspisRR.RoundKSH6.decodes_rows_all_iv0
```

This discharges the sole protocol premise of the round-3 canonical campaign endpoints. It has no theorem hypothesis. All acceptance, read-budget and existing event-exclusion conditions in the row-decoding interface are handled by the imported decoding proof and the existing single-pass assembly, not added as top-level premises. The SinglePassDecAt proposition retains its universally quantified decoder, prover, oracle and per-run read budget.

## Validation and scope

RR-KSC-ROUND5-RECEIPTS.json records focused compile evidence in this lane's overlay, with the unchanged 8 GiB cap and zero swap. Cached dependency objects are reused by reference. No unchanged successful compile or full manifest replay is repeated. Every new top theorem has a #print axioms query. Attempt rr-ksc-r5-single-20261125-1 compiled AspisRRKSC5Final with exit 0, wall 0:01.90, peak RSS 4,427,572 KiB and swap 0. Its audit is `'AspisRR.RoundKSC5.single_pass_final' depends on axioms: [propext, Classical.choice, Quot.sound]`.

RR-KSC-ROUND5-IMPORTS.tsv lists every source module under lean/refine in the transitive import closure of AspisRRKSC5Final, including the root, with its source branch and SHA256. Branch labels identify the originating lane when the exact source is present there, otherwise the baseline or merged source branch containing it. This is the source inventory for the lead's merged rebuild; focused compilation against caches is not that rebuild.

The model is associated with item-29 source c88da9f6fbd, emission 6e52deafce8 and lexical call-graph evidence c00a8de6d66, inspected with git show. Its binary node input is 0x12 || left || 0xFF || right, 66 bytes. Measured P is 1520 for transfer and 1524 for withdrawal. The lexical check is not a Lean proof; this emission is not a pin of record. Fixtures, devnet deployment and the deployed-verifier refinement remain outside this result. The real program and any bit figure are out of scope.

The landing check exits 0. Status: target not yet established.
