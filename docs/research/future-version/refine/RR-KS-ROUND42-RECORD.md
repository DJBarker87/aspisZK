# RR-KS round 42: verifier well-formedness gate

Proved that a `Done` result passes the emitted well-formedness gate on the selected index slice. Open: deriving ordered indices from that gate, the cross-level caller invariants, value-level merged-level refinement, deployed-verifier separation, cut-recovery construction, word alignment, failure-or-collision transport, and the campaign figure. This advances the D4 campaign theorem obligation. The real program and any bit figure are out of scope.

The target is the item-29 pin of record: source `3f7ef8d44b9`, on-chain emission `caeba5ecb92`, X20-packaged at `14bd4af052e`; devnet run 7b passed. The call-graph check `c00a8de6d66` is lexical, not a Lean proof. Measured P is 1520 for transfer and 1524 for withdrawal.

`AspisRR.RoundKS42.done_passes_well_formed`, `AspisRRKS42Gate.lean:8`, is a local source-helper theorem, not a source-to-model refinement. Its full statement is:

```lean
theorem done_passes_well_formed {H : Type} (d : aspis_core.digest.Digest32 H) (hash : H)
    (root : Array U8 32#usize) (idx : Array U32 22#usize)
    (val : Array (Array U8 32#usize) 22#usize) (n : Usize) (slot : Slice U8)
    (b : Bool) (offset : Usize) (idx' : Array U32 22#usize)
    (val' : Array (Array U8 32#usize) 22#usize)
    (done : aspis_r1_cost_probe.multiproof.verify_counting_merged d hash root idx val n slot =
      .ok (aspis_r1_cost_probe.multiproof.Counted.Done b offset, idx', val')) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U32)) idx { «end» := n } = .ok s ∧
      aspis_r1_cost_probe.multiproof.well_formed_merged s = .ok true
```

The only hypothesis is the execution-result equation `done`; it includes `Done false` and does not constrain adversary submissions or queries. The theorem extracts a successful slice operation and a successful gate result; it does not characterize the slice or establish ordering. It reuses round 41's count bounds and the item-29 X20 objects. The compile and axiom audit are recorded in `RR-KS-ROUND42-RECEIPTS.json` and its path list. landing check exits 0.

Round 160's fixed-address salt pre-sampling law does not alone supply the adaptive salted-leaf label transport: the later leaf addresses depend on salt answers. Round 165 removes the stored arm from the rebuilt terminal-only endpoint; its remaining adaptive transport and the nodeC connections are not proved here.

Stopped in item 1 at the initial gate: the ordering characterization and preservation across levels remain next, followed by the value-level refinement and separation. Item 2's cut construction and terminal arm are not established here; round 40's terminal authentication still assumes a separately recorded comparison path. Item 3 was not reached.

Status: target not yet established.
