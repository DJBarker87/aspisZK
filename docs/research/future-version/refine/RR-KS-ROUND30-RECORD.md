# RR-KS round 30: item-29 dispatch, partial

Proved: the item-29 on-chain emission's node constants and merged-level dispatch. Open: the five loop-body call sites, their slice widths, the runtime trace, nodeC cut recovery, the transport and campaign figure. This local source-helper result advances the D4 campaign theorem obligation; it is not the on-chain call-site refinement or a soundness theorem. The real program and any bit figure are out of scope.

The emission is caeba5ecb92, from source 3f7ef8d44b9, with X20 packaging 14bd4af052e and devnet run 7b passed. The measured public lengths are 1520 and 1524. The byte-level nodeC separation and the runtime value reading are reused from rounds 9 and 24; their attachment to the loop's call sites remains open.

`AspisRR.RoundKS30.node_constants` (`AspisRRKS30Dispatch.lean:8`) has the full statement:

```lean
aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG = 18#u8 ∧
aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP = 255#u8
```

`AspisRR.RoundKS30.merged_level_dispatch` (`AspisRRKS30Dispatch.lean:13`) has the full statement:

```lean
∀ {H : Type} (d : aspis_core.digest.Digest32 H) (hash : H)
  (idx : Array Std.U32 22#usize)
  (cur nxt : Array (Array Std.U8 32#usize) 22#usize)
  (n : Std.Usize) (slot : Slice Std.U8) (pos : Std.Usize),
  aspis_r1_cost_probe.multiproof.merged_level d hash idx cur nxt n slot pos =
    (do
      let index ← if n > 0#usize then Array.index_usize idx 0#usize else Result.ok 0#u32
      aspis_r1_cost_probe.multiproof.merged_level_loop d hash idx cur nxt n slot pos
        (Array.make 1#usize [18#u8]) (Array.make 1#usize [255#u8])
        0#usize 0#usize index)
```

Both results are unconditional, for arbitrary arguments. The dispatch does not identify the inputs consumed inside the loop, nor prove a query trace. The next step is to prove all five body branches pass the four slices in order, including the exact width of a successful sibling slice, then connect the loop and its Solana digest to the oracle trace. No adversary restriction has been added. The requested terminal recovery, failure-or-collision transport, and campaign figure have not been attempted.

The focused compile and axiom audit are recorded in `RR-KS-ROUND30-RECEIPTS.json`; unchanged dependency objects were reused. landing check exits 0.

Status: target not yet established.
