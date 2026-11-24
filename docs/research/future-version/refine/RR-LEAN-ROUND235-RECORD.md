Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

## Round 235

Item 1 is partial. `AspisRR.Round235.call_simulator_class` (`lean/refine/AspisRR235CallClass.lean:17`) is a model helper classifying a read inside the simulator part of a particular call block. It connects the call's actual joint log to the leaf, node, challenge or chain alternatives. It does not establish prefix-local honest/forged binding. Its full statement is:

```lean
theorem call_simulator_class (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (pre post : List KBlk) (S CL : List (Bytes × State))
    (w : Invocation SRun) (good : GoodK tape D H (pre ++ KBlk.call S CL w :: post) 0)
    (i : Nat) (a : Bytes) (u : State)
    (hlo : plenK pre + S.length ≤ i)
    (hhi : i < plenK pre + S.length + CL.length)
    (hl : ((pre ++ KBlk.call S CL w :: post).flatMap KBlk.log)[i]? = some (a,u)) :
    LeafShape a ∨ NodeAddr ((pre ++ KBlk.call S CL w :: post).flatMap KBlk.log) a ∨
      ChalShape a ∨ ∃ k', k' ≤ 71 ∧ Round77.ChainAt Round155.fixedPublic
        ((pre ++ KBlk.call S CL w :: post).flatMap KBlk.log)
        (Round163Core.indexedValue (saltsN tape w.history) (baseN (pre.filter KBlk.isCall).length) H 18 0)
        Round87.payload k' i u
```

The parameters describe an arbitrary good block sequence and an indexed entry in its call-log segment. `GoodK` records the existing execution structure; the index bounds and entry equality select that segment and its read. These are structural premises of this helper, not restrictions on adversary submissions or queries. No earlier premise or theorem changed. The helper is a model theorem, not a source refinement or a campaign probability bound.

Stopped in item 1 after classifying the owning call's simulator read. The remaining step is to apply this classification to the prefix owner, rule out the non-chain alternatives using decodability, and compare the chain to the accepted forged row while preserving the prefix-local collision and domain events. Item 2, the five-case first-read argument, was not attempted because item 1 remains open. `ProverFirstPaid`, FreshKS for `genNK`, and the sep campaign bound remain open. No counterexample is claimed.

Focused X20 compile and axiom audit: `RR-LEAN-ROUND235-RECEIPTS.json`; ordered search path: `RR-LEAN-ROUND235-LEAN-PATH.txt`. Earlier imports are reused. Attempt a1 failed to start the compiler; attempts a2 and a3 failed elaboration; a4 exits 0. Raised limits: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
