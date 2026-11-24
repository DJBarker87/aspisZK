# RR-SALT round 23: provenance inventory finding

Proved that the value-level call chain returns an empty private event list, and that an invocation with an empty private event list has no `LeafRead`. The genR3 saved-leaf and hidden-label inventory, adaptive stopped-cache transport, terminal numerical bound, RR_end_R3 and size table remain open. These model results advance RR obligation 15; they do not establish source refinement or the endpoint.

`AspisRR.RoundSalt23.chain_private_events` (lean/refine/AspisRRSalt23Inventory.lean:15):

```lean
theorem chain_private_events (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) : ∀ (k : Nat) (y : Yc),
    (eval K (chainProg D.tag TT3 (midC D h.replies.length)
      (addrC D tape h h.replies.length) updC (finC D tape x h) k y)).2.privateRun.events = []
```

This is a model theorem, with no proposition hypotheses. The chain and finalizer are the components used in `callCodeR3`. Its result records no private events even though the chain performs oracle reads. This theorem does not characterize the entire campaign's invocation list or prove a probability bound.

`AspisRR.RoundSalt23.no_leaf_read_of_empty_events` (lean/refine/AspisRRSalt23LeafRead.lean:11):

```lean
theorem no_leaf_read_of_empty_events (z : Round56.Observation) (v : Invocation SRun)
    (event : Nat) (tree : Tree) (leaf : Leaf)
    (empty : v.call.privateRun.events = []) : ¬ Round56.LeafRead z v event tree leaf
```

This model theorem assumes only the displayed equality, an execution-provenance condition. It imposes no restriction on adversarial inputs or queries. `LeafRead` requires a private commit event; hence the chain result identifies a gap between genR3's actual tree reads and the provenance consumed by the existing hidden-label inventory. The missing attachment is not established by pre-sampling derivation addresses alone. These results do not prove that the requested bound is false, and they do not construct the requested counterexample.

Stopped within item (1): connect the invocation list and provide provenance for the actual tree reads without changing an earlier theorem or constraining the adversary. The requested inventory and salt law are not delivered. Items (2) and (3) depend on that attachment and remain open. The terminal inclusion from round 20 is reused, not a numerical terminal bound. No size table is claimed.

The two clean focused compiles, source revisions, hashes, resource figures, axioms and ordered search path are in `RR-SALT-ROUND23-RECEIPTS.json`; unchanged dependency objects were reused. Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
