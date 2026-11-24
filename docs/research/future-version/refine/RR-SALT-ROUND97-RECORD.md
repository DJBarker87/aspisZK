# RR-SALT round 97: saved stage origin and label consistency

Proved: every saved leaf in the installed nodeC campaign belongs to an actual completed stage and its label equals the executing oracle's answer at its address. This includes every completed oracle in round 96's pre-sampling law. Open: the bounded coordinate and derivation-address inventory, visibility attachment, stored-arm routing, joint satisfier, terminal mass bounds, END endpoint and size table. These are model theorems, not source refinement. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statements

All statements are in `AspisRRSalt97Saved.lean`. Quantified objects are arbitrary. Membership and save hypotheses select the stated build or actual event; they do not restrict adversary submissions or queries. There are no cryptographic assumptions or external contracts.

`build_leaf_origin` (line 17), a model helper:

```lean
(node : NodeAddress) (leaf : Nat → Leaf) (K : Bytes → State)
(height start off j : Nat) (l : Leaf)
(mem : (j,l) ∈ (RoundSalt47.build node leaf K height start off).leaves) :
∃ i, l = leaf i
```

It identifies an input leaf but does not bound its index.

`saved_stage_origin` (line 33), a model theorem:

```lean
{n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
(dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
(hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
(saved : Round49.Saved v.call.privateRun t l) :
∃ (pre post : List (List SEvent)) (y : Yc) (mid : State)
  (id : CommitmentId) (r : State) (i : Nat),
  RoundSalt82.visitStages D tape K v = pre ++
    completed nodeC (famT (stageFamily y)) id
      (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18 :: post ∧
  l = stageLeaf D tape v.history v.history.replies.length y mid id r K i
```

This identifies the actual stage in the installed visit. It does not yet identify a bounded index or show that its salt derivation address was read.

`saved_label_eq` (line 51), a model theorem:

```lean
{n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
(dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
(hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
(saved : Round49.Saved v.call.privateRun t l) : l.label = K l.address
```

`campaign_saved_label` (line 60), a model theorem:

```lean
{n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
(dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (t : Tree) (l : Leaf)
(saved : Round67.HonestSave (run K (genI nodeC D tape C dec)).2.2.2 t l) :
l.label = K l.address
```

The latter applies to the whole installed observation and arbitrary complete oracle, including the completions in round 96. It is label consistency, not the fresh-salt inventory or a hidden-label independence result.

## Ten-item status

1–3. Done at the model whole-visit consumer level in round 94.
4. Partial: installed events, replay and visit consumer are established; downstream attachment remains.
5. Done at public replay level in round 74.
6. Partial: exact pre-sampling, actual-stage origin and saved-label consistency are established; bounded coordinates, fresh-salt inventory, visibility and installed-table score remain open.
7. Open: joint terminal satisfier.
8. Partial: nodeC terminal hidden-label inclusion is established; stored-arm routing and mass bounds remain.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 compile and axiom audit are in RR-SALT-ROUND97-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped at the label-consistency component of item 6. Next prove the bounded stage index and its derivation-address read on the installed trace, attach visibility, and address the stored arm before constructing the joint satisfier. No terminal mass bound or numerical table is claimed. Status: target not yet established.
