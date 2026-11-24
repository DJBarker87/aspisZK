# RR-SALT round 26 — stage-list inventory

Proved: a generic inventory for a finite list of stages, and its application to the round 25 stage save constructor. Open: connecting that list to `chainS` and campaign invocations, `saved_exactR3`, replay consistency, oracle-answer equality, the terminal-arm satisfier and bound, `RR_end_R3`, and the size table. These are model results, not a source refinement. The real program and any bit figure are out of scope.

Obligation note: this advances RR obligation 15 by classifying saves in arbitrary lists of the real-shaped model's stages; it does not discharge obligations 13, 14 or 15.

`AspisRRSalt26Inventory.lean:10`, `stage_inventory`, has the full statement:

```lean
{Stage Event Witness : Type} (stages : List Stage)
(events : Stage → List Event) (property : Stage → Event → Witness → Prop)
(classify : ∀ s e, e ∈ events s → ∃ w, property s e w)
(e : Event) (member : e ∈ stages.flatMap events) :
∃ s, s ∈ stages ∧ ∃ w, property s e w
```

The hypotheses classify the chosen stage lists and select an event from their concatenation. This theorem does not identify an execution's stages.

`AspisRRSalt26Stage.lean:24`, `stage_list_exact`, has the full statement:

```lean
(D : R3Data) (tape : RTape) (h : History) (m : Nat)
(stages : List Stage) (t : Tree) (l : Leaf) (v : State) (p q : Bool)
(o : State × List Bytes)
(mem : SEvent.commit t l v p q o ∈ stages.flatMap (saves D tape h m)) :
∃ s ∈ stages, ∃ u < 262144,
  l = stageLeaf D tape h m s.y s.challenge s.root s.log u ∧
  t = famT (s.y.s % 3) ∧ l.address = addrC D tape h m s.y s.challenge u
```

The only proposition hypothesis selects a commit from the specified stage lists. No hypothesis constrains adversary queries or submissions. The theorem identifies the stage and address but does not show that an arbitrary campaign save occurs in such a list or that the captured log recovers the oracle answer. The direct execution bridge remains the next step; it must avoid unfolding the height-18 tree. A separate label proof attempt encountered deep recursion and is not claimed.

Focused X20 compile results and axiom audits are recorded in `RR-SALT-ROUND26-RECEIPTS.json`; existing dependency objects were reused. The landing check exits 0.

Status: target not yet established.
