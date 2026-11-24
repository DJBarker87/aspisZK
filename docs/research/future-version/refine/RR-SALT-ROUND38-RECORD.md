# RR-SALT round 38: leaf validity precondition, partial

Proved: consumer leaf validity entails the required instance, root and position metadata; an arbitrary leaf emitted by the generalized height-zero tree need not satisfy it. Open: the full child-reference validity and default consumer transport, genR3I and campaign replay, the joint terminal satisfier, terminal mass bound, RR_end_R3 and size table. Out of scope: the real program and any bit figure.

Obligation note: these model helpers advance obligation 15's model transport, needed for obligation 13's composition. Neither obligation is closed.

`AspisRRSalt38LeafValidity.lean:13`, `leaf_valid_metadata`, states:

```lean
(x : Public) (h : History) (r : SRun)
(id : CommitmentId) (t : Tree) (root : State) (i j : Nat) (l : Leaf)
(valid : (TreeBuild.leaf j l).valid x h r id t root i) :
l.instanceId = id ∧ l.root = root ∧ l.position = i
```

The hypothesis is the consumer validity predicate being analyzed, not an assumption used to establish that predicate. This is a local model consequence, not a refinement.

`AspisRRSalt38LeafValidity.lean:21`, `arbitrary_leaf_not_valid`, states:

```lean
(x : Public) (h : History) (r : SRun)
(id : CommitmentId) (t : Tree) (root : State) (j : Nat) (base : Leaf) :
¬ (TreeBuild.leaf j { base with position := 1 }).valid x h r id t root 0
```

`AspisRRSalt38LeafValidity.lean:29`, `arbitrary_leaf_emitted`, states:

```lean
(tag : Fin 256) (family : Tree) (id : CommitmentId)
(base : Leaf) (K : Bytes → State) (off : Nat) :
treeEvents tag family id (fun _ => { base with position := 1 }) K 0 0 off =
  [.leaf family { base with position := 1 }
    (K ({ base with position := 1 } : Leaf).address) false false
    (K ({ base with position := 1 } : Leaf).address, [])]
```

These two statements have no hypotheses. The corrected generic route requires leaf metadata indexed consistently with the tree, along with the consumer's received-answer equations. This example does not establish a defect in genR3's particular leaves; their structural properties and the full transport remain to be proved. No adversary submission or query restriction is introduced.

The clean X20 compile and axiom audit are in `RR-SALT-ROUND38-RECEIPTS.json`, using existing dependency objects. The landing check exits 0.

Next: construct the indexed consumer tree from the actual stage leaves, prove their metadata and received-answer equations, then establish all recursive child references and the default transport. Status: target not yet established.
