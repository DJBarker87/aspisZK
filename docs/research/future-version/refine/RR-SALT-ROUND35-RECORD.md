# RR-SALT round 35: generalised tree events, partial

Proved: a tree-event representation with arbitrary leaf data, family, node tag and completion marker; preservation of reads when projected to the existing structured event at its default node tag; and a height-generic recursive tree read/output replay. Open: complete consumer transport, marker-bearing indexed run, genR3I and campaign replay, saved-leaf and label consistency on that run, and the joint terminal-arm satisfier. No terminal mass bound, endpoint or size table is claimed. Out of scope: the real program and any bit figure.

Obligation note: this model work advances RR obligation 12's missing-label event transport, which feeds obligation 13's mass composition and is needed for obligation 15's real-shaped model transport. It closes none of them.

The statements below use the namespaces opened in their source files. All are model helper theorems, not source refinements. Types and parameters are universally quantified as displayed.

- `AspisRRSalt35Events.lean:36`, `leaf_reads (family : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes) : (TreeEvent.leaf family l v p c o).reads = [([0x10,l.tag] ++ l.payload ++ bytes l.salt,v)]`. It identifies the leaf read with arbitrary tag, payload and salt. No hypotheses.
- `AspisRRSalt35Events.lean:40`, `node_reads (tag : Fin 256) (id : CommitmentId) (family : Tree) (level index le re : Nat) (l r v : State) (p c : Bool) (o : State × List Bytes) : (TreeEvent.node tag id family level index le re l r v p c o).reads = [(nodeAddrT tag l r,v)]`. It identifies the tagged node read. No hypotheses.
- `AspisRRSalt35Events.lean:46`, `default_reads (x : Public) (e : TreeEvent) (old : SEvent) (h : e.toDefault = some old) : e.reads = allReads x old.erase`. The hypothesis is the structural projection to the existing event, which succeeds for a node only at tag 0x12. This establishes read preservation, not preservation of consumer predicates or structured indices.
- `AspisRRSalt35Tree.lean:30`, `tree_replay (tag : Fin 256) (family : Tree) (id : CommitmentId) (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) : eval K (stageProgram tag (fun j => (leaf j).address) n i) = ((treeEvents tag family id leaf K n i off).flatMap TreeEvent.reads, treeValue tag leaf K n i)`. This proves equality of the chronological read list and output for an arbitrary-height stage, without unfolding a concrete height-18 tree. It does not prove event-index validity, produce a completion marker, or establish a campaign execution. No hypotheses.

No hypothesis constrains adversary queries or submissions. The records of the two clean X20 compiles, including source hashes, resource measurements and printed axioms, are in `RR-SALT-ROUND35-RECEIPTS.json`. Earlier compiled dependencies were reused. The landing check exits 0.

Next: prove the child indices and marker correct, transport default structured predicates, then build genR3I stage-by-stage and prove its campaign replay before attempting the joint satisfier. Status: target not yet established.
