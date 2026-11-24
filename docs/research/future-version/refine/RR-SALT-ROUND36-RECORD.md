# RR-SALT round 36: tree indices and marker, partial

Proved: the generalized tree event count, subtree index bounds, the root event's position, and a marker-bearing event list with the same stage reads and output. Open: full child-reference validity, default consumer transport, genR3I and campaign replay, the joint terminal satisfier, the terminal bound and endpoint. Out of scope: the real program and any bit figure.

Obligation note: these model helpers advance obligation 15's real-shaped model transport, which is needed for obligation 13's composition. Neither is closed.

The following statements are model helpers, not source refinements. Namespaces are as opened in the source. There are no hypotheses constraining adversary submissions or queries; the displayed parameters are universally quantified.

- `AspisRRSalt36Tree.lean:14`: `events_length (tag : Fin 256) (family : Tree) (id : CommitmentId) (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) : (treeEvents tag family id leaf K n i off).length = cellCount n`. This counts the subtree events.
- `AspisRRSalt36Tree.lean:21`: `child_indices (n off : Nat) : off ≤ off + cellCount n - 1 ∧ off + cellCount n - 1 < off + cellCount n ∧ off + cellCount n ≤ off + cellCount n + cellCount n - 1 ∧ off + cellCount n + cellCount n - 1 < off + cellCount n + cellCount n`. This locates the two child indices within their respective event blocks; it does not establish the consumer's validity predicate.
- `AspisRRSalt36Tree.lean:38`: `root_at_end (tag : Fin 256) (family : Tree) (id : CommitmentId) (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) : (treeEvents tag family id leaf K n i off)[cellCount n - 1]? = some (rootEvent tag family id leaf K n i off)`. This identifies the last event in each subtree.
- `AspisRRSalt36Tree.lean:57`: `completed_replay (tag : Fin 256) (family marker : Tree) (id : CommitmentId) (leaf : Nat → Leaf) (K : Bytes → State) (n : Nat) : eval K (stageProgram tag (fun j => (leaf j).address) n 0) = ((completedEvents tag family marker id leaf K n).flatMap TreeEvent.reads, treeValue tag leaf K n 0)`. This shows read and output equality after adding a marker, not campaign replay.
- `AspisRRSalt36Tree.lean:66`: `marker_at_end (tag : Fin 256) (family marker : Tree) (id : CommitmentId) (leaf : Nat → Leaf) (K : Bytes → State) (n : Nat) : (completedEvents tag family marker id leaf K n)[cellCount n]? = some (.built id marker n (cellCount n - 1) (treeValue tag leaf K n 0))`. This identifies the marker's position and root index.

The clean X20 compile and axiom audit are recorded in `RR-SALT-ROUND36-RECEIPTS.json`; earlier objects were reused. The landing check exits 0.

Next: establish child lookup and full structured validity, transport the default consumer, and construct genR3I before attempting its satisfier. Status: target not yet established.
