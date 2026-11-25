# RR-SALT round 128: second pass

Proved that every model leaf input is distinct from every nodeC input and every installed salt derivation input. The unrestricted model challenge can equal a leaf input. The actual honest-stage simulation, one-call and campaign couplings, lazy-oracle law, salt-guess bound, seed-collision attachment, RR_end_R3 and size table remain open. Out of scope: the real program; any bit figure.

Obligation note: these model results advance RR obligation 15 toward obligation 13. They are not source refinements or probability bounds.

`AspisRR.RoundSalt128.leaf_ne_nodeC` (AspisRRSalt128Separation.lean:13):

```lean
theorem leaf_ne_nodeC (l : Leaf) (x y : State) : l.address ≠ nodeC x y
```

`AspisRR.RoundSalt128.leaf_nodes_unaffected` (AspisRRSalt128Separation.lean:17):

```lean
theorem leaf_nodes_unaffected (H : Bytes → State) (a b : Leaf) (leaf : Nat → Leaf) :
    ∀ n i, nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ a.address ∧
      nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ b.address
```

These have no hypotheses. They discharge the node-address condition of round 128's `swap_tree_values` when the swapped addresses are leaf inputs; they do not prove its leaf-answer condition.

`AspisRR.RoundSalt128.leaf_ne_derivAddress` (AspisRRSalt128Derivation.lean:15):

```lean
theorem leaf_ne_derivAddress {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (i : Fin (Fintype.card (DerivIndex n))) (l : Leaf) :
    l.address ≠ derivAddress D seeds i
```

This has no hypotheses. It uses the first byte of the salt derivation domain and applies to either swapped leaf.

`AspisRR.RoundSalt128.challenge_leaf_alias` (AspisRRSalt128Challenge.lean:15):

```lean
theorem challenge_leaf_alias (D : R3Data) (l : Leaf) (m k : Nat) (x y : State) :
    ∃ D' : R3Data, D'.P = D.P ∧ D'.acc = D.acc ∧ D'.payW = D.payW ∧
      D'.pubF = D.pubF ∧ D'.chal m k x y = l.address
```

This has no hypotheses. It disproves universal separation from model challenge inputs: `R3Data.chal` is an arbitrary function. Separation is true for a concrete challenge construction with the corresponding structural domain-separation property, which remains to be instantiated without changing the earlier theorem or restricting the adversary.

Round 127's `finC_distinguishes_logs` additionally establishes that the unrestricted `pubF` callback can distinguish renamed internal logs in a non-exhausted finalization. Its arbitrary callback is part of `R3Data`, and the one-call game is parameterized by that same data. Thus an unshown label alone does not establish output transport for all model data. It remains necessary to identify and prove the appropriate honest output construction and its correspondence to the current game. The proof also must address aliases with other leaf inputs. These findings do not assert an exposure in the pinned prover.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for its current one-call premises, item 8 is partial, and items 9–10 remain open. The next deliverable is a concrete honest challenge and output interface together with leaf-alias handling, then A1, A2 and A3. Round 107's memory failure was not rerun. Compile and axiom receipts are in RR-SALT-ROUND128-SECOND-PASS-RECEIPTS.json. Landing check exits 0.

Status: target not yet established.
