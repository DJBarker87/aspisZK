# RR-SALT round 73: concatenated reads and stage offsets

Proved: all structured reads in the flattened stage lists agree with the complete oracle, and every received answer with oracle fallback agrees at every nodeC campaign visit. A two-stage counterexample shows that independently numbered completed stages cannot generally satisfy the absolute-index whole-run consumer after concatenation. Open: whole-run validity, nodeC missing-label terminal transport and mass, same-instance inventory and score, the joint satisfier, RR_end_R3, and the size table. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt73Received.lean:19`:

```lean
theorem stages_consistent (D : R3Data) (tape : RTape) (h : History)
    (K : Bytes → State) (height k : Nat) (y : Yc) (x : Public) :
    ∀ av ∈ (stageLists D tape h K height k y).flatten.flatMap (eventReads nodeC x),
      av.2 = K av.1
```

This covers all generated stages, including repeated addresses and cache hits. It does not identify whole-run tree pointers.

`AspisRRSalt73Received.lean:38`:

```lean
theorem visit_received {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) (j : Nat) (a : Bytes) :
    receivedAt nodeC v.publicInput v.history v.call.privateRun j a (K a) = K a
```

The sole proposition `hv` identifies a visit in the actual campaign. It does not constrain submissions or queries. The fallback is the oracle answer; this is not by itself a complete per-event validity theorem.

`AspisRRSalt73Offsets.lean:13`:

```lean
theorem two_stages_unshifted (t u : Tree) (different : t ≠ u)
    (id₁ id₂ : CommitmentId) (a b : Nat → Leaf) (K : Bytes → State)
    (x : Public) (h : History) :
    ¬ RoundSalt55.WellFormedTree nodeC x h
      ⟨[], completed nodeC t id₁ a K 0 ++ completed nodeC u id₂ b K 0, none⟩
```

The structural premise `different` describes the two-stage fixture, not the adversary. The second marker at position 3 points to 0, where the first family's commit occurs. The predicate requires absolute pointers. This counterexample establishes a failure of unrestricted concatenation at height zero; it does not assert a counterexample for a specific height-18 campaign visit. The corrected construction needs to offset every child and marker pointer by the length of the preceding events, and the validity proof must also account for instance ownership and cache agreement. Changing only the proof cannot make this unrestricted concatenation lemma true.

## Ten-item list

1. Partial: oracle-consistent reads and received answers with oracle fallback throughout each actual visit; per-event attachment remains.
2. Partial: stage validity; absolute-index concatenated validity remains.
3. Partial: stage coverage; whole-run coverage remains and unrestricted concatenation is false as shown above.
4. Done by rounds 66 and 70–71 for stage installation at nodeC; global pointer correction remains.
5. Done by round 68 for public replay; private replay is not claimed.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: both nodeC missing-label arms, window transport and mass bound. Round 160's fixed-address pre-sampling law does not itself provide the adaptive hidden-label inventory.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

The focused X20 compiles, source hashes, resource measurements, ordered search path and axiom audits are in RR-SALT-ROUND73-RECEIPTS.json; the path list is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped at whole-run validity and before the nodeC terminal transport. Next implement offset-aware installed events in new modules, prove their public replay and absolute-index stage validity, then carry both missing-label arms to the nodeC terminal. Status: target not yet established.
