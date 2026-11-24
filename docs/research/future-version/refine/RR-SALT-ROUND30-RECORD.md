# RR-SALT round 30

Proved: symbolic tree address coverage, coverage in each evaluated stage, saved-label equality to the oracle answer, and replay of the complete instrumented observation. Open: a joint real-shaped terminal-arm satisfier, the terminal mass bound, `RR_end_R3`, and the requested size table. Round 28's terminal inclusion remains pointwise; the terminal-event vacuity warning remains until a joint satisfier is constructed.

Obligation note: this advances RR obligation 14's model inventory and replay attachment; it does not close obligations 14 or 15. The real program and any bit figure are out of scope.

All statements are model theorems. The membership and save hypotheses identify the evaluated tree, stage, or save under analysis; there are no hypotheses on adversary submissions or queries. Other parameters are universally quantified. The replay theorem uses the observation's complete log, including pre-touched addresses; it does not establish a terminal-event satisfier or probability bound.

`lean/refine/AspisRRSalt30Coverage.lean:15`: For any finite tree, every leaf is present in the evaluated oracle log. This is a symbolic tree lemma, not a campaign theorem.

```lean
theorem tree_leaf_issued (tag : Fin 256) (a : Nat → Bytes) (H : Bytes → State)
    (tree : Round176.HashTree) (u : Nat) (hu : u ∈ tree.leaves) :
    (a u, H (a u)) ∈ (eval H (programT tag a tree)).1
```

`lean/refine/AspisRRSalt30Labels.lean:14`: For every evaluated stage, each position below the tree size is present in that stage’s captured tree log. This does not by itself identify campaign saves.

```lean
theorem stage_address_covered (D : R3Data) (tape : RTape) (h : History)
    (H : Bytes → State) : ∀ (k : Nat) (y : Yc) (s : RoundSalt26.Stage),
    s ∈ RoundSalt27.stages (RoundSalt28.step D tape h) H k y →
    ∀ u < 262144, (addrC D tape h h.replies.length s.y s.challenge u,
      H (addrC D tape h h.replies.length s.y s.challenge u)) ∈ s.log
```

`lean/refine/AspisRRSalt30Saved.lean:15`: The stage leaf constructor records the replayed value at its address.

```lean
theorem stageLeaf_label (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c root : State) (log : List (Bytes × State)) (u : Nat) :
    (stageLeaf D tape h m y c root log u).label =
      Round89.replayOracle log (addrC D tape h m y c u)
```

`lean/refine/AspisRRSalt30Saved.lean:22`: Every campaign save has its label equal to the oracle answer at its address. This does not establish visibility or a terminal event.

```lean
theorem saved_label_eq {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H (RoundSalt28.genR3S' D tape C dec)).2.2.2 t l) :
    l.label = H l.address
```

`lean/refine/AspisRRSalt30Replay.lean:14`: The full instrumented observation replays from the oracle reconstructed from its complete log. This does not prove a probability law.

```lean
theorem genR3S'_replay {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    run (Round56.oracle (run H (RoundSalt28.genR3S' D tape C dec)))
        (RoundSalt28.genR3S' D tape C dec) =
      run H (RoundSalt28.genR3S' D tape C dec)
```

The four focused X20 compiles, source hashes, revision, resource measurements, ordered search paths, and axiom audits are recorded in `RR-SALT-ROUND30-RECEIPTS.json`. The committed path list is `RR-SALT-ROUND1-LEAN-PATH.txt`. Existing dependency objects were reused; no manifest replay was run. The next step is the joint terminal-arm satisfier on `genR3S'`, covering all attempts, the stopping attempt, and pre-touched addresses. Only after that can the terminal mass window be used without the outstanding vacuity concern, followed by the adaptive bound and endpoint size table.

The landing check exits 0.

Status: target not yet established.
