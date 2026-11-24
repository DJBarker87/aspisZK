# RR-SALT round 29

Proved: campaign save ownership, the stage-address inventory for saves of `genR3S'`, and oracle consistency of each evaluated stage's captured tree log. Open: recovered-label equality, replay consistency for the complete experiment, a joint terminal satisfier, the terminal mass bound, `RR_end_R3`, and the requested size table. Round 28's `terminal_inclusion` is the existing pointwise terminal arm; it is not a mass bound and does not establish a satisfier. The vacuity warning remains.

Obligation note: this advances RR obligation 14, the model-level inventory and its connection to the END experiment; it does not close obligations 14 or 15. The real program and any bit figure are out of scope.

All results below are model theorems, not source-to-model refinements. No proposition constrains adversary submissions or queries. The explicit `saved` and stage-membership hypotheses identify the event under analysis, and the other parameters are universally quantified. No probability or structural premise is added.

`lean/refine/AspisRRSalt29Inventory.lean:16`: A save in the generic campaign belongs to an evaluated call at an index below the campaign length.

```lean
theorem campaign_save_origin {n : Nat} (cc : CodeFam) (P : PubData) (acc : AccFn)
    (tape : RTape) (C : CampN n) (dec : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H (VisitTrace.experiment dec AspisR33.dV_aspisR33
      (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial))).2.2.2 t l) :
    ∃ (m : Nat) (h : History), m < n ∧ h.replies.length = m ∧
      Round49.Saved (stepCG cc tape H h).2.privateRun t l
```

`lean/refine/AspisRRSalt29Saved.lean:15`: A save in the instrumented real-shaped campaign belongs to an evaluated stage, with the recorded leaf, family, and address identified. This does not establish that its recovered label equals the oracle answer.

```lean
theorem saved_exactR3 {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H (RoundSalt28.genR3S' D tape C dec)).2.2.2 t l) :
    ∃ (m : Nat) (h : History) (s : RoundSalt26.Stage) (u : Nat),
      m < n ∧ h.replies.length = m ∧
      s ∈ RoundSalt27.stages (RoundSalt28.step D tape h) H
        (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ ∧ u < 262144 ∧
      l = stageLeaf D tape h m s.y s.challenge s.root s.log u ∧
      t = AspisRR.RoundSalt8.famT (s.y.s % 3) ∧
      l.address = addrC D tape h m s.y s.challenge u
```

`lean/refine/AspisRRSalt29Replay.lean:14`: Every entry of each evaluated stage tree log equals the oracle answer at its address. This does not yet establish address coverage or whole-experiment replay consistency.

```lean
theorem stage_log_consistent (D : R3Data) (tape : RTape) (h : History)
    (H : Bytes → State) : ∀ (k : Nat) (y : Yc) (s : RoundSalt26.Stage),
    s ∈ RoundSalt27.stages (RoundSalt28.step D tape h) H k y →
    ∀ e ∈ s.log, e.2 = H e.1
```

The three focused X20 compiles and their source hashes, revision, resource measurements, search paths, and axiom audits are recorded in `RR-SALT-ROUND29-RECEIPTS.json`; unchanged dependencies were reused. The generic inventory, concrete lift, and stage-log lemma each have axioms `propext`, `Classical.choice`, `Quot.sound`. No complete manifest replay was run.

The next step is a symbolic leaf-address coverage lemma for the captured perfect-tree program, then use it with `stage_log_consistent` and `Round89.replayOracle_eq` to establish recovered-label equality. The terminal satisfier and numerical bound remain after that.

The landing check exits 0.

Status: target not yet established.
