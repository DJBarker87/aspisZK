# RR-SALT round 28 — abstract execution and call inventory

Proved: `genR3S'` uses an abstract stage execution; its erased program, oracle log and public output agree with `genR3`. For each individual call chain, its recorded events are exactly the saves of the evaluated stages, and every saved commit has an identified stage and leaf address. The terminal preimage arm implies a hidden-label query on the same `genR3S'` observation. Open: the campaign-visit lift needed for `saved_exactR3`, replay consistency, oracle-answer equality, the joint real-shaped satisfier, the terminal mass bound, `RR_end_R3`, and the size table. The terminal inclusion is pointwise and is not a mass bound or a satisfier. These are model results; the real program and any bit figure are out of scope.

Obligation note: this advances RR obligation 15 by constructing a stage execution with preserved public observation and a per-call inventory. It does not close the campaign inventory or obligations 13, 14 or 15.

The results impose no proposition restricting adversarial submissions or queries. The `mem` hypothesis in `chain_saved_exact` selects a recorded commit; `arm` in `terminal_inclusion` is the event being included. The other parameters are universally quantified data, not assumptions about adversary behaviour. The generic statements quantify arbitrary stage operations and event functions. The concrete statements use the `R3Data` model and do not establish a source refinement.

`AspisRRSalt28Abstract.lean:18` — `execute_events`:

```lean
theorem execute_events {Y Stage Event : Type} (step : Y → Program Bytes State (Y × Stage))
    (events : Stage → List Event) (K : Bytes → State) :
    ∀ (k : Nat) (y : Y) (es : List Event),
      (eval K (execute step events k y es)).2.2 =
        es ++ (RoundSalt27.stages step K k y).flatMap events
```

`AspisRRSalt28Generic.lean:19` — `execute_observation`:

```lean
theorem execute_observation {Y Stage Event O R : Type}
    (step : Y → Program Bytes State (Y × Stage)) (events : Stage → List Event)
    (finish : Y → Program Bytes State O) (observe : O → R) :
    ∀ (k : Nat) (y : Y) (es : List Event),
      bind (execute step events k y es) (fun r => bind (finish r.1) (fun o => .done (observe o))) =
      bind (plain step finish k y) (fun o => .done (observe o))
```

`AspisRRSalt28Run.lean:39` — `plain_eq`:

```lean
theorem plain_eq (D : R3Data) (tape : RTape) (x : Public) (h : History) :
    ∀ (k : Nat) (y : Yc), plain (step D tape h) (finC D tape x h) k y =
      chainProg D.tag TT3 (midC D h.replies.length) (addrC D tape h h.replies.length)
        updC (finC D tape x h) k y
```

`AspisRRSalt28Bridge.lean:13` — `chain_reply`:

```lean
theorem chain_reply (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (k : Nat) (y : Yc) (es : List SEvent) :
    bind (chain D tape x h k y es) (fun r => .done r.reply) =
    bind (chainProg D.tag TT3 (midC D h.replies.length)
      (addrC D tape h h.replies.length) updC (finC D tape x h) k y)
      (fun r => .done r.reply)
```

`AspisRRSalt28Bridge.lean:25` — `genR3S'_erasure`:

```lean
theorem genR3S'_erasure {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :
    erase (genR3S' D tape C dec) = erase (genR3 D tape C dec)
```

`AspisRRSalt28Inventory.lean:14` — `chain_events`:

```lean
theorem chain_events (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) (k : Nat) (y : Yc) (es : List SEvent) :
    (eval K (chain D tape x h k y es)).2.privateRun.events =
      es ++ (RoundSalt27.stages (step D tape h) K k y).flatMap
        (RoundSalt26.saves D tape h h.replies.length)
```

`AspisRRSalt28Inventory.lean:23` — `chain_saved_exact`:

```lean
theorem chain_saved_exact (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) (k : Nat) (y : Yc) (t : Tree) (l : Leaf) (v : State)
    (p q : Bool) (o : State × List Bytes)
    (mem : SEvent.commit t l v p q o ∈ (eval K (chain D tape x h k y [])).2.privateRun.events) :
    ∃ s ∈ RoundSalt27.stages (step D tape h) K k y, ∃ u < 262144,
      l = stageLeaf D tape h h.replies.length s.y s.challenge s.root s.log u ∧
      t = AspisRR.RoundSalt8.famT (s.y.s % 3) ∧
      l.address = addrC D tape h h.replies.length s.y s.challenge u
```

`AspisRRSalt28Terminal.lean:15` — `genR3S'_log_output`:

```lean
theorem genR3S'_log_output {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ((run H (genR3S' D tape C dec)).1, (run H (genR3S' D tape C dec)).2.1) =
    ((run H (genR3 D tape C dec)).1, (run H (genR3 D tape C dec)).2.1)
```

`AspisRRSalt28Terminal.lean:22` — `terminal_inclusion`:

```lean
theorem terminal_inclusion {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (tape : RTape) (H : Bytes → State)
    (arm : Round56.Semantic dec (run H (genR3S' D tape C dec))
      (fun p _ kind v id tree => Round64.PreimageAt dec (run H (genR3S' D tape C dec)) p kind v id tree)) :
    ∃ id, Round133.HiddenLabelQuery (Round133.terminalReads dec (run H (genR3S' D tape C dec)))
      (fun _ => Round133.honestFor (run H (genR3S' D tape C dec)) id)
      (fun _ => Round132.shownFor (run H (genR3S' D tape C dec)).2.2.2 id)
```

The focused X20 compiles, source hashes, resource evidence and axiom audits are recorded in `RR-SALT-ROUND28-RECEIPTS.json`; existing dependency objects were reused. The landing check exits 0.

Next: prove the campaign visit-to-call execution invariant and lift `chain_saved_exact` to `Round67.HonestSave`, then establish replay consistency and recovered-label equality. The generic list proof avoids unfolding the concrete tree; no concrete chain equality from round 27 was rerun. The terminal inclusion does not resolve the earlier vacuity concern without a real-shaped satisfier.

Status: target not yet established.
