# RR-SALT round 71: campaign visit event attachment, partial

Proved: every nodeC installed campaign visit records the actual evaluated installed call and its exact flattened list of completed indexed stages and markers. Open: the consumer on the concatenated visit run, the nodeC missing-label terminal transport, the same-instance inventory and score, the joint terminal satisfier, the terminal mass bound, RR_end_R3 and the size table. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances the model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`Calls` is a trace invariant evaluated under the same complete oracle: each recorded call equals evaluation of the given call program at that visit's public input and history. The generic results are local model helpers; the last two are model campaign results. No proposition restricts adversary submissions or queries. The hypotheses on generic helpers describe the trace pieces or membership needed for the induction; `hv` in the campaign results is membership in the actual execution, not an adversary condition. The remaining parameters are data, not propositional hypotheses.

`AspisRRSalt71Visit.lean:23`:

```lean
theorem calls_lift (K : Bytes → State) (code : Public → History → Program Bytes State (JointCall Tape))
    (origin : VisitTrace.Origin) (P : Program Bytes State O) (k : O → Trace Tape R)
    (tail : Calls K code (k (eval K P).2)) : Calls K code (seq (lift origin P) k)
```

`AspisRRSalt71Visit.lean:30`:

```lean
theorem calls_seq (K : Bytes → State) (code : Public → History → Program Bytes State (JointCall Tape))
    (P : Trace Tape O) (k : O → Trace Tape R) (head : Calls K code P)
    (tail : Calls K code (k (eval K (erase P)).2)) : Calls K code (seq P k)
```

`AspisRRSalt71Visit.lean:38`:

```lean
theorem calls_invoke (K : Bytes → State) (code : Public → History → Program Bytes State (JointCall Tape))
    (x : Public) (h : History) (k : Reply → History → Trace Tape O)
    (tail : ∀ reply hh, Calls K code (k reply hh)) : Calls K code (invoke code x h k)
```

`AspisRRSalt71Visit.lean:46`:

```lean
theorem calls_game {Seed : Type} (K : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Public → History → Program Bytes State (JointCall Tape)) (nc pc : Nat → Seed)
    (adv : Adversary) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    Calls K code (VisitTrace.game sample (fun _ => code) nc pc adv j xs hs q h)
```

`AspisRRSalt71Visit.lean:69`:

```lean
theorem calls_member (K : Bytes → State) (code : Public → History → Program Bytes State (JointCall Tape))
    (P : Trace Tape O) (good : Calls K code P) (v : Invocation Tape)
    (hv : v ∈ (run K P).2.2.2) : v.call = (eval K (code v.publicInput v.history)).2
```

`AspisRRSalt71Visit.lean:81`:

```lean
theorem visit_call {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) :
    v.call = (eval K (callCodeI nodeC D tape 0 v.publicInput v.history)).2
```

`AspisRRSalt71Events.lean:17`:

```lean
theorem visit_events {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) :
    v.call.privateRun.events =
      (stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩).flatten
```

`visit_call` identifies the actual call; `visit_events` combines that identification with round 70's installed-event theorem. Neither establishes validity of the concatenated private run or a terminal event.

## Ten-item list

1. Partial: every nodeC campaign visit now has the exact installed stage list; received-answer attachment to the whole run remains.
2. Partial: stage validity at all heights is available; whole-run validity remains.
3. Partial: stage consumer is proved; whole-run coverage remains.
4. Done for installation at nodeC and its exact visit event lists.
5. Done for public campaign replay by round 68; private replay is not claimed.
6. Open: same-instance inventory and visibility, factored saved_exactR3, installed-table score equality.
7. Open: joint terminal satisfier.
8. Open: missing-label arms at nodeC, terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: complete END size table.

Round 68's nodeC terminal and public replay, round 69's stage equality and round 70's installed-event equality are reused. The old terminal preimage event is not a nodeC terminal transport. The size table is not stated because the required bound is not established.

## Validation and handoff

Focused X20 compiles, source hashes, resource measurements, ordered search path and axiom audits are in RR-SALT-ROUND71-RECEIPTS.json; the path list is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. The initial direct event attachment encountered elaboration timeouts; the replacement keeps the installed call and stage lists opaque while applying the symbolic theorem. Landing check exits 0.

Stopped after campaign visit event identification, before whole-run consumer validity and nodeC terminal-event transport. Next attach the valid stages to the concatenated run and parameterise both missing-label arms and their verifier replay. Status: target not yet established.
