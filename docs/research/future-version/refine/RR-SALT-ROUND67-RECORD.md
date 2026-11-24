# RR-SALT round 67: public campaign replay, partial

Proved: the installed campaign and the address-parameterised uninstrumented campaign have the same ordered oracle reads and public outcome, including the existing terminal verifier, for every complete oracle and adaptive campaign. Open: identification and validity of events actually installed at nodeC, the nodeC terminal predicates and satisfier, the terminal bound, RR_end_R3 and the size table. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt67Replay.lean:14`, `game_replay`:

```lean
theorem game_replay {Seed : Type} (sample : Nat → Seed → Program Bytes State Public)
    (a b : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (K : Bytes → State)
    (same : ∀ s x h, eval K (a s x h) = eval K (b s x h))
    (adv : Adversary) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    eval K (witnessFreeGame sample a nc pc adv j xs hs q h) =
      eval K (witnessFreeGame sample b nc pc adv j xs hs q h)
```

This generic induction transports one-call ordered-read and reply equality over all adaptive continuations. `same` is a helper premise, discharged for the concrete calls by `campaign_call` below; it does not restrict adversary submissions or queries.

`AspisRRSalt67Call.lean:15`, `call_reply_replay`:

```lean
theorem call_reply_replay (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (K : Bytes → State) (height k : Nat) (y : Yc) :
    let a := eval K (installedCall node D tape x h height k y)
    let b := eval K (plain node D tape x h height k y)
    a.1 = b.1 ∧ a.2.reply = b.2.reply
```

This projects round 65's one-call replay to the public reply. It has no propositional hypotheses.

`AspisRRSalt67Bridge.lean:18`, `replyOnly_eval` and `installed_reply` at line 22:

```lean
theorem replyOnly_eval (p : Program Bytes State (JointCall SRun)) (K : Bytes → State) :
    eval K (replyOnly p) = ((eval K p).1, (eval K p).2.reply)

theorem installed_reply (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (K : Bytes → State) (height k : Nat) (y : Yc) :
    eval K (replyOnly (installedCall node D tape x h height k y)) =
    eval K (replyOnly (plain node D tape x h height k y))
```

These are model helper results with no propositional hypotheses.

`AspisRRSalt67Campaign.lean:15`, `campaign_call`:

```lean
theorem campaign_call (node : NodeAddress) (D : R3Data) (tape : RTape)
    (s : Fin 1) (x : Public) (h : History) (K : Bytes → State) :
    eval K (replyOnly (callCodeI node D tape s x h)) =
      eval K (replyOnly (RoundSalt61.callCode node D tape s x h))
```

This specialises the call replay to the campaign and discharges `same`, with no propositional hypotheses.

`AspisRRSalt67End.lean:15`, `campaign_game`, and `campaign_replay` at line 29:

```lean
theorem campaign_game (node : NodeAddress) (D : R3Data) (tape : RTape)
    (K : Bytes → State) (adv : Adversary) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) :
    eval K (erase (VisitTrace.game (sampleR D.P D.acc tape) (callCodeI node D tape)
      Round155.tape Round155.tape adv j xs hs q h)) =
    eval K (erase (VisitTrace.game (sampleR D.P D.acc tape) (RoundSalt61.callCode node D tape)
      Round155.tape Round155.tape adv j xs hs q h))

theorem campaign_replay {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) :
    ((run K (genR3I node D tape C dec)).1, (run K (genR3I node D tape C dec)).2.1) =
    ((run K (genR3Node node D tape C dec)).1, (run K (genR3Node node D tape C dec)).2.1)
```

These have no propositional hypotheses. They preserve ordered reads, answers and public outcomes, including submissions and final verifier result. They do not equate private event lists. The existing terminal verifier in these definitions is `dV_aspisR33`; this theorem does not establish a nodeC-parameterised terminal verifier or its predicates.

## Ten-item list

1. Partial: received labels at constructed stages; installed-event identification remains open.
2. Partial: stage validity and installed-campaign cache agreement; actual installed stages remain to be identified.
3. Partial: constructed nodeC stage satisfies the consumer; actual-event coverage and terminal predicates remain open.
4. Partial: `genR3I` installs buffered stage events; identify them with the valid nodeC stage construction.
5. Done for public replay: `campaign_replay`, arbitrary node address and complete oracle; private events are not equated.
6. Open: same-instance inventory and visibility, including factored `saved_exactR3` and installed-table score equality.
7. Open: joint terminal satisfier.
8. Open: both missing-label arms, terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 compiles and axiom audits are recorded in RR-SALT-ROUND67-RECEIPTS.json; the path list is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Two direct specialisation attempts hit the elaboration heartbeat limit; the successful proof separates reply projection and the campaign specialisation. Landing check exits 0.

Stopped after public campaign replay: identify the nodeC stages actually installed at visits, establish their consumer and terminal predicates, then attach the same-instance inventory and score before the satisfier and quantitative bounds. Status: target not yet established.
