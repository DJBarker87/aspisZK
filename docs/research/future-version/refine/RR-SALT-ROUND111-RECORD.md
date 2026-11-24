# RR-SALT round 111: one-call terminal byte candidates

Proved: on the one-call nodeC model experiment, a terminal semantic witness yields an actual verifier input whose byte candidates contain the same unseen historical label. Stored-byte routing, the terminal mass bound, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: advances the event interface for RR obligation 15, needed for obligation 13; neither is closed.

## Statement

`AspisRRSalt111Window.lean:18`, model theorem:

```lean
theorem one_call_terminal_candidate (D : R3Data) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input)
    (arm : Round56.Semantic dec
      (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec)) (fun p _ kind v id t =>
      RoundSalt94.preimageAt nodeC dec
        (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
          (RoundSalt107.campaign Pr) dec)) p kind v id t)) :
    let z := run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
      (RoundSalt107.campaign Pr) dec)
    ∃ (id : CommitmentId) (k : Nat) (input : Bytes) (label : State) (address : Bytes),
      (RoundSalt95.terminalReads dec z)[k]? = some (VisitTrace.Origin.verifier,input) ∧
      (address,label) ∈ z.1 ∧ label ∉ Round132.shownFor z.2.2.2 id ∧
      label ∈ Round153.byteCandidates input
```

The only proposition hypothesis selects the terminal semantic event; it does not constrain submissions or queries. The data, decoder, oracle and submission program are arbitrary. The theorem combines round 110's actual-read and log attachment with round 153's byte-candidate equivalence. It neither proves the event occurs nor supplies a probability bound or the producer's complete-view transport.

## Remaining work

The existing `Round165.Routing.accepted_no_whole_stored` disproves whole-stored-proof issuance for an accepted old-address run; it does not decide routing of each hidden window or the nodeC one-call game. No new routing premise is asserted. The pre-sampled derivation-address law does not itself prove adaptive label blindness. A sampled-seed birthday charge is still required. The round 107 direct visit conversion hit the kernel memory limit; round 108 replaced it with one-step campaign equalities. Neither was rerun here.

Items 1–3 remain done at model whole-visit level; 4 remains partial, 5 done at public replay level, 6 partial, 7 done for the current visit-level one-call premises, 8 partial, and 9–10 open. Next is stored-window routing or a counterexample at nodeC, checked on the one-call game; then terminal mass transport with the distinct-seed charge, RR_end_R3 and its size table.

## Validation

The focused X20 compile and axiom audit are in RR-SALT-ROUND111-RECEIPTS.json. Dependency objects and the round 16 path list were reused. Landing check exits 0.

Status: target not yet established.
