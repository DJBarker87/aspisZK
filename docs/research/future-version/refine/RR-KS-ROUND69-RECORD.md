# RR-KS round 69: prediction at a recorded frame

Proved a prediction-to-cut model lemma for an evaluated oracle log. The actual nodeC commitment frame and top node have not been connected to its premises; nodeC cut recovery, the terminal arm, single-pass transport, and the campaign theorem remain open. This advances the D4 campaign theorem obligation but does not establish it.

`AspisRR.RoundKS69.prediction_in_cut_or_hit`, `lean/refine/AspisRRKS69Prediction.lean:15`:

```lean
theorem prediction_in_cut_or_hit {O : Type} {B : Nat}
    (P : Program Bytes State O) (H : Bytes → State) (iv : State)
    (pred : Fin B → Bytes → Option State) (Q : Nat) (j : Fin B)
    (frame input : Bytes)
    (budget : firstReads emptyTable (eval H P).1 ≤ Q)
    (inputRead : Read (eval H P).1 input)
    (frameRead : Read (eval H P).1 frame)
    (target : pred j frame = some (H input)) :
    Read (BinRawByteCutRecovery.cut (eval H P).1 frame) input ∨
      hitsBad (AllAddressCollision.bad iv pred Q) emptyTable (eval H P).1
```

The hypotheses are a first-read count budget, membership of the input and frame in the evaluated log, and the indicated parser equality. The latter three are local structural facts, not established for the actual commitment here. Log consistency is derived from evaluation. The result is a model helper; it is neither a source refinement nor a campaign bound. Its event is parameterised by `pred`; identifying and bounding the actual commitment predicate remains open. No submission or query restriction is imposed.

The source target is the item-29 emission at extraction `6e52deafce8` of `codex/node-tag-20261123`, not a pin of record. Its binary parent and merged-level digest use the 66-byte nodeC layout. The `c00a8de6d66` call-graph check is lexical, not a Lean proof. The measured public-byte lengths are 1520 for transfer and 1524 for withdrawal; fixtures and devnet deployment remain owed.

The successful focused X20 compile and axiom audit are recorded in `RR-KS-ROUND69-RECEIPTS.json`; existing dependencies were reused. The next step is to derive the actual frame read and predicate equality from the accepted commitment and connect this lemma to the round 68 top input, then complete cut recovery and terminal authentication. The deployed-verifier refinement remains paused. The real program and any bit figure are out of scope.

The landing check exits 0.
