# RR-KS round 108: actual and decoder-view frames

Proved: each actual R33 row's first frame equals its 40-row decoder-view frame. Open: classification of the prior-read alternative in round 106, selected-word alignment, the single-pass theorem and the campaign theorem. This model theorem advances the D4 campaign theorem contract obligation; it does not establish that obligation.

The model concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd. The call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record; fixtures and devnet deployment remain outstanding. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

In `lean/refine/AspisRRKS108Frames.lean:14`:

```lean
theorem actual_frame_eq_decoder_view (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (row : Nat) (hrow : row < 40) (frame : Bytes)
    (hf : firstCell (chainR33 (pr D) (eval H P).2.stored H
      (eval H P).2.statement (eval H P).2.proof row) = some frame) :
    RawCutWordsFromView.frameFromView D (WordRun.Run40 D P H) row = frame
```

The hypotheses identify a row below 40 and its actual first frame; they impose no restriction on submissions or queries. This is a model theorem, not source refinement or a classification of the prior-read case. It uses the 40-row effective-proof view; round 105 supplies existence of the actual first frame. Round 107's example is not an accepted actual-run example and does not prove a new charge.

The focused X20 compile exits 0; its source hash, resource receipt and axiom audit are in `RR-KS-ROUND108-RECEIPTS.json`. Earlier objects are reused. Landing check exits 0.

Stopped at item 2: the prior-read alternative remains unclassified. Next prove its inclusion in the existing charged events or exhibit an accepted actual run and identify the charge; then selected-word alignment and the separate-mass single-pass theorem, followed by the ASK/honest-read campaign bound. Status: target not yet established.
