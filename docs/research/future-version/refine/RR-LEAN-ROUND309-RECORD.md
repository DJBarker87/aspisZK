Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`lean/refine/AspisRR309Reads.lean:17` establishes the following model theorem:

```lean
theorem campaign_log_length_le {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
      k [] [])).1.length ≤ (run H (genNK tape C D)).1.length
```

It has no hypotheses beyond its parameters. It follows from round 302's ordered-prefix theorem. It bounds the complete campaign log by the complete model log, including honest and verifier reads; it does not establish a bound by the ASK-position budget or a source refinement. The initial attempt used an incompatible Lean executable and exited 1; the final X20 focused compile exits 0. Compile receipts and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`.

Item (2′) remains established and item (3) is reused. Item (4a) stops at the unproved alignment of the selected block boundary with the counted campaign boundary and transport of the prior honest visits. Item (4b), the summed comparison, remains open. Item (4c), the requested ASK-budget read bound, is not established: the prefix bound counts all reads, and `prodNK` replays honest-call reads as prover reads. No counterexample to the stated inequality was compiled. Item (4d), the split premise, `RR_end_NK`, and the separated campaign bound remain open. The next step is a structural induction relating `gameNK_blocks` to the counted submission boundary, retaining the ordered prior visit list. No premise or earlier theorem was changed; `t` was not redefined. The real program and any bit figure are out of scope.

Landing check exits 0.

Status: target not yet established.
