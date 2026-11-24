# RR-KS round 105: actual 40-row chain reads

Proved: every read of each actual R33 chain below row 40 occurs in the parameterised run, and each such row has a recorded first frame. Open: classify the prior-read alternative; relate the actual frames to the decoder view; selected-word alignment, charged-hit implication, separate-mass single-pass transport, and the ASK/honest-read campaign theorem and figure. These model lemmas advance the D4 campaign theorem contract obligation; they do not establish it.

Item 1 and the terminal arm of item 2 are reused from rounds 77–80 and 86. The result concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd; call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

`lean/refine/AspisRRKS105Rows.lean:17` and `:34` are model theorems for arbitrary node, decoder, prover, and oracle. Their hypotheses `hj` selects a row of the run; `ha` identifies a read or first cell. These are local structural premises and do not restrict submissions or queries. They establish membership in the actual run, not equality with the frame reconstructed from its view.

```lean
theorem actual_chain_reads40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (j : Nat) (hj : j < 40) (a : Bytes)
    (ha : a ∈ (eval H (chainR33 (pr D) (input P H).stored H
      (input P H).statement (input P H).proof j).toProgram).1.map Prod.fst) :
    a ∈ (run40 node D P H).1.map Prod.fst

theorem actual_first_frame_read40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (j : Nat) (hj : j < 40) (a : Bytes)
    (ha : firstCell (chainR33 (pr D) (input P H).stored H
      (input P H).statement (input P H).proof j) = some a) :
    Read (run40 node D P H).1 a

```

`lean/refine/AspisRRKS105Frame.lean:14` is a model theorem with only the row bound, and derives first-cell existence. It does not establish the prior-read classification.

```lean
theorem actual_frame_exists40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (j : Nat) (hj : j < 40) :
    ∃ a, firstCell (chainR33 (pr D) (input P H).stored H
      (input P H).statement (input P H).proof j) = some a ∧ Read (run40 node D P H).1 a
```

The distinction matters: `chainR33` substitutes the derived message at row 33, whereas the previous ordinary-transcript chain equality applies only below 33. The new result covers the actual chain; it does not assert ordinary-transcript equality for later rows. The prior-read case is not yet shown to belong to either existing collision event, nor shown to require a new charge.

Focused X20 compiles exit 0; their axiom audits and resource receipts are in `RR-KS-ROUND105-RECEIPTS.json`. Prior objects are reused. Landing check exits 0.

Stopped in item 2 at the prior-read classification and the identification of actual decoder frames with the recorded-view frames. The charged-hit implication, single-pass theorem, campaign theorem and campaign figure remain open. Status: target not yet established.
