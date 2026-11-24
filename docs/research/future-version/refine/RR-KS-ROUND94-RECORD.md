# RR-KS round 94: recorded-node recovery boundary

Proved: a singleton log containing a nodeC address produces an empty legacy recorded-node table and a successful lookup in the nodeC table. Open: fixed-decoder word alignment, the decoder/following-chain bad-event implication, separate-mass transport, the ASK/honest-read split, and campaign_D4. This model theorem advances the D4 campaign theorem obligation by identifying an obstruction to direct table equality; it does not establish the campaign theorem.

The model is considered against item-29 emission 6e52deafce8 derived from c88da9f6fbd. The call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

`lean/refine/AspisRRKS94NodeTables.lean:10`:

```lean
theorem nodeC_recorded_table_mismatch (l r d : State) :
    let log := [(AspisRR.RoundKS9.nodeC 0xFF l r, d)]
    BinMerkleRecordedLog.nodes log = [] ∧
      ∃ cs, BinMerkleTable.lookup (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) d = some cs
```

The three states are arbitrary; there are no hypotheses. This is a model theorem, not a source-to-model refinement. It shows direct equality of the legacy and nodeC recorded-node tables is false for this log. It does not prove that the fixed decoder's reconstructed words differ on a complete admissible run, nor that the requested campaign statement is false. A successful alignment needs a separately proved connection between the decoder's legacy word choice and nodeC words, or an appropriately justified node-parameterized decoder construction; table equality cannot supply it unconditionally.

The accepted terminal arm and word law were already proved in rounds 79–80; their dependency objects and receipts were reused. The focused X20 compile exits 0; the receipt records the source hash, resource use, search path and axiom audit. Landing check exits 0.

Stopped within item 2 at fixed-decoder word alignment. The bad-event implication and averaging, separate collision masses, nodeC campaign theorem and figure remain open. Status: target not yet established.
