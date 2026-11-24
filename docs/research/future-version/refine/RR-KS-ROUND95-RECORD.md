# RR-KS round 95: node-parameterized decoder

Proved: the node-parameterized table recovery, word choice, final-row decoder and full start decoder have the legacy decoder as their old-address instance. Open: equality of nodeC decoder words with nodeC cut-recovered words, the charged bad-event implication, separate-mass transport, and the campaign bound and figure. This model work advances the D4 campaign theorem obligation; it does not establish that theorem.

The model is considered against item-29 emission 6e52deafce8 derived from c88da9f6fbd. The call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

The definitions at `lean/refine/AspisRRKS95Decoder.lean:16` use the round 62 node table for the decoder's table-only recovery, then use it in the same three word maps and final-row restore as the legacy decoder. For nodeC this selects the nodeC grammar. These definitions alone do not prove agreement with the recovered words from the causal cuts.

The full theorem statements, using the file's opened namespaces, are:

```lean
theorem recover_old (T : Table Bytes State) (tag : BinMerkle32Path.Byte) (width : Nat)
    (slots : List (Fin 2)) (root : State) :
    recoverFromTable nodeInput T tag width slots root =
      RawByteTableWordsBin.recoverFromTable T tag width slots root

theorem words_old (T0 T2 T30 : Table Bytes State) (r0 r2 r30 : State) :
    words nodeInput T0 T2 T30 r0 r2 r30 = RawByteTableWordsBin.words T0 T2 T30 r0 r2 r30

theorem choose_old (a : Bytes) (T : Table Bytes State) (P : ErasedPrefix) (m : ErasedMessage) :
    choose nodeInput a T P m = LiteralTableWordChoiceBin.choose a T P m

theorem fin_old (n : Nat) : fin nodeInput n = AspisRows40.FinalByte.fin n

theorem decoder_old : decoder nodeInput = AspisRows40.FinalStarts.decFinal
```

These are at lines 44, 51, 57, 61 and 68 respectively of `lean/refine/AspisRRKS95Decoder.lean`. All arguments are arbitrary and there are no hypotheses. They are model equalities, not source refinements or a security bound. In particular they do not prove nodeC trace-to-table alignment or preservation of the charge bound for the modified decoder.

The terminal arm and word law of rounds 79–80 are reused; no new terminal transport is claimed. The focused X20 compile exits 0; its receipt records the source hash, revision, resource use, search path and axiom audit. Landing check exits 0.

Stopped in item 2 at nodeC decoder word alignment: next show the parameterized table representative agrees with each relevant cut under the already identified collision events, then connect the following-chain bad event and transport the separate masses. The ASK/honest split, campaign theorem and figure remain open. Status: target not yet established.
