# RR-KS round 92: node-parameterized word stability

Proved: node-parameterized recovered words are stable under a consistent suffix and agree between an arbitrary terminal decision and the charged base. Open: the decoder and following-chain alignment with the same bad event, averaging and transport of separate masses, the ASK/honest-read split, and campaign_D4. These model lemmas advance the D4 campaign theorem obligation; they do not establish that theorem.

The model is considered against item-29 emission 6e52deafce8 derived from c88da9f6fbd. The call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

`lean/refine/AspisRRKS92Words.lean:15`:

```lean
theorem words_extended (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State)
    (tail : List (Bytes × State))
    (hc : ∀ q ∈ (Run40 D P H).1 ++ tail, q.2 = H q.1) :
    AspisRR.RoundKS79.wordsFromRun node D (extended D P H tail) =
      AspisRR.RoundKS79.wordsFromRun node D (Run40 D P H)
```

The suffix consistency hypothesis says each recorded response agrees with the oracle. The node, decoder, prover, oracle and suffix are arbitrary; no submission or query restriction is imposed. This is a model stability lemma, not a decoder-correctness result.

`lean/refine/AspisRRKS92View.lean:13`:

```lean
theorem words_sameView33 (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (v v' : RawCutProverCompiler.RunView) (h : SameView33 v v') :
    AspisRR.RoundKS79.wordsFromRun node D v = AspisRR.RoundKS79.wordsFromRun node D v'
```

The SameView33 hypothesis requires identical traces, public inputs and output flags, and identical submitted messages away from row 33. This is a comparison lemma, not a restriction on an adversary; the next theorem proves the needed instance for actual runs.

`lean/refine/AspisRRKS92Original.lean:13`:

```lean
theorem original_words (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) :
    AspisRR.RoundKS79.wordsFromRun node D (view (eval H (HitMass.original D d P))) =
      AspisRR.RoundKS79.wordsFromRun node D (Run40 D P H)
```

No hypotheses: this model theorem applies to arbitrary node function, decoder, decision, prover and oracle. It does not prove that the fixed decoder reconstructs these node-parameterized words.

`lean/refine/AspisRRKS92Base.lean:13`:

```lean
theorem words_from_base (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (P : Prover) (H : Bytes → State) :
    AspisRR.RoundKS79.wordsFromRun node D (view (eval H (HitMass.original D d (canon P)))) =
      AspisRR.RoundKS79.wordsFromRun node D (eval H (ChargePrefix.base D P))
```

No hypotheses: the words recovered from the original run coincide with those recovered from the causal base, for arbitrary node function, decision, prover, decoder and oracle. It does not identify the fixed decoder’s word choice with this builder.

The focused X20 compiles exit 0; the receipts record hashes, resource use, search paths and axiom audits. Existing dependency objects were reused. Landing check exits 0.

Stopped within item 2: the fixed decoder uses the earlier word construction, and its reconstructed prefix and message have not yet been shown to match the nodeC word builder. Next, parameterize or connect that decoder word choice to the nodeC base words, prove the hit-to-decoded-bad-event implication, then average and transport separate masses. The campaign read split and figure remain open. Status: target not yet established.
