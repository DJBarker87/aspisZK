Proved: the exact pointwise interfaces, the accepted nodeC run's format/tag/late-payload premises for every iv, and conditional selected-word alignment at every later ordered cut. Open: every requested decoding range in rows 0..32; the required decoder still restores low-row metadata with the legacy node table. No new premise or event has been added to the requested interface. This advances the D4 campaign theorem obligation but does not establish low-row decoding, single-pass soundness, or the campaign theorem.

`AspisRRKSW3Statement.lean:15` defines `AspisRR.RoundKSW3.DecodesRowsNodeCAt` exactly as the lead requested. `AspisRRKSW3Statement.lean:32` defines `SinglePassNodeCAt` by fixing iv in the earlier single-pass body. No argument-order or name repair was needed. The interface and its successful compile receipt were pushed first at `89502afba03`.

`lean/refine/AspisRRKSW3Syntax.lean:29`, `accepted_tag`, derives tag 2 from acceptance alone. `lean/refine/AspisRRKSW3Syntax.lean:35`, `accepted_format_tag_late`, derives the enriched proof's `Format` and `LatePayload`, the actual statement's tag, and the original proof's `Format`. It works for every iv. Its only hypotheses are acceptance, the first-read budget, and the two event exclusions specified by the interface; `RecoveryAt31` is unnecessary for these syntax facts. The proof uses round 86's checked enriched transcript and the existing format and shape projections.

`lean/refine/AspisRRKSW3Later.lean:20`, `selected_table_word_eq_cut_word_later`, is CONDITIONAL on `RoundKSW1.RecoveryAt31`, the exact read-order obligation. It composes round 1's `query_row_recovery_and_cut_words` with round KSH2's `recovery_later_cut`, then applies `packed_agrees`. For each of the three tree kinds and all 22 selected positions, the later decoder table's recovered payload equals the commitment-cut word. This works for every iv and for the actual original run of an arbitrary prover, hence also its canonical instance. First-read order is an antecedent inside this local conclusion; it has not been established here for a particular later row and is not added as a premise of `DecodesRowsNodeCAt`. Lane rr-ks owns the order obligation; lane rr-ksh proves `RecoveryAt31` conditionally from `CommitBeforeQuery`.

`lean/refine/AspisRRKSW3Decoder.lean:14`, `r1_branch_unchanged`, proves that changing round 95's node argument leaves every successful R1-branch decoding unchanged. That branch of `decFinal` is the adaptive literal decoder with `choose nodeInput`, the legacy grammar. Its sole local hypothesis is successful R1-branch decoding. `lean/refine/AspisRRKSW3Decoder.lean:31`, `r1_follow_restores_legacy`, proves that every successful follow of that branch lies in the image of restoration with `LiteralTableWordChoiceBin.choose`. Its hypotheses are the decoder's returned triple and the successful follow; they describe this local operation and are not campaign assumptions.

The missing step is equality between that legacy restoration and the nodeC-enriched prefix/message in the requested conclusion. Round 95 parameterises `fin`, the final-row component, but its `decoder` still delegates the R1 branch to the unchanged legacy decoder. Round 94's existing `nodeC_recorded_table_mismatch` already shows that the old and nodeC node tables differ; this round does not replay it. The later selected-map theorem does not prove equality of the full legacy-restored word functions. No counterexample to the complete accepted-run interface is claimed, and no decoder has been substituted in that interface.

No nonempty range of `DecodesRowsNodeCAt iv lo hi` has been proved. Rows 0..30, the row-26 reseed, and rows 31..32 all remain open. The pointwise decoding target remains open even at `SelectedTranscriptParams.params.iv`. The next deliverable is the low-row word-restoration bridge, or a counterexample to the complete stated interface. The existing round 2 frame-read proof is reused; frame membership is not reported as decoding.

All new results are model results concerning the nodeC layout of item-29 source `c88da9f6fbd`, emission `6e52deafce8`. Its binary parent and merged loop use the 66-byte node layout. The call-graph check `c00a8de6d66` is lexical, not a Lean proof; this emission is not a pin of record, and fixtures and devnet deployment remain outstanding. The real program and any bit figure are out of scope.

Focused X20 compiles and axiom audits appear in `RR-KSW-ROUND3-RECEIPTS.json`. The KSH2 branch and its read-order interface dependency were merged; `AspisRRKSH2Recovery` was compiled into this lane's own overlay. Earlier dependency objects were reused. Every successful new top theorem reports only `propext`, `Classical.choice`, and `Quot.sound`. The direct concrete tag proof in attempt `rr-ksw-r3-syntax-3` failed with a kernel deterministic timeout. Its replacement proves the generic `guard_transcript_tag` lemma before instantiating it; attempt `rr-ksw-r3-syntax-4` exits 0 without changing limits. No background job remains running.

Landing check exits 0.

Full theorem statements follow, using each source file's namespace and open declarations.

`AspisRRKSW3Syntax.lean`, `guard_transcript_tag`:

```lean
theorem guard_transcript_tag (p : ProtocolR33) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat)
    (hg : OraclePortAdmission.Guard
      (take33 (LiteralTranscript.erasePrefix (transcriptR33 p s H pub pf n)))) :
    pub.tag = 2
```

`AspisRRKSW3Syntax.lean`, `accepted_tag`:

```lean
theorem accepted_tag (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true) :
    (input (canon P) H).statement.tag = 2
```

`AspisRRKSW3Syntax.lean`, `accepted_format_tag_late`:

```lean
theorem accepted_format_tag_late (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (hbad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (hcoll : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
      (view (eval H (HitMass.original D (decision separatedNode) (canon P))))
    RWireCheckedFormat.Format (enrich w i).proof ∧ i.statement.tag = 2 ∧
      FinalShape.LatePayload (enrich w i).proof ∧ RWireCheckedFormat.Format i.proof
```

`AspisRRKSW3Later.lean`, `selected_table_word_eq_cut_word_later`:

```lean
theorem selected_table_word_eq_cut_word_later (recovery : AspisRR.RoundKSW1.RecoveryAt31)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (hbad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1)
    (hcoll : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) P))) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ late, Before (eval H (HitMass.original D (decision separatedNode) P)).1
        (RawCutWordsFromView.frameFromView D (WordRun.Run40 D P H) 31) late →
      ∀ (k : Fin 3) (pos : Nat), pos < 22 →
      (AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 late)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val)).map Prod.fst =
          AspisRR.RoundKS77.cutWord D P H p k (index q k.val pos)
```

`AspisRRKSW3Decoder.lean`, `r1_branch_unchanged`:

```lean
theorem r1_branch_unchanged (node : BinMerkle32Path.Children → Bytes)
    (a : Bytes) (T : Table Bytes State)
    (h : RecordedBinaryExperimentBin.dec a T ≠ none) :
    AspisRR.RoundKS95.decoder node a T = AspisRows40.FinalStarts.decFinal a T ∧
      AspisRows40.FinalStarts.decFinal a T =
        RawAdaptiveLiteralDecoder.decode RawFullPublicSelection.select
          (AspisRR.RoundKS95.choose BinMerkle32Path.nodeInput) a T
```

`AspisRRKSW3Decoder.lean`, `r1_follow_restores_legacy`:

```lean
theorem r1_follow_restores_legacy (a : Bytes) (T : Table Bytes State)
    (tr : List (Bytes × State)) (own : BS Bytes State (List State))
    (pend : List (Bytes × Option State))
    (g : List State → List State → RawLiteralDecoderDensity.LiteralOutput)
    (out : RawLiteralDecoderDensity.LiteralOutput)
    (hd : RecordedBinaryExperimentBin.dec a T = some (own, pend, g))
    (hf : bfollow g tr own pend T = some out) :
    ∃ raw : RawLiteralDecoderDensity.Output,
      RawLiteralDecoderDensity.restore (LiteralTableWordChoiceBin.choose a T) raw = out
```

Stopped before `decodes_rows_low`; no extra hypothesis was introduced to assert its conclusion. Status: target not yet established.
