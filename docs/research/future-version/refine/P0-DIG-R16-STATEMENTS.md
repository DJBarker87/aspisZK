# P0-DIG Round 16 theorem statements

All declarations are in the namespace shown. Statements below reproduce the complete source binders and conclusions; the combined audit receipt also records elaborated types. The expanded seven-field and geometry definitions are printed in that audit.

## AspisRefine.Messages.readRows_challenge

`docs/research/future-version/lean/refine/AspisDigCausalChallenges.lean:17`

```lean
theorem readRows_challenge (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Oracle)
    (q : Fin 22 → Fin 262144) (hb : ParseFact_rowBounds b parsed)
    (i : Nat) (hlo : 0 < i) (hhi : i < 31) :
    LiteralChallengeRead.ordinaryAt (readRows D E pub b parsed H q) i =
      some (SelectedChallengeMap.sigma i (causalBlock H pub b parsed i))
```

## AspisRefine.SemanticTranscript.circle_row_value

`docs/research/future-version/lean/refine/AspisDigCircleValues.lean:13`

```lean
theorem circle_row_value
    (contract : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (H : Oracle) (self out : T) (framed : Slice U8)
    (r : aspis_core.r0_transcript.CircleRow) (q : Point)
    (h : r1_wire.SemanticTranscript.circle_validated (dig H) self ⟨circleRow r,framed⟩ =
      .ok (.Ok q,out)) :
    CanonPoint q ∧ widePoint q = (selectedSample r
      (step H (H (RawTranscriptFrameBytes.absorb (FinalRows.stateOfBytes self.state)
        (circleRow r).val (codecModelBytes framed)))).1).val
```

## AspisRefine.Messages.hmerkle

`docs/research/future-version/lean/refine/AspisDigHmerkle.lean:9`

```lean
theorem hmerkle
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8) :
    ∀ D X pub proof H mpub parsed p g q i,
      Join.Context D X pub proof H mpub parsed p g q i →
      Join.MerkleEndpoint pub proof H p parsed q
```

## AspisRefine.Messages.hweights

`docs/research/future-version/lean/refine/AspisDigHweights.lean:8`

```lean
theorem hweights
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : AspisR1.LiteralByteProtocol.Decoder) (X : AspisR1.LiteralByteProtocol.Extractor)
    (geom : GeomFact_equalityTables) :
    ∀ pub proof H mpub parsed p g q i,
      Join.Context D X pub proof H mpub parsed p g q i → Join.WeightsEndpoint p i.data
```

## AspisRefine.Messages.matching_read_scalars

`docs/research/future-version/lean/refine/AspisDigMatchingValues.lean:8`

```lean
theorem matching_read_scalars
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (d : Relation.ModelData) (h : LiteralMatchingData.read rs = some d) :
    LiteralChallengeRead.ordinaryAt rs 28 = some d.kappa ∧
    LiteralChallengeRead.ordinaryAt rs 29 = some d.alpha0 ∧
    LiteralChallengeRead.ordinaryAt rs 30 = some d.alpha1
```

## AspisRefine.Messages.scalar_ordinary_success_value

`docs/research/future-version/lean/refine/AspisDigOpeningSampleValues.lean:10`

```lean
theorem scalar_ordinary_success_value (H : Oracle) (s : State) (row : U8) (hr : row.val < 96)
    (payload : Slice U8) (value : aspis_core.field.wide_exact.WideExact)
    (out : transcript.Transcript Unit)
    (h : transcript.Transcript.scalar (dig H) ⟨bytesOf s,()⟩ row payload false = .ok (value,out)) :
    absE value = R0C.ModuloField.ordinary
      (step H (H (RawTranscriptFrameBytes.absorb s row.val (FinalRows.framed payload)))).1
```

## AspisRefine.Messages.prepared_end_scalars

`docs/research/future-version/lean/refine/AspisDigOpeningSampleValues.lean:21`

```lean
theorem prepared_end_scalars (H : Oracle) (v : verifier.View) (t : transcript.Transcript Unit)
    (row : U8) (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (out : Relation.PreparedSamples)
    (h : Relation.preparedSampleEnd (dig H) v t row gamma kappa alpha0 alpha1 = .ok (.Ok out)) :
    out.kappa = kappa ∧ out.alpha0 = alpha0 ∧ out.alpha1 = alpha1
```

## AspisRefine.Messages.semantic_read_challenge

`docs/research/future-version/lean/refine/AspisDigOpeningViewValues.lean:9`

```lean
theorem semantic_read_challenge
    (offset : Nat) (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (out : List (R0P.Mask.SemMsgZ LiteralOpeningView.E × LiteralOpeningView.E))
    (h : LiteralSemanticPrefix.read LiteralOpeningView.eK offset rs = some out)
    (i : Nat) (c : LiteralOpeningView.E)
    (hc : LiteralChallengeRead.ordinaryAt rs i = some c) :
    (out.map Prod.snd).getD i 0 = c
```

## AspisRefine.Messages.opening_view_values

`docs/research/future-version/lean/refine/AspisDigOpeningViewValues.lean:46`

```lean
theorem opening_view_values
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (v : LiteralOpeningView.View) (h : LiteralOpeningView.read rs = some v) :
    LiteralSemanticPrefix.read LiteralOpeningView.eK 0 (rs.take 25) = some v.semantic ∧
    LiteralChallengeRead.ordinaryAt rs 25 = some v.challenge25 ∧
    LiteralChallengeRead.ordinaryAt rs 26 = some v.challenge26 ∧
    (∀ k, v.circlePoints k = if k.val = 0 then
      R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf v.challenge25)
      else R0P.SemSource.circleSampleParameter1 (SelectedChallengeMap.rhoOf v.challenge26))
```

## AspisRefine.Messages.recordChallenge_causal

`docs/research/future-version/lean/refine/AspisDigPackedValues.lean:12`

```lean
theorem recordChallenge_causal (H : Oracle) (pub : LiteralTranscript.Public)
    (b : Bytes) (p : r1_wire.Prefix)
    (hp : AspisOneTx.parseSummed b = some (prefixParsed b p))
    (n : Nat) (hlo : 1 ≤ n) (hhi : n ≤ 26) :
    recordChallenge H p n (H (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState b))) =
      causalBlock H pub b (prefixParsed b p) n
```

## AspisRefine.Messages.packed_semantic_values

`docs/research/future-version/lean/refine/AspisDigPackedValues.lean:23`

```lean
theorem packed_semantic_values
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hsource : Parser.packedBufferedParsePath proof source)
    (hsem : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem)) :
    (∀ j, CanonQM31 (Relation.arrayAt sem.alpha j)) ∧
    (∀ j, absQM31 (Relation.arrayAt sem.alpha j) = R0P.SemSource.qm31Sample
      (causalBlock H mpub (codecModelBytes proof) (Parser.abstractPackedParsed proof source) (15+j.val))) ∧
    (∀ k, CircleMap.CanonPoint (Relation.arrayAt sem.z k)) ∧
    CircleMap.widePoint (Relation.arrayAt sem.z ⟨0,by scalar_tac⟩) =
      (R0P.SemSource.circleSample0 (causalBlock H mpub (codecModelBytes proof)
        (Parser.abstractPackedParsed proof source) 25)).val ∧
    CircleMap.widePoint (Relation.arrayAt sem.z ⟨1,by scalar_tac⟩) =
      (R0P.SemSource.circleSample1 (causalBlock H mpub (codecModelBytes proof)
        (Parser.abstractPackedParsed proof source) 26)).val
```

## AspisRefine.Messages.DigFact_preparedAlignment

`docs/research/future-version/lean/refine/AspisDigPreparedAlignment.lean:16`

```lean
theorem DigFact_preparedAlignment
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse) :
    Join.DigFact_preparedAlignment
```

## AspisRefine.Messages.prepared_new_scalar_fields

`docs/research/future-version/lean/refine/AspisDigPreparedScalarFields.lean:8`

```lean
theorem prepared_new_scalar_fields (H : Oracle) (sem : r1_semantic.Verified Unit)
    (v : verifier.View) (scratch g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (p : verifier.Prepared)
    (h : verifier.Prepared.new (dig H) sem v () scratch = .ok (.Ok p,g)) :
    ∃ out : Relation.PreparedSamples,
      Relation.preparedSamples (dig H) sem v () = .ok (.Ok out) ∧
      p.kappa = out.kappa ∧ p.alpha = Array.make 2#usize [out.alpha0,out.alpha1]
```

## AspisRefine.Messages.prepared_samples_causal_values

`docs/research/future-version/lean/refine/AspisDigPreparedScalarValues.lean:14`

```lean
theorem prepared_samples_causal_values
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit) (out : Relation.PreparedSamples)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hsource : Parser.packedBufferedParsePath proof source)
    (hsem : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem))
    (h : Relation.preparedSamples (dig H) sem source.1 () = .ok (.Ok out)) :
    absE out.kappa = R0C.ModuloField.ordinary (causalBlock H mpub (codecModelBytes proof)
      (Parser.abstractPackedParsed proof source) 28) ∧
    absE out.alpha0 = R0C.ModuloField.ordinary (causalBlock H mpub (codecModelBytes proof)
      (Parser.abstractPackedParsed proof source) 29) ∧
    absE out.alpha1 = R0C.ModuloField.ordinary (causalBlock H mpub (codecModelBytes proof)
      (Parser.abstractPackedParsed proof source) 30)
```

## AspisRefine.SemanticTranscript.recordBlock_fold

`docs/research/future-version/lean/refine/AspisDigRecordValues.lean:14`

```lean
theorem recordBlock_fold (H : Oracle) (p : r1_wire.Prefix) (t : T)
    (n : Nat) (hn : n ≤ 27) :
    recordBlock H p (byteRow n) ((rowList n).foldl (prefixStep H p) t) =
      recordChallenge H p n (FinalRows.stateOfBytes t.state)
```

## AspisRefine.SemanticTranscript.begin_round_prefix

`docs/research/future-version/lean/refine/AspisDigRecordValues.lean:22`

```lean
theorem begin_round_prefix (j : Fin 10) :
    beginRows ++ roundRows.take j.val = rowList (15+j.val)
```

## AspisRefine.SemanticTranscript.begin_rounds

`docs/research/future-version/lean/refine/AspisDigRecordValues.lean:26`

```lean
theorem begin_rounds : beginRows ++ roundRows = rowList 25
```

## AspisRefine.SemanticTranscript.begin_rounds_first

`docs/research/future-version/lean/refine/AspisDigRecordValues.lean:28`

```lean
theorem begin_rounds_first : beginRows ++ roundRows ++ [25#u8] = rowList 26
```

## AspisRefine.SemanticTranscript.verify_finish_values

`docs/research/future-version/lean/refine/AspisDigSemanticFinishValues.lean:16`

```lean
theorem verify_finish_values
    (contract : AspisContracts.CoreOptionResultCombinators.unwrapOrElse) (H : Oracle)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (p : r1_wire.Prefix) (t : T)
    (challenges : aspis_core.state_only_prefix.r0.Challenges)
    (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_finish_unobserved (dig H) pub p t challenges = .ok (.Ok sem)) :
    (∀ j, CanonQM31 (Relation.arrayAt sem.alpha j)) ∧
    (∀ j, absQM31 (Relation.arrayAt sem.alpha j) = R0P.SemSource.qm31Sample
      (recordBlock H p (byteRow (15+j.val)) ((roundRows.take j.val).foldl (prefixStep H p) t))) ∧
    (∀ k, CircleMap.CanonPoint (Relation.arrayAt sem.z k)) ∧
    CircleMap.widePoint (Relation.arrayAt sem.z ⟨0,by scalar_tac⟩) =
      (CircleMap.selectedSample .First (recordBlock H p 25#u8 (roundRows.foldl (prefixStep H p) t))).val ∧
    CircleMap.widePoint (Relation.arrayAt sem.z ⟨1,by scalar_tac⟩) =
      (CircleMap.selectedSample .Second (recordBlock H p 26#u8
        (prefixStep H p (roundRows.foldl (prefixStep H p) t) 25#u8))).val
```

## AspisRefine.SemanticTranscript.semantic_round_values

`docs/research/future-version/lean/refine/AspisDigSemanticRoundValues.lean:13`

```lean
theorem semantic_round_values (H : Oracle) (p : r1_wire.Prefix)
    (t out : T) (alpha alpha' : Array aspis_core.field.QM31 10#usize)
    (running running' : aspis_core.field.QM31) (round : Usize)
    (h : r1_semantic.semantic_round (dig H) p t alpha running round =
      .ok (.Ok (running',alpha',out))) :
    ∃ q : aspis_core.field.QM31,
      CanonQM31 q ∧
      absQM31 q = R0P.SemSource.qm31Sample
        (recordBlock H p (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) t) ∧
      Array.update alpha round q = .ok alpha'
```

## AspisRefine.SemanticTranscript.semantic_rounds_values

`docs/research/future-version/lean/refine/AspisDigSemanticRoundsValues.lean:14`

```lean
theorem semantic_rounds_values (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (running : aspis_core.field.QM31) (alpha : Array aspis_core.field.QM31 10#usize)
    (h : r1_semantic.semantic_rounds (dig H) p t = .ok (.Ok (running,alpha,out))) :
    (∀ j, CanonQM31 (Relation.arrayAt alpha j)) ∧
    (∀ j, absQM31 (Relation.arrayAt alpha j) = R0P.SemSource.qm31Sample
      (recordBlock H p (byteRow (15+j.val))
        ((roundRows.take j.val).foldl (prefixStep H p) t)))
```

## AspisRefine.SemanticTranscript.semantic_success_value

`docs/research/future-version/lean/refine/AspisDigSemanticSampleValues.lean:16`

```lean
theorem semantic_success_value (H : Oracle) (self out : T)
    (record : r1_wire.ValidatedRecord) (q : aspis_core.field.QM31)
    (h : r1_wire.SemanticTranscript.semantic_validated (dig H) self record =
      .ok (.Ok q,out)) :
    CanonQM31 q ∧ absQM31 q = R0P.SemSource.qm31Sample
      (step H (H (RawTranscriptFrameBytes.absorb (FinalRows.stateOfBytes self.state)
        record.row.val (codecModelBytes record.framed)))).1
```

## AspisRefine.SemanticTranscript.verified_values

`docs/research/future-version/lean/refine/AspisDigVerifiedValues.lean:19`

```lean
theorem verified_values
    (contract : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (bytes : Slice U8) (sem : r1_semantic.Verified Unit)
    (hpublic : Semantic.absPublic pub = .ok (some mpub))
    (h : r1_semantic.verify_unobserved (dig H) pub bytes () = .ok (.Ok sem)) :
    ∃ p : r1_wire.Prefix,
      r1_wire.Prefix.parse bytes = .ok (.Ok p) ∧
      (∀ j, CanonQM31 (Relation.arrayAt sem.alpha j)) ∧
      (∀ j, absQM31 (Relation.arrayAt sem.alpha j) = R0P.SemSource.qm31Sample
        (recordChallenge H p (15+j.val)
          (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (FinalRows.stateOfBytes p.c1_root))))) ∧
      (∀ k, CircleMap.CanonPoint (Relation.arrayAt sem.z k)) ∧
      CircleMap.widePoint (Relation.arrayAt sem.z ⟨0,by scalar_tac⟩) =
        (CircleMap.selectedSample .First (recordChallenge H p 25
          (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (FinalRows.stateOfBytes p.c1_root))))).val ∧
      CircleMap.widePoint (Relation.arrayAt sem.z ⟨1,by scalar_tac⟩) =
        (CircleMap.selectedSample .Second (recordChallenge H p 26
          (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (FinalRows.stateOfBytes p.c1_root))))).val
```
