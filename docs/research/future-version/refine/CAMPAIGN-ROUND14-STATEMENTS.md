# Round 14 full statements

Namespace: `AspisCampaign.SemanticCode`. Exact source declarations below; namespace imports and all data definitions are in the linked files. The final joint audit prints fully qualified elaborated types for every public theorem. All are dependencies of ONE reached-caller prefix deliverable.

## `reached_beginTail12`

[AspisCampaignReachedBegin12.lean:13](../lean/refine/AspisCampaignReachedBegin12.lean#L13). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_beginTail12 (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript13 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val11 : aspis_core.field.QM31)
    (val12 : aspis_core.field.QM31)
    (index_mut_back8 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize)
    (ht : transcript13 = reachedState H «prefix» initial 13)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩) :
    beginTail12Source (dig J) «prefix» transcript13 val val1 val2 val11 val12 index_mut_back8 =
      beginTail12Source (dig H) «prefix» transcript13 val val1 val2 val11 val12 index_mut_back8
```

## `reached_beginTail3`

[AspisCampaignReachedBegin3.lean:14](../lean/refine/AspisCampaignReachedBegin3.lean#L14). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_beginTail3 (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript3 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (ht : transcript3 = reachedState H «prefix» initial 3)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩) :
    beginTail3Source (dig J) «prefix» transcript3 val val1 val2 =
      beginTail3Source (dig H) «prefix» transcript3 val val1 val2
```

## `reached_beginTail6`

[AspisCampaignReachedBegin6.lean:14](../lean/refine/AspisCampaignReachedBegin6.lean#L14). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_beginTail6 (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript7 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val5 : aspis_core.field.QM31)
    (val6 : aspis_core.field.QM31)
    (index_mut_back2 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize)
    (ht : transcript7 = reachedState H «prefix» initial 7)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩) :
    beginTail6Source (dig J) «prefix» transcript7 val val1 val2 val5 val6 index_mut_back2 =
      beginTail6Source (dig H) «prefix» transcript7 val val1 val2 val5 val6 index_mut_back2
```

## `reached_beginTail9`

[AspisCampaignReachedBegin9.lean:13](../lean/refine/AspisCampaignReachedBegin9.lean#L13). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_beginTail9 (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript10 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val8 : aspis_core.field.QM31)
    (val9 : aspis_core.field.QM31)
    (index_mut_back5 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize)
    (ht : transcript10 = reachedState H «prefix» initial 10)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩) :
    beginTail9Source (dig J) «prefix» transcript10 val val1 val2 val8 val9 index_mut_back5 =
      beginTail9Source (dig H) «prefix» transcript10 val val1 val2 val8 val9 index_mut_back5
```

## `reached_beginHead`

[AspisCampaignReachedBeginHead.lean:14](../lean/refine/AspisCampaignReachedBeginHead.lean#L14). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_beginHead (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript : SemanticTranscript.T)
    (ht : transcript = reachedState H «prefix» initial 0)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩) :
    beginHeadSource (dig J) «prefix» transcript  =
      beginHeadSource (dig H) «prefix» transcript
```

## `caller_done_replay`

[AspisCampaignReachedCaller.lean:17](../lean/refine/AspisCampaignReachedCaller.lean#L17). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
private theorem caller_done_replay {α : Type} (H J : Oracle) (a : α) :
    eval J (DigCode.done a).program = eval H (DigCode.done a).program
```

## `semanticOpeningCode_source`

[AspisCampaignReachedCaller.lean:49](../lean/refine/AspisCampaignReachedCaller.lean#L49). Exact local source-helper/cut equation, retaining complete Result outcomes; this equation alone is not the final campaign refinement.

```lean
theorem semanticOpeningCode_source (inst : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (hook : verifier.candidate.one_tx.Hook)
    (source : verifier.View × r1_wire.Prefix) :
    (semanticOpeningCode pub hook source).run inst = semanticOpeningPrefix inst pub hook source
```

## `reached_caller_cut`

[AspisCampaignReachedCaller.lean:63](../lean/refine/AspisCampaignReachedCaller.lean#L63). Exact local source-helper/cut equation, retaining complete Result outcomes; this equation alone is not the final campaign refinement.

```lean
theorem reached_caller_cut (inst : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (hook : verifier.candidate.one_tx.Hook)
    (source : verifier.View × r1_wire.Prefix)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    Parser.preparePackedAfterPrefix inst pub () hook g source = (do
      let r ← semanticOpeningPrefix inst pub hook source
      match r with
      | .Err e => .ok (.Err e,g)
      | .Ok (sem,opening) => afterOpening inst sem source.1 g opening)
```

## `reached_caller_model_prefix_replay`

[AspisCampaignReachedCaller.lean:92](../lean/refine/AspisCampaignReachedCaller.lean#L92). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_caller_model_prefix_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source)
    (hook : verifier.candidate.one_tx.Hook) (H : Oracle) :
    let J := replayOracle (SourceObservations.modelRun D input H).1
    eval J (semanticOpeningCode pub hook source).program =
        eval H (semanticOpeningCode pub hook source).program ∧
      semanticOpeningPrefix (dig J) pub hook source =
        semanticOpeningPrefix (dig H) pub hook source ∧
      SourceObservations.modelRun D input J = SourceObservations.modelRun D input H
```

## `reached_code_begin12`

[AspisCampaignReachedCodeBegin12.lean:14](../lean/refine/AspisCampaignReachedCodeBegin12.lean#L14). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_code_begin12 (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript13 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val11 : aspis_core.field.QM31)
    (val12 : aspis_core.field.QM31)
    (index_mut_back8 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize)
    (ht : transcript13 = reachedState H «prefix» initial 13)
    (hs : ∀ n, n ≤ 26 →
      eval J (semanticValidated (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩).program =
      eval H (semanticValidated (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩).program) :
    eval J (beginTail12 «prefix» transcript13 val val1 val2 val11 val12 index_mut_back8).program =
      eval H (beginTail12 «prefix» transcript13 val val1 val2 val11 val12 index_mut_back8).program
```

## `reached_code_begin3`

[AspisCampaignReachedCodeBegin3.lean:14](../lean/refine/AspisCampaignReachedCodeBegin3.lean#L14). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_code_begin3 (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript3 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (ht : transcript3 = reachedState H «prefix» initial 3)
    (hs : ∀ n, n ≤ 26 →
      eval J (semanticValidated (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩).program =
      eval H (semanticValidated (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩).program) :
    eval J (beginTail3 «prefix» transcript3 val val1 val2).program =
      eval H (beginTail3 «prefix» transcript3 val val1 val2).program
```

## `reached_code_begin6`

[AspisCampaignReachedCodeBegin6.lean:14](../lean/refine/AspisCampaignReachedCodeBegin6.lean#L14). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_code_begin6 (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript7 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val5 : aspis_core.field.QM31)
    (val6 : aspis_core.field.QM31)
    (index_mut_back2 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize)
    (ht : transcript7 = reachedState H «prefix» initial 7)
    (hs : ∀ n, n ≤ 26 →
      eval J (semanticValidated (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩).program =
      eval H (semanticValidated (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩).program) :
    eval J (beginTail6 «prefix» transcript7 val val1 val2 val5 val6 index_mut_back2).program =
      eval H (beginTail6 «prefix» transcript7 val val1 val2 val5 val6 index_mut_back2).program
```

## `reached_code_begin9`

[AspisCampaignReachedCodeBegin9.lean:14](../lean/refine/AspisCampaignReachedCodeBegin9.lean#L14). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_code_begin9 (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript10 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val8 : aspis_core.field.QM31)
    (val9 : aspis_core.field.QM31)
    (index_mut_back5 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize)
    (ht : transcript10 = reachedState H «prefix» initial 10)
    (hs : ∀ n, n ≤ 26 →
      eval J (semanticValidated (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩).program =
      eval H (semanticValidated (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩).program) :
    eval J (beginTail9 «prefix» transcript10 val val1 val2 val8 val9 index_mut_back5).program =
      eval H (beginTail9 «prefix» transcript10 val val1 val2 val8 val9 index_mut_back5).program
```

## `reached_code_beginHead`

[AspisCampaignReachedCodeBeginHead.lean:14](../lean/refine/AspisCampaignReachedCodeBeginHead.lean#L14). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_code_beginHead (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript : SemanticTranscript.T)
    (ht : transcript = reachedState H «prefix» initial 0)
    (hs : ∀ n, n ≤ 26 →
      eval J (semanticValidated (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩).program =
      eval H (semanticValidated (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩).program) :
    eval J (beginSemantic «prefix» transcript ).program =
      eval H (beginSemantic «prefix» transcript ).program
```

## `reached_code_finish`

[AspisCampaignReachedCodeFinish.lean:14](../lean/refine/AspisCampaignReachedCodeFinish.lean#L14). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_code_finish (H J : Oracle) (initial : State) (pub : SourcePublic)
    (p : r1_wire.Prefix) (ch : aspis_core.state_only_prefix.r0.Challenges)
    (hs : ∀ n, n ≤ 26 →
      eval J (semanticValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program =
      eval H (semanticValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program)
    (hc : ∀ n, n ≤ 26 →
      eval J (circleValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program =
      eval H (circleValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program) :
    eval J (semanticFinish pub p (reachedState H p initial 15) ch).program =
      eval H (semanticFinish pub p (reachedState H p initial 15) ch).program
```

## `replay_done`

[AspisCampaignReachedCodeOpening.lean:12](../lean/refine/AspisCampaignReachedCodeOpening.lean#L12). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
private theorem replay_done {α : Type} (H J : Oracle) (a : α) :
    eval J (DigCode.done a).program = eval H (DigCode.done a).program
```

## `reached_code_opening_model_replay`

[AspisCampaignReachedCodeOpening.lean:17](../lean/refine/AspisCampaignReachedCodeOpening.lean#L17). Local same-model-log replay or frame result at the stated carrier/caller cut; consumed by the final composition. Its exact domain and local success/index premises appear below.

```lean
theorem reached_code_opening_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle)
    (sem : r1_semantic.Verified Unit)
    (hsem : Parser.semanticAfterPrefix (dig H) pub () source.2 = .ok (.Ok sem)) :
    AspisV8R19.MemoizedProgramLaw.eval (replayOracle (SourceObservations.modelRun D input H).1)
        (openingCode sem source.1).program =
      AspisV8R19.MemoizedProgramLaw.eval H (openingCode sem source.1).program
```

## `code_public_log`

[AspisCampaignReachedCodePublic.lean:13](../lean/refine/AspisCampaignReachedCodePublic.lean#L13). Local same-model-log replay or frame result at the stated carrier/caller cut; consumed by the final composition. Its exact domain and local success/index premises appear below.

```lean
theorem code_public_log (H : Oracle) (pub : SourcePublic) (mpub : Semantic.ModelPublic)
    (root : DigestBytes) (hpub : Semantic.absPublic pub = .ok (some mpub)) :
    eval H (publicTranscript pub () root).program =
      let q := RawTranscriptFrameBytes.publicInit mpub.pubBytes (FinalRows.stateOfBytes root)
      ([(q,H q)],.ok (.Ok (⟨bytesOf (H q),(),0#u8⟩ : SemanticTranscript.T)))
```

## `reached_code_round`

[AspisCampaignReachedCodeRound.lean:14](../lean/refine/AspisCampaignReachedCodeRound.lean#L14). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_code_round (H J : Oracle) (initial : State) (p : r1_wire.Prefix)
    (t : SemanticTranscript.T) (alpha : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : Usize) (hr : round.val < 10)
    (ht : t = reachedState H p initial (15+round.val))
    (hs : ∀ n, n ≤ 26 →
      eval J (semanticValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program =
      eval H (semanticValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program) :
    eval J (semanticRound p t alpha running round).program =
      eval H (semanticRound p t alpha running round).program
```

## `reached_code_rounds`

[AspisCampaignReachedCodeRounds.lean:15](../lean/refine/AspisCampaignReachedCodeRounds.lean#L15). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_code_rounds (H J : Oracle) (initial : State) (p : r1_wire.Prefix)
    (t : SemanticTranscript.T) (ht : t = reachedState H p initial 15)
    (hs : ∀ n, n ≤ 26 →
      eval J (semanticValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program =
      eval H (semanticValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program) :
    eval J (semanticRounds p t).program = eval H (semanticRounds p t).program
```

## `pure_code_replay`

[AspisCampaignReachedCodeSampler.lean:15](../lean/refine/AspisCampaignReachedCodeSampler.lean#L15). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem pure_code_replay {α : Type} (H J : Oracle) (r : Result α) :
    eval J (DigCode.ofResult r).program = eval H (DigCode.ofResult r).program
```

## `code_sampler_replay`

[AspisCampaignReachedCodeSampler.lean:31](../lean/refine/AspisCampaignReachedCodeSampler.lean#L31). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem code_sampler_replay (H J : Oracle) (t : SemanticTranscript.T)
    (vr : r1_wire.ValidatedRecord)
    (hb : eval J (SemanticTranscript.sample_block_validated t vr.row vr.framed).program =
      eval H (SemanticTranscript.sample_block_validated t vr.row vr.framed).program) :
    eval J (semanticValidated t vr).program = eval H (semanticValidated t vr).program ∧
    eval J (circleValidated t vr).program = eval H (circleValidated t vr).program
```

## `reached_code_samplers`

[AspisCampaignReachedCodeSampler.lean:69](../lean/refine/AspisCampaignReachedCodeSampler.lean#L69). Local same-model-log replay or frame result at the stated carrier/caller cut; consumed by the final composition. Its exact domain and local success/index premises appear below.

```lean
theorem reached_code_samplers
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle) :
    ∃ mpub, Semantic.absPublic pub = .ok (some mpub) ∧
      let initial := H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
        (Messages.rootState (codecModelBytes proof)))
      let J := replayOracle (SourceObservations.modelRun D input H).1
      ∀ n, n ≤ 26 →
        let t := reachedState H source.2 initial n
        let vr : r1_wire.ValidatedRecord :=
          ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt source.2 (SemanticTranscript.byteRow n)⟩
        eval J (semanticValidated t vr).program = eval H (semanticValidated t vr).program ∧
        eval J (circleValidated t vr).program = eval H (circleValidated t vr).program
```

## `reached_code_semantic_model_replay`

[AspisCampaignReachedCodeSemantic.lean:13](../lean/refine/AspisCampaignReachedCodeSemantic.lean#L13). Local same-model-log replay or frame result at the stated carrier/caller cut; consumed by the final composition. Its exact domain and local success/index premises appear below.

```lean
theorem reached_code_semantic_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle) :
    eval (replayOracle (SourceObservations.modelRun D input H).1)
        (afterPrefixCode pub () source.2).program =
      eval H (afterPrefixCode pub () source.2).program
```

## `reached_finish`

[AspisCampaignReachedFinish.lean:14](../lean/refine/AspisCampaignReachedFinish.lean#L14). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_finish (H J : Oracle) (initial : State) (pub : SourcePublic)
    (p : r1_wire.Prefix) (ch : aspis_core.state_only_prefix.r0.Challenges)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩)
    (hc : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.circle_validated (dig J) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.circle_validated (dig H) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩) :
    r1_semantic.verify_finish_unobserved (dig J) pub p (reachedState H p initial 15) ch =
      r1_semantic.verify_finish_unobserved (dig H) pub p (reachedState H p initial 15) ch
```

## `code_pure_ok`

[AspisCampaignReachedLogBind.lean:15](../lean/refine/AspisCampaignReachedLogBind.lean#L15). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem code_pure_ok {α : Type} (a : α) : DigCode.ofResult (.ok a) = .done a
```

## `code_bind_done`

[AspisCampaignReachedLogBind.lean:17](../lean/refine/AspisCampaignReachedLogBind.lean#L17). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem code_bind_done {α β : Type} (a : α) (k : α → DigCode β) :
    (DigCode.done a).bind k = k a
```

## `reached_eval_bind`

[AspisCampaignReachedLogBind.lean:22](../lean/refine/AspisCampaignReachedLogBind.lean#L22). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_eval_bind {α β : Type} (H J : Oracle) (p : DigCode α)
    (k : α → DigCode β)
    (hp : eval J p.program = eval H p.program)
    (hk : ∀ a, p.run (dig H) = .ok a →
      eval J (k a).program = eval H (k a).program) :
    eval J (p.bind k).program = eval H (p.bind k).program
```

## `reached_eval_pure`

[AspisCampaignReachedLogBind.lean:52](../lean/refine/AspisCampaignReachedLogBind.lean#L52). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_eval_pure {α β : Type} (H J : Oracle) (m : Result α)
    (k : α → DigCode β)
    (hk : ∀ a, m = .ok a → eval J (k a).program = eval H (k a).program) :
    eval J ((DigCode.ofResult m).bind k).program =
      eval H ((DigCode.ofResult m).bind k).program
```

## `openingCode_source`

[AspisCampaignReachedOpeningCode.lean:28](../lean/refine/AspisCampaignReachedOpeningCode.lean#L28). Exact local source-helper/cut equation, retaining complete Result outcomes; this equation alone is not the final campaign refinement.

```lean
theorem openingCode_source (inst : aspis_core.digest.Digest32 Unit)
    (sem : r1_semantic.Verified Unit) (v : verifier.View) :
    (openingCode sem v).run inst = openingPrefix inst sem v
```

## `second_alpha_code_payload`

[AspisCampaignReachedOpeningCode.lean:59](../lean/refine/AspisCampaignReachedOpeningCode.lean#L59). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem second_alpha_code_payload (t : Transcript.T) (v : verifier.View)
    (root : DigestBytes) (hv : v.variant = .S2) (hroot : v.folded_root = some root)
    (hlen : v.round1.val.length ≤ 224) :
    ∃ payload : Slice U8, secondAlpha t v = Transcript.scalar t 30#u8 payload false ∧
      payload.val = root.val ++ v.round1.val
```

## `prepared_opening_cut`

[AspisCampaignReachedOpeningCut.lean:78](../lean/refine/AspisCampaignReachedOpeningCut.lean#L78). Exact local source-helper/cut equation, retaining complete Result outcomes; this equation alone is not the final campaign refinement.

```lean
theorem prepared_opening_cut (inst : aspis_core.digest.Digest32 Unit)
    (sem : r1_semantic.Verified Unit) (v : verifier.View)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    verifier.Prepared.new inst sem v () g =
      (openingPrefix inst sem v >>= afterOpening inst sem v g)
```

## `reached_opening_model_replay`

[AspisCampaignReachedOpeningReplay.lean:13](../lean/refine/AspisCampaignReachedOpeningReplay.lean#L13). Local same-model-log replay or frame result at the stated carrier/caller cut; consumed by the final composition. Its exact domain and local success/index premises appear below.

```lean
theorem reached_opening_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle)
    (sem : r1_semantic.Verified Unit)
    (hsem : Parser.semanticAfterPrefix (dig H) pub () source.2 = .ok (.Ok sem)) :
    openingPrefix (dig (replayOracle (SourceObservations.modelRun D input H).1)) sem source.1 =
      openingPrefix (dig H) sem source.1
```

## `reached_round`

[AspisCampaignReachedRound.lean:14](../lean/refine/AspisCampaignReachedRound.lean#L14). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_round (H J : Oracle) (initial : State) (p : r1_wire.Prefix)
    (t : SemanticTranscript.T) (alpha : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : Usize) (hr : round.val < 10)
    (ht : t = reachedState H p initial (15+round.val))
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩) :
    r1_semantic.semantic_round (dig J) p t alpha running round =
      r1_semantic.semantic_round (dig H) p t alpha running round
```

## `reached_round_next`

[AspisCampaignReachedRound.lean:56](../lean/refine/AspisCampaignReachedRound.lean#L56). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_round_next (H : Oracle) (initial : State) (p : r1_wire.Prefix)
    (t : SemanticTranscript.T) (alpha alpha' : Array aspis_core.field.QM31 10#usize)
    (running running' : aspis_core.field.QM31) (round : Usize) (hr : round.val < 10)
    (ht : t = reachedState H p initial (15+round.val)) (out : SemanticTranscript.T)
    (h : r1_semantic.semantic_round (dig H) p t alpha running round =
      .ok (.Ok (running',alpha',out))) :
    out = reachedState H p initial (15+round.val+1)
```

## `reached_rounds`

[AspisCampaignReachedRounds.lean:14](../lean/refine/AspisCampaignReachedRounds.lean#L14). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_rounds (H J : Oracle) (initial : State) (p : r1_wire.Prefix)
    (t : SemanticTranscript.T) (ht : t = reachedState H p initial 15)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩) :
    r1_semantic.semantic_rounds (dig J) p t = r1_semantic.semantic_rounds (dig H) p t
```

## `reached_bind`

[AspisCampaignReachedSampler.lean:14](../lean/refine/AspisCampaignReachedSampler.lean#L14). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_bind {α β : Type} (m : Result α) (f g : α → Result β)
    (h : ∀ a, m = .ok a → f a = g a) :
    (m >>= f) = (m >>= g)
```

## `reached_next`

[AspisCampaignReachedSampler.lean:32](../lean/refine/AspisCampaignReachedSampler.lean#L32). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_next (H : Oracle) (p : r1_wire.Prefix) (initial : State)
    (n : Nat) (hn : n ≤ 26) :
    SemanticTranscript.next H (reachedState H p initial n)
      (SemanticTranscript.byteRow n) (SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)) =
      reachedState H p initial (n+1)
```

## `reached_samplers`

[AspisCampaignReachedSampler.lean:51](../lean/refine/AspisCampaignReachedSampler.lean#L51). Local same-model-log replay or frame result at the stated carrier/caller cut; consumed by the final composition. Its exact domain and local success/index premises appear below.

```lean
theorem reached_samplers
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle) :
    ∃ mpub, Semantic.absPublic pub = .ok (some mpub) ∧
      let initial := H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
        (Messages.rootState (codecModelBytes proof)))
      let J := replayOracle (SourceObservations.modelRun D input H).1
      ∀ n, n ≤ 26 →
        let t := reachedState H source.2 initial n
        let vr : r1_wire.ValidatedRecord :=
          ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt source.2 (SemanticTranscript.byteRow n)⟩
        r1_wire.SemanticTranscript.semantic_validated (dig J) t vr =
          r1_wire.SemanticTranscript.semantic_validated (dig H) t vr ∧
        r1_wire.SemanticTranscript.circle_validated (dig J) t vr =
          r1_wire.SemanticTranscript.circle_validated (dig H) t vr
```

## `reached_begin`

[AspisCampaignReachedSchedule.lean:14](../lean/refine/AspisCampaignReachedSchedule.lean#L14). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_begin (H J : Oracle) (initial : State) (p : r1_wire.Prefix)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩) :
    r1_wire.begin (dig J) p (reachedState H p initial 0) =
      r1_wire.begin (dig H) p (reachedState H p initial 0)
```

## `reached_prefix_step`

[AspisCampaignReachedSchedule.lean:25](../lean/refine/AspisCampaignReachedSchedule.lean#L25). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_prefix_step (H : Oracle) (p : r1_wire.Prefix) (initial : State)
    (row : U8) (hn : row.val ≤ 26) :
    SemanticTranscript.prefixStep H p (reachedState H p initial row.val) row =
      reachedState H p initial (row.val+1)
```

## `reached_fold`

[AspisCampaignReachedSchedule.lean:36](../lean/refine/AspisCampaignReachedSchedule.lean#L36). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_fold (H : Oracle) (p : r1_wire.Prefix) (initial : State)
    (n : Nat) (hn : n ≤ 27) :
    (SemanticTranscript.rowList n).foldl (SemanticTranscript.prefixStep H p)
      (reachedState H p initial 0) = reachedState H p initial n
```

## `reached_begin_next`

[AspisCampaignReachedSchedule.lean:48](../lean/refine/AspisCampaignReachedSchedule.lean#L48). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_begin_next (H : Oracle) (initial : State) (p : r1_wire.Prefix)
    (out : SemanticTranscript.T) (ch : aspis_core.state_only_prefix.r0.Challenges)
    (h : r1_wire.begin (dig H) p (reachedState H p initial 0) = .ok (.Ok ch,out)) :
    out = reachedState H p initial 15
```

## `reached_rounds_next`

[AspisCampaignReachedSchedule.lean:56](../lean/refine/AspisCampaignReachedSchedule.lean#L56). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem reached_rounds_next (H : Oracle) (initial : State) (p : r1_wire.Prefix)
    (out : SemanticTranscript.T) (running : aspis_core.field.QM31)
    (alpha : Array aspis_core.field.QM31 10#usize)
    (h : r1_semantic.semantic_rounds (dig H) p (reachedState H p initial 15) =
      .ok (.Ok (running,alpha,out))) :
    out = reachedState H p initial 25
```

## `reached_semantic_model_replay`

[AspisCampaignReachedSemantic.lean:16](../lean/refine/AspisCampaignReachedSemantic.lean#L16). Local same-model-log replay or frame result at the stated carrier/caller cut; consumed by the final composition. Its exact domain and local success/index premises appear below.

```lean
theorem reached_semantic_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle) :
    Parser.semanticAfterPrefix (dig (replayOracle (SourceObservations.modelRun D input H).1)) pub () source.2 =
      Parser.semanticAfterPrefix (dig H) pub () source.2
```

## `buffer_front_cut`

[AspisCampaignReachedVerifierPrefix.lean:77](../lean/refine/AspisCampaignReachedVerifierPrefix.lean#L77). Exact local source-helper/cut equation, retaining complete Result outcomes; this equation alone is not the final campaign refinement.

```lean
theorem buffer_front_cut (proof : Slice U8) (scratch : alloc.vec.Vec U8)
    (source : verifier.View × r1_wire.Prefix)
    (cut : packedAllocatedParsePath proof scratch source) :
    bufferFront proof scratch = .ok (.Ok source)
```

## `caller_front_success_cut`

[AspisCampaignReachedVerifierPrefix.lean:129](../lean/refine/AspisCampaignReachedVerifierPrefix.lean#L129). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
theorem caller_front_success_cut
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (pub : SourcePublic) (proof : Slice U8) (input : OraclePortStoredExperimentC4.Input)
    (image : Stage2.InputImage pub proof input) (source : verifier.View × r1_wire.Prefix)
    (h : callerFront proof = .ok (.Ok source)) :
    ∃ scratch, packedAllocatedParsePath proof scratch source
```

## `callerCode_source`

[AspisCampaignReachedVerifierPrefix.lean:176](../lean/refine/AspisCampaignReachedVerifierPrefix.lean#L176). Exact local source-helper/cut equation, retaining complete Result outcomes; this equation alone is not the final campaign refinement.

```lean
theorem callerCode_source (inst : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook) :
    (callerCode pub proof hook).run inst = callerPrefix inst pub proof hook
```

## `full_done_replay`

[AspisCampaignReachedVerifierPrefix.lean:185](../lean/refine/AspisCampaignReachedVerifierPrefix.lean#L185). Generic compositional or state helper. Local transition/replay antecedents are discharged at reached calls in the final composition; this helper alone does not establish whole-verifier refinement.

```lean
private theorem full_done_replay {α : Type} (H J : Oracle) (a : α) :
    eval J (DigCode.done a).program = eval H (DigCode.done a).program
```

## `caller_prefix_source_cut`

[AspisCampaignReachedVerifierPrefix.lean:190](../lean/refine/AspisCampaignReachedVerifierPrefix.lean#L190). Exact local source-helper/cut equation, retaining complete Result outcomes; this equation alone is not the final campaign refinement.

```lean
theorem caller_prefix_source_cut
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (inst : aspis_core.digest.Digest32 Unit) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input) (image : Stage2.InputImage pub proof input)
    (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    verifier.candidate.one_tx.prepare_packed inst pub proof () hook g = (do
      let r ← callerPrefix inst pub proof hook
      match r with
      | .Err e => .ok (.Err e,g)
      | .Ok (v,sem,opening) => afterOpening inst sem v g opening)
```

## `reached_verifier_model_prefix_replay`

[AspisCampaignReachedVerifierPrefix.lean:234](../lean/refine/AspisCampaignReachedVerifierPrefix.lean#L234). Scoped source-prefix/model-log refinement for every admitted model-image input and every oracle outcome; includes exact emitted prepare_packed factorisation. Query/rho coverage, input totality outside InputImage, and the joined campaign theorem remain open.

```lean
theorem reached_verifier_model_prefix_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (admitted : PackedCallerAdmitted proof)
    (image : Stage2.InputImage pub proof input)
    (hook : verifier.candidate.one_tx.Hook) (H : Oracle) :
    let J := replayOracle (SourceObservations.modelRun D input H).1
    eval J (callerCode pub proof hook).program = eval H (callerCode pub proof hook).program ∧
      callerPrefix (dig J) pub proof hook = callerPrefix (dig H) pub proof hook ∧
      SourceObservations.modelRun D input J = SourceObservations.modelRun D input H ∧
      ∀ g : Array aspis_core.field.wide_exact.WideExact 29#usize,
        verifier.candidate.one_tx.prepare_packed (dig H) pub proof () hook g = (do
          let r ← callerPrefix (dig H) pub proof hook
          match r with
          | .Err e => .ok (.Err e,g)
          | .Ok (v,sem,opening) => afterOpening (dig H) sem v g opening)
```
