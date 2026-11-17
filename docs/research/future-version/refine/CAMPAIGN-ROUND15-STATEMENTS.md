# CAMPAIGN Round 15 theorem statements

Status: target not yet established. All declarations are in `AspisCampaign.SemanticCode`. Fully elaborated `#check`, expanded boundary definitions/contracts, and `#print axioms` output are in the exit-0 audit receipt in `CAMPAIGN-ROUND15-COMPILES.json`. These are source statements, with no omitted hypotheses.

## caller_prefix_reached

`AspisCampaignQueryCaller.lean:17` — Local source reachability.

Derives actual allocated parse cut, semantic success and opening result from the returned caller prefix. It does not assume allocation or parser success at the top.

```lean
theorem caller_prefix_reached
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (pub : SourcePublic) (proof : Slice U8) (input : OraclePortStoredExperimentC4.Input)
    (image : Stage2.InputImage pub proof input) (hook : verifier.candidate.one_tx.Hook)
    (H : Oracle) (v : verifier.View) (sem : r1_semantic.Verified Unit) (o : OpeningOut)
    (h : callerPrefix (dig H) pub proof hook = .ok (.Ok (v,sem,o))) :
    ∃ scratch source, Parser.packedAllocatedParsePath proof scratch source ∧
      source.1 = v ∧
      Parser.semanticAfterPrefix (dig H) pub () source.2 = .ok (.Ok sem) ∧
      openingPrefix (dig H) sem source.1 = .ok o
```

## callerQueryCode_source

`AspisCampaignQueryCaller.lean:97` — Local source reification.

Exact full reached prefix interpreter equality, including clean rejections, abort and divergence.

```lean
theorem callerQueryCode_source (inst : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook) :
    (callerQueryCode pub proof hook).run inst = callerQueryPrefix inst pub proof hook
```

## caller_query_source_cut

`AspisCampaignQueryCaller.lean:113` — Exact source factorization on InputImage.

Relates the actual emitted prepare_packed to the new prefix and its literal later continuation. Proves no continuation model coverage.

```lean
theorem caller_query_source_cut
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (inst : aspis_core.digest.Digest32 Unit) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input) (image : Stage2.InputImage pub proof input)
    (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    verifier.candidate.one_tx.prepare_packed inst pub proof () hook g =
      (callerQueryPrefix inst pub proof hook >>= afterCallerQuery inst g)
```

## opening_success_state

`AspisCampaignQueryOpeningState.lean:14` — Local source-to-model state refinement.

Conditional on actual local semantic/opening success; supplies the post-row-30 state. Its success premises are derived by caller_prefix_reached in the top theorem.

```lean
theorem opening_success_state
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit) (o : OpeningOut)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hsource : Parser.packedBufferedParsePath proof source)
    (hsem : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem))
    (h : openingPrefix (dig H) sem source.1 = .ok o) :
    o.2.2.2.2 = ⟨bytesOf (causalState H mpub (codecModelBytes proof)
      (Parser.abstractPackedParsed proof source) 31),()⟩
```

## queryRhoAtCode_source

`AspisCampaignQueryRhoCode.lean:49` — Local source reification.

Exact DigCode interpreter equality for the literal query/rho call spine, with outer failure and divergence.

```lean
theorem queryRhoAtCode_source (inst : aspis_core.digest.Digest32 Unit)
    (v : verifier.View) (t : Transcript.T) (row : U8) :
    (queryRhoAtCode v t row).run inst = queryRhoAt inst v t row
```

## queryRhoCode_source

`AspisCampaignQueryRhoCode.lean:68` — Local source reification.

Includes the literal fold-dependent row choice; no InputImage or success premise.

```lean
theorem queryRhoCode_source (inst : aspis_core.digest.Digest32 Unit)
    (v : verifier.View) (o : OpeningOut) :
    (queryRhoCode v o).run inst = queryRhoPrefix inst v o
```

## after_opening_query_rho_cut

`AspisCampaignQueryRhoCode.lean:94` — Exact source factorization.

All outcomes of afterOpening factor through queryRhoPrefix then the literal later continuation. No model coverage of that continuation.

```lean
theorem after_opening_query_rho_cut (inst : aspis_core.digest.Digest32 Unit)
    (sem : r1_semantic.Verified Unit) (v : verifier.View)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (o : OpeningOut) :
    afterOpening inst sem v g o =
      (queryRhoPrefix inst v o >>= afterQueryRho inst sem v g o)
```

## query_done_replay

`AspisCampaignQueryRhoReplay.lean:13` — Model helper.

Oracle-free done computations replay for every result carrier.

```lean
theorem query_done_replay {α : Type} (H J : Oracle) (a : α) :
    eval J (DigCode.done a).program = eval H (DigCode.done a).program := rfl

/-- Address coverage supplies recorded answers; evaluation preserves order,
repeated reads, pure failures and divergence. -/
theorem replay_of_row_keys {α : Type} (D : LiteralByteProtocol.Decoder)
    (input : OraclePortStoredExperimentC4.Input) (H : Oracle) (code : DigCode α)
    (n : Nat) (hn : n < 40)
    (keys : DigCode.trace H code = (eval H (AspisR33.chainR33 (AspisR33.pr D)
      input.stored H input.statement input.proof n).toProgram).1.map Prod.fst) :
    eval (replayOracle (SourceObservations.modelRun D input H).1) code.program = eval H code.program
```

## replay_of_row_keys

`AspisCampaignQueryRhoReplay.lean:18` — Log transport helper.

The local key equality is proved concretely for both new rows; recorded answers then yield complete ordered log/result replay, including repeated addresses.

```lean
theorem replay_of_row_keys {α : Type} (D : LiteralByteProtocol.Decoder)
    (input : OraclePortStoredExperimentC4.Input) (H : Oracle) (code : DigCode α)
    (n : Nat) (hn : n < 40)
    (keys : DigCode.trace H code = (eval H (AspisR33.chainR33 (AspisR33.pr D)
      input.stored H input.statement input.proof n).toProgram).1.map Prod.fst) :
    eval (replayOracle (SourceObservations.modelRun D input H).1) code.program = eval H code.program
```

## reached_query_rho_replay

`AspisCampaignQueryRhoReplay.lean:34` — Reached source-to-model-log replay.

Local hsem/hopen and parse cut are intermediate reachability, all discharged in the top theorem. The S1 queries_model equation supplies t5 on actual successful queries, and byte-behavior equations cover all reads and outcomes.

```lean
theorem reached_query_rho_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle)
    (sem : r1_semantic.Verified Unit)
    (hsem : Parser.semanticAfterPrefix (dig H) pub () source.2 = .ok (.Ok sem))
    (o : OpeningOut) (hopen : openingPrefix (dig H) sem source.1 = .ok o) :
    eval (replayOracle (SourceObservations.modelRun D input H).1)
      (queryRhoCode source.1 o).program = eval H (queryRhoCode source.1 o).program
```

## pairs_keys

`AspisCampaignQueryRows.lean:13` — Model helper.

Normalizes only the ordered request keys of the existing Operations.pairs schedule; proves no scanner arithmetic.

```lean
theorem pairs_keys (H : Oracle) (out : List State → List State → LiteralTranscript.Challenge)
    (n : Nat) (s : State) (bs xs : List State) :
    (eval H (Operations.pairs out n s bs xs)).1.map Prod.fst = Transcript.queryInputs H n s
```

## model_query_rho_keys

`AspisCampaignQueryRows.lean:24` — Model carrier schedule refinement.

Uses InputImage, actual erased messages and existing causal/query equations; normalizes model rows 31 and 32 on every verdict.

```lean
theorem model_query_rho_keys
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (image : Stage2.InputImage pub proof input) (H : Oracle) :
    ∃ mpub parsed, Semantic.absPublic pub = .ok (some mpub) ∧
      AspisOneTx.parseSummed (codecModelBytes proof) = some parsed ∧
      ∀ n, n = 31 ∨ n = 32 →
      (eval H (AspisR33.chainR33 (AspisR33.pr D) input.stored H
        input.statement input.proof n).toProgram).1.map Prod.fst =
        let s := if n = 31 then Messages.causalState H mpub (codecModelBytes proof) parsed 31
          else (Messages.queryTail H mpub (codecModelBytes proof) parsed).2
        let q := RawTranscriptFrameBytes.absorb s n (rowBytes (Messages.storedView (codecModelBytes proof) parsed) n)
        let a := H q
        q :: Transcript.queryInputs H (if n = 31 then 8 else 1) a
```

## reached_verifier_query_rho_model_replay

`AspisCampaignQueryVerifierPrefix.lean:14` — Reached source-to-model-log refinement.

The sole deliverable. On admitted InputImage inputs, the same complete model log reconstructs the ordered native prefix log and complete Result through query/rho on every outcome. The model run replays identically. Exact prepare_packed cut is included; later coverage, non-image domain and the campaign join are excluded.

```lean
theorem reached_verifier_query_rho_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (admitted : Parser.PackedCallerAdmitted proof)
    (image : Stage2.InputImage pub proof input)
    (hook : verifier.candidate.one_tx.Hook) (H : Oracle) :
    let J := replayOracle (SourceObservations.modelRun D input H).1
    eval J (callerQueryCode pub proof hook).program = eval H (callerQueryCode pub proof hook).program ∧
      callerQueryPrefix (dig J) pub proof hook = callerQueryPrefix (dig H) pub proof hook ∧
      SourceObservations.modelRun D input J = SourceObservations.modelRun D input H ∧
      ∀ g : Array aspis_core.field.wide_exact.WideExact 29#usize,
        verifier.candidate.one_tx.prepare_packed (dig H) pub proof () hook g =
          (callerQueryPrefix (dig H) pub proof hook >>= afterCallerQuery (dig H) g)
```
