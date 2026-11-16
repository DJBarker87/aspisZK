# Round 7 theorem statements

Source declarations below are the complete quantified statements. These are local decoder/source-helper results except `hfirst_oca_proved`, which instantiates the model FirstBatch endpoint at the exact guarded source caller. No composed security theorem is asserted.

## AspisFirstByteCells.lean

SHA-256 `23a1334e256c913ade46f8656d4403bc9be23e592f392c570bcb701850650cb2`.

`first_base_bytes_slice` — `docs/research/future-version/lean/refine/AspisFirstByteCells.lean:11`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_base_bytes_slice (q : Array U8 480#usize) (n : Nat) (hn : n+4 ≤ 480) :
    Array.to_slice (firstBaseBytes4 q n) = Parser.byteSlice (Array.to_slice q) n 4
```

`first_raw_bytes_slice` — `docs/research/future-version/lean/refine/AspisFirstByteCells.lean:25`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_raw_bytes_slice (q : Array U8 608#usize) (n : Nat) (hn : n+16 ≤ 608) :
    firstRawBytes q n = Parser.byteSlice (Array.to_slice q) n 16
```

`first_base_cell_model` — `docs/research/future-version/lean/refine/AspisFirstByteCells.lean:39`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_base_cell_model (q : Array U8 480#usize) (n : Nat)
    (hc : OraclePortCompactDraft.canonical (codecModelBytes (Array.to_slice (firstBaseBytes4 q n)))) :
    (∃ x, aspis_core.field.M31.from_le_bytes (firstBaseBytes4 q n) = .ok (some x)) ∧
    ExactLeafFieldCodec.decodeM31 (codecModelBytes (Array.to_slice (firstBaseBytes4 q n))) =
      some ((firstBaseWord64 q n).val : M31Exact)
```

`first_extension_cell_model` — `docs/research/future-version/lean/refine/AspisFirstByteCells.lean:75`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_extension_cell_model (q : Array U8 608#usize) (n : Nat)
    (hc : OraclePortCompactDraft.canonical (codecModelBytes (firstRawBytes q n))) :
    (∃ x, aspis_core.field.QM31.from_le_bytes (firstRawBytes q n) = .ok (some x)) ∧
    ExactLeafFieldCodec.decodeQM31 (codecModelBytes (firstRawBytes q n)) =
      some (absQM31 (firstRawK q n))
```

## AspisFirstContextScans.lean

SHA-256 `043cdd67e6a539e7b915f279d08c66c84e597ef98d815564931fc695336cebd4`.

`first_context_prefix_canonical` — `docs/research/future-version/lean/refine/AspisFirstContextScans.lean:12`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_context_prefix_canonical
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Context D X pub proof H mpub parsed p g q i)
    (geometry : verifier.QueryGeometry) (openings : Slice U8)
    (fc : FoldContext proof p geometry openings) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22) :
    canonical (codecModelBytes (Array.to_slice (firstQuery608 openings j
      (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j))))
```

`first_native_cell_canonical` — `docs/research/future-version/lean/refine/AspisFirstContextScans.lean:29`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_native_cell_canonical (b : Slice U8) (hc : canonical (codecModelBytes b))
    (a count : Nat) (h : a+4*count ≤ b.val.length) (aligned : a%4=0) :
    canonical (codecModelBytes (Parser.byteSlice b a (4*count)))
```

`first_native_initial_cells` — `docs/research/future-version/lean/refine/AspisFirstContextScans.lean:40`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_native_initial_cells (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22)
    (hc : canonical (codecModelBytes (Array.to_slice (firstQuery608 openings j
      (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j))))) :
    let base := firstQuery480 openings j (first_base_window_bound openings (Nat.le_trans (by decide) hlen) j)
    let ext := firstQuery608 openings j (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j)
    FirstBaseScan base ∧ (∀ w : Fin 3, FirstExtensionScan ext w.val) ∧
    (∀ a : Fin 26, ∀ s : Fin 4, ExactLeafFieldCodec.decodeM31
      (codecModelBytes (Array.to_slice (firstBaseBytes4 base (120*s.val+4*a.val)))) =
        some ((firstBaseLaneWord base a s).val : AspisV8R15.ExactTowerBase.M31Exact)) ∧
    (∀ w : Fin 3, ∀ s : Fin 4, ExactLeafFieldCodec.decodeQM31
      (codecModelBytes (firstRawBytes ext (firstExtensionOffset w.val s.val))) =
        some (absQM31 (firstExtensionK ext w.val s)))
```

## AspisFirstContextWord.lean

SHA-256 `222e96398433a470981cbfe60a2f56ce496034a1392796b48c4943b59f655c55`.

`first_view_word` — `docs/research/future-version/lean/refine/AspisFirstContextWord.lean:13`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_view_word
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (v : LiteralOpeningView.View) (h : LiteralOpeningView.read rs = some v) :
    ∃ c1 c2, LiteralTranscript.c1At rs = some c1 ∧ LiteralTranscript.c2At rs = some c2 ∧
      v.word = LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK c1 c2
```

`first_context_word` — `docs/research/future-version/lean/refine/AspisFirstContextWord.lean:33`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_context_word
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Context D X pub proof H mpub parsed p g q i) :
    i.data.W = TypedRecoveredWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (fun a => packed parsed q 0 a.val) (fun a => packed parsed q 1 a.val)
```

## AspisFirstFixedCells.lean

SHA-256 `0a6cf3cef4749ebd8625b1425e7da2f8b31a0cd2d50e23967d38c48677bca231`.

`fixed_decode_of_cells` — `docs/research/future-version/lean/refine/AspisFirstFixedCells.lean:9`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem fixed_decode_of_cells {B A : Type} (d : List B → Option A) (k n : Nat)
    (bytes : List B) (f : Fin n → A) (hlen : bytes.length = k*n)
    (cells : ∀ j : Fin n, d ((bytes.drop (j.val*k)).take k) = some (f j)) :
    FixedWidthDecoder.decode d k n bytes = some f
```

`fixed_decode_cell` — `docs/research/future-version/lean/refine/AspisFirstFixedCells.lean:33`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem fixed_decode_cell {B A : Type} (d : List B → Option A) (k n : Nat)
    (bytes : List B) (f : Fin n → A)
    (h : FixedWidthDecoder.decode d k n bytes = some f) (j : Fin n) :
    d ((bytes.drop (j.val*k)).take k) = some (f j)
```

## AspisFirstFoldEndpointOCA.lean

SHA-256 `fe8ecc26ee3ce0f73f7f96e746336d07aaef44e9be1d26acf6cba184a7947bb4`.

`hfirst_oca_proved` — `docs/research/future-version/lean/refine/AspisFirstFoldEndpointOCA.lean:17`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem hfirst_oca_proved
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) :
    ∀ pub proof H mpub parsed p g q i,
      Context D X pub proof H mpub parsed p g q i →
      ∀ geometry openings, FoldContext proof p geometry openings →
      FirstFoldEndpointOCA H parsed openings p g geometry i.data q
        (SelectedChallengeMap.rhoOf i.rho)
```

## AspisFirstGammaContext.lean

SHA-256 `06502f9ecd71a307c80c04d506a264164e812537b5bf8600614d4b739e556c0e`.

`first_end_gamma` — `docs/research/future-version/lean/refine/AspisFirstGammaContext.lean:14`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_end_gamma (H : Oracle) (v : verifier.View) (t : transcript.Transcript Unit)
    (row : U8) (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (out : Relation.PreparedSamples)
    (h : Relation.preparedSampleEnd (dig H) v t row gamma kappa alpha0 alpha1 = .ok (.Ok out)) :
    out.gamma = gamma
```

`first_samples_gamma` — `docs/research/future-version/lean/refine/AspisFirstGammaContext.lean:30`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_samples_gamma (H : Oracle) (sem : r1_semantic.Verified Unit) (v : verifier.View)
    (out : Relation.PreparedSamples) (initial : transcript.Transcript Unit)
    (h : Relation.preparedSamples (dig H) sem v () = .ok (.Ok out))
    (start : transcript.Transcript.new (dig H) () sem.transcript.state v.variant = .ok initial) :
    ∃ t, transcript.Transcript.scalar (dig H) initial 27#u8 v.y1 true = .ok (out.gamma,t)
```

`first_prepared_gamma` — `docs/research/future-version/lean/refine/AspisFirstGammaContext.lean:53`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_prepared_gamma (H : Oracle) (sem : r1_semantic.Verified Unit) (v : verifier.View)
    (scratch g : G) (p : verifier.Prepared)
    (h : verifier.Prepared.new (dig H) sem v () scratch = .ok (.Ok p,g)) :
    ∃ out, Relation.preparedSamples (dig H) sem v () = .ok (.Ok out) ∧
      p.gamma = out.gamma ∧ weights.powers 29#usize out.gamma = .ok g
```

`first_matching_gamma` — `docs/research/future-version/lean/refine/AspisFirstGammaContext.lean:73`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_matching_gamma (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (d : Relation.ModelData) (h : LiteralMatchingData.read rs = some d) :
    LiteralChallengeRead.ordinaryAt rs 27 = some d.gamma
```

`first_context_gamma` — `docs/research/future-version/lean/refine/AspisFirstGammaContext.lean:82`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_context_gamma
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Context D X pub proof H mpub parsed p g q i) :
    CanonE p.gamma ∧ absE p.gamma = i.data.gamma ∧ weights.powers 29#usize p.gamma = .ok g
```

## AspisFirstInitialContext.lean

SHA-256 `95b9b54e077d0f72c23d11fb81cad367d6a17124cf68e6aad745bb91106951c0`.

`first_initial_context` — `docs/research/future-version/lean/refine/AspisFirstInitialContext.lean:16`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_initial_context
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Context D X pub proof H mpub parsed p g q i)
    (geometry : verifier.QueryGeometry) (openings : Slice U8)
    (fc : FoldContext proof p geometry openings) (hlen : 18304 ≤ openings.val.length)
    (authenticated : (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true)
    (clean : ¬ Collision.LeafDupColl H parsed q) :
    FirstInitialRepresentation openings hlen q i.data
```

## AspisFirstMixedDecode.lean

SHA-256 `21b3cec22ef545d475efb51180084aa1e36380ca2769679a480a7ea3a1fd71a8`.

`first_mixed_decode` — `docs/research/future-version/lean/refine/AspisFirstMixedDecode.lean:14`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_mixed_decode (b : Bytes) (hb : b.length = 608)
    (fb : Fin 26 → Fin 4 → M31Exact) (fe : Fin 3 → Fin 4 → QM31Exact)
    (mb : ∀ a s, ExactLeafFieldCodec.decodeM31 (slice b (120*s.val+4*a.val) 4) = some (fb a s))
    (me : ∀ w s, ExactLeafFieldCodec.decodeQM31 (slice b (firstExtensionOffset w.val s.val) 16) = some (fe w s)) :
    MixedLeafDecoder.decodeC1 (b.take 480) = some (fun s => (fun a => fb a s,fe 2 s)) ∧
    MixedLeafDecoder.decodeC2 (slice b 480 128) = some (fun s w => fe ⟨w.val,by omega⟩ s)
```

## AspisFirstOpeningCells.lean

SHA-256 `bdb007b070eeb73aa02671e0f0ab2f04c4cfefe8eea0d8085afd41bbb0f6c476`.

`first_canonical_slice` — `docs/research/future-version/lean/refine/AspisFirstOpeningCells.lean:15`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_canonical_slice (b : Bytes) (hc : canonical b) (a n : Nat)
    (hn : 4*a+4*n ≤ b.length) : canonical (slice b (4*a) (4*n))
```

`Join` — `docs/research/future-version/lean/refine/AspisFirstOpeningCells.lean:23`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem Join.first_context_record_bytes
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : aspis_r1_cost_probe.verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (geometry : aspis_r1_cost_probe.verifier.QueryGeometry) (openings : Slice U8)
    (fc : Join.FoldContext proof p geometry openings) (j : Fin 22) :
    codecModelBytes (Parser.byteSlice openings (j.val*832) 832) = opening parsed j.val
```

`first_prefix480_bytes` — `docs/research/future-version/lean/refine/AspisFirstOpeningCells.lean:41`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_prefix480_bytes (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22) :
    codecModelBytes (Array.to_slice (firstQuery480 openings j
      (first_base_window_bound openings (Nat.le_trans (by decide) hlen) j))) =
      (codecModelBytes (Parser.byteSlice openings (j.val*832) 832)).take 480
```

`first_prefix608_bytes` — `docs/research/future-version/lean/refine/AspisFirstOpeningCells.lean:50`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_prefix608_bytes (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22) :
    codecModelBytes (Array.to_slice (firstQuery608 openings j
      (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j))) =
      (codecModelBytes (Parser.byteSlice openings (j.val*832) 832)).take 608
```

## AspisFirstSelectedContext.lean

SHA-256 `fcbdfd5c0214f229790725fd714f0658d3a94c5ff41e289db53aa6745a550dd5`.

`first_selected_context` — `docs/research/future-version/lean/refine/AspisFirstSelectedContext.lean:16`. Hypotheses and quantified carriers are displayed in full. Its scope is exactly its conclusion; none asserts complete verifier acceptance, settlement, or a numerical security bound.

```lean
theorem first_selected_context
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Context D X pub proof H mpub parsed p g q i)
    (geometry : verifier.QueryGeometry) (openings : Slice U8)
    (fc : FoldContext proof p geometry openings)
    (authenticated : (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true)
    (clean : ¬ Collision.LeafDupColl H parsed q)
    (hq : ∀ j : Fin 22, (p.queries.val[j.val]'(by simp)).val = (q j).val) :
    (∀ j : Fin 22, FirstRightScan (Parser.byteSlice openings (j.val*832) 832)) ∧
      FirstSelectedRepresentation openings p.queries q i.data
```

## Published interface definitions

These are copied for statement audit from the unchanged interface files.

`AspisJoinInterface.lean:34`

```lean
def Context (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State) (mpub : Semantic.ModelPublic)
    (parsed : Parsed) (p : verifier.Prepared) (g : G)
    (q : Fin 22 → Fin 262144) (i : SourceInputs) : Prop :=
  Semantic.absPublic pub = .ok (some mpub) ∧
  AspisOneTx.parseSummed (codecModelBytes proof) = some parsed ∧
  verifier.candidate.one_tx.prepare_packed (dig H) pub proof () .NONE
    (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) = .ok (.Ok p,g) ∧
  queries (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)) = some q ∧
  input parsed q (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)) = some i
```

`AspisJoinInterface.lean:45`

```lean
def FoldContext (proof : Slice U8) (p : verifier.Prepared)
    (geometry : verifier.QueryGeometry) (openings : Slice U8) : Prop :=
  verifier.QueryGeometry.for_range p.queries 0#usize compact.QUERIES = .ok (.Ok geometry) ∧
  ∃ a b, compact.OFF_OPENINGS = .ok a ∧ compact.OFF_NODES = .ok b ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      proof { start := a, «end» := b } = .ok openings
```

`AspisJoinInterface.lean:109`

```lean
def FirstFoldEndpoint (openings : Slice U8) (p : verifier.Prepared) (g : G)
    (geometry : verifier.QueryGeometry) (d : Relation.ModelData)
    (q : Fin 22 → Fin 262144) (rho : KQ) : Prop :=
  ∀ sums, verifier.candidate.one_tx.fold_sums openings p.queries p.rho p.alpha g geometry .NONE =
      .ok (.Ok sums) →
    core.cmp.PartialEq.ne.trait_default
      aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
      sums.lhs1 sums.rhs1 = .ok false →
    AspisAcceptance.FirstBatch LiteralOpeningView.eK rho d q
```

`AspisJoinInterfaceOC.lean:37`

```lean
def FirstFoldEndpointOCA (H : Bytes → State) (parsed : Parsed)
    (openings : Slice U8) (p : verifier.Prepared) (g : G)
    (geometry : verifier.QueryGeometry) (d : Relation.ModelData)
    (q : Fin 22 → Fin 262144) (rho : KQ) : Prop :=
  (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true →
  ¬ Collision.LeafDupColl H parsed q →
  FirstFoldEndpoint openings p g geometry d q rho
```

