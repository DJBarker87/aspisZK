# Round 11 checked statements

Complete source statements at the final checked hashes. Each parameter is retained below. Context EquationEndpoint and its complete Context output bundle are established conditionally on the named SEM-B facts and library contracts. The separate acceptance_join hsem family is not established.

## map_selAt

`docs/research/future-version/lean/refine/AspisSemanticTerminalTransport.lean:13`

Mathematical/representation identity; no independent native acceptance or hsem claim.

```lean
theorem map_selAt (f : K →+* L) (point : Fin 10 → K) (r : Fin 1024) :
    f (R0P.SemSource.selAt point r)=R0P.SemSource.selAt (fun j => f (point j)) r
```

## map_copySelectors

`docs/research/future-version/lean/refine/AspisSemanticTerminalTransport.lean:18`

Mathematical/representation identity; no independent native acceptance or hsem claim.

```lean
theorem map_copySelectors (f : K →+* L) (sel : R0P.Sel K) :
    mapCopySelectors f (R0P.copySelectors sel)=R0P.copySelectors (fun j => f (sel j))
```

## map_pack4

`docs/research/future-version/lean/refine/AspisSemanticTerminalTransport.lean:24`

Mathematical/representation identity; no independent native acceptance or hsem claim.

```lean
theorem map_pack4 (f : K →+* L) {F : Subfield K} {G : Subfield L}
    (B : R0P.PackBasis F) (B' : R0P.PackBasis G)
    (hi : f B.i=B'.i) (hu : f B.u=B'.u) (xs : Fin 4 → K) :
    f (R0P.pack4 B xs)=R0P.pack4 B' (fun j => f (xs j))
```

## map_laneAt

`docs/research/future-version/lean/refine/AspisSemanticTerminalTransport.lean:32`

Mathematical/representation identity; no independent native acceptance or hsem claim.

```lean
theorem map_laneAt (f : K →+* L) {F : Subfield K} {G : Subfield L}
    (B : R0P.PackBasis F) (B' : R0P.PackBasis G) (hi : f B.i=B'.i) (hu : f B.u=B'.u)
    (pub : R0P.Public K) (o : R0P.Openings K) (sel : R0P.Sel K)
    (lambda chi h : K) (i : Fin 29) :
    f (R0P.SemSource.laneAt pub lambda chi B o h sel i)=
      R0P.SemSource.laneAt (AspisR1.SpendDataMap.mapPublic f pub) (f lambda) (f chi) B'
        (mapSemanticOpenings f o) (f h) (fun j => f (sel j)) i
```

## map_activeAt

`docs/research/future-version/lean/refine/AspisSemanticTerminalTransport.lean:48`

Mathematical/representation identity; no independent native acceptance or hsem claim.

```lean
theorem map_activeAt (f : K →+* L) (point : Fin 10 → K) :
    f (R0P.SemSource.activeAt point)=R0P.SemSource.activeAt (fun j => f (point j))
```

## map_terminalValue

`docs/research/future-version/lean/refine/AspisSemanticTerminalTransport.lean:60`

Mathematical/representation identity; no independent native acceptance or hsem claim.

```lean
theorem map_terminalValue (f : K →+* L) {F : Subfield K} {G : Subfield L}
    (B : R0P.PackBasis F) (B' : R0P.PackBasis G) (hi : f B.i=B'.i) (hu : f B.u=B'.u)
    (pub : R0P.Public K) (lambda chi theta mu : K) (zc : Fin 10 → K)
    (y : Fin 3 → Fin 29 → K) (point : Fin 10 → K) :
    f (R0P.SemSource.terminalValue pub lambda chi theta mu zc B y point)=
      R0P.SemSource.terminalValue (AspisR1.SpendDataMap.mapPublic f pub)
        (f lambda) (f chi) (f theta) (f mu) (fun j => f (zc j)) B'
        (fun j l => f (y j l)) (fun j => f (point j))
```

## exactPackingBasis_wide_i

`docs/research/future-version/lean/refine/AspisSemanticTerminalTransport.lean:72`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem exactPackingBasis_wide_i : maskEmbed exactPackingBasis.i=AspisR1.ConcretePackBasis.basis.i
```

## exactPackingBasis_wide_u

`docs/research/future-version/lean/refine/AspisSemanticTerminalTransport.lean:78`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem exactPackingBasis_wide_u : maskEmbed exactPackingBasis.u=AspisR1.ConcretePackBasis.basis.u
```

## terminalValue_wide

`docs/research/future-version/lean/refine/AspisSemanticTerminalTransport.lean:86`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem terminalValue_wide (pub : R0P.Public AspisV8R15.ExactTowerBase.QM31Exact)
    (lambda chi theta mu : AspisV8R15.ExactTowerBase.QM31Exact)
    (zc : Fin 10 → AspisV8R15.ExactTowerBase.QM31Exact)
    (y : Fin 3 → Fin 29 → AspisV8R15.ExactTowerBase.QM31Exact)
    (point : Fin 10 → AspisV8R15.ExactTowerBase.QM31Exact) :
    maskEmbed (R0P.SemSource.terminalValue pub lambda chi theta mu zc exactPackingBasis y point)=
      R0P.SemSource.terminalValue (AspisR1.SpendDataMap.mapPublic maskEmbed pub)
        (maskEmbed lambda) (maskEmbed chi) (maskEmbed theta) (maskEmbed mu)
        (fun j => maskEmbed (zc j)) AspisR1.ConcretePackBasis.basis
        (fun j l => maskEmbed (y j l)) (fun j => maskEmbed (point j))
```

## compositionModelValue_lanes

`docs/research/future-version/lean/refine/AspisSemanticCompositionLanes.lean:17`

Mathematical/representation identity; no independent native acceptance or hsem claim.

```lean
theorem compositionModelValue_lanes (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (point : Array aspis_core.field.QM31 10#usize)
    (cp : ∀ j, CanonQM31 (arrayAt point j))
    (hs : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point=.ok s)
    (lambda chi theta h1 : QM31Exact) :
    compositionModelValue p o s lambda chi theta h1 =
      ∑ i : Fin 29, theta^i.val * R0P.SemSource.laneAt (semanticPublic p) lambda chi
        exactPackingBasis (semanticOpenings o) h1
        (R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))) i
```

## composition_parts_rows_refines

`docs/research/future-version/lean/refine/AspisSemanticCompositionRows.lean:13`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem composition_parts_rows_refines
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (p : SemanticPublic) (claims : Array aspis_core.field.QM31 84#usize)
    (point : Array aspis_core.field.QM31 10#usize) (lambda chi theta : aspis_core.field.QM31)
    (cc : ∀ j, CanonQM31 (arrayAt claims j)) (cp : ∀ j, CanonQM31 (arrayAt point j))
    (ct : CanonQM31 theta) (ca : CanonM31 p.asset_id)
    (cw : CanonM31 (core.option.Option.unwrap_or p.withdrawal_amount 0#u32))
    (SemBFact_public_digest_packed : ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed p o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup p o s j)
    (SemBFact_evaluate_with_selectors : ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource p a h1 lambda chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 lambda) (absQM31 chi)
          p.transition.live_snapshot.next_pair_index.val (absVariant p.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
    (out : aspis_core.field.QM31) (c1 : Array aspis_core.field.QM31 16#usize)
    (mask : Array aspis_core.field.QM31 10#usize) (g h1 active : aspis_core.field.QM31)
    (h : composition_parts p claims point lambda chi theta=.ok (.Ok (out,c1,mask,g,h1,active))) :
    ∃ o s,
      aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point=.ok s ∧
      c1=o.z ∧ (∀ j, CanonQM31 (arrayAt o.z j)) ∧
      (∀ j, CanonQM31 (arrayAt o.succ_z j)) ∧ (∀ j, CanonQM31 (arrayAt o.xor12_z j)) ∧
      (∀ j, arrayAt o.z j=arrayAt claims ⟨j.val,by have := j.isLt; scalar_tac⟩) ∧
      (∀ j, arrayAt o.succ_z j=arrayAt claims ⟨28+j.val,by have := j.isLt; scalar_tac⟩) ∧
      (∀ j, arrayAt o.xor12_z j=arrayAt claims ⟨56+j.val,by have := j.isLt; scalar_tac⟩) ∧
      (∀ j, arrayAt mask j=arrayAt claims ⟨16+j.val,by have := j.isLt; scalar_tac⟩) ∧
      g=arrayAt claims ⟨27,by scalar_tac⟩ ∧ h1=arrayAt claims ⟨26,by scalar_tac⟩ ∧
      CanonQM31 out ∧ CanonQM31 h1 ∧ CanonQM31 active ∧
      absQM31 active=R0P.copyActiveLiteral (absSelectors s) ∧
      absQM31 out=compositionModelValue p o s (absQM31 lambda) (absQM31 chi) (absQM31 theta) (absQM31 h1)
```

## terminal_parts_rows_refines

`docs/research/future-version/lean/refine/AspisSemanticTerminalRows.lean:14`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem terminal_parts_rows_refines
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (p : SemanticPublic) (claims : Array aspis_core.field.QM31 84#usize)
    (point : Array aspis_core.field.QM31 10#usize) (lambda chi theta : aspis_core.field.QM31)
    (cc : ∀ j, CanonQM31 (arrayAt claims j)) (cp : ∀ j, CanonQM31 (arrayAt point j))
    (ct : CanonQM31 theta) (ca : CanonM31 p.asset_id)
    (cw : CanonM31 (core.option.Option.unwrap_or p.withdrawal_amount 0#u32))
    (SemBFact_public_digest_packed : ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed p o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup p o s j)
    (SemBFact_evaluate_with_selectors : ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource p a h1 lambda chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 lambda) (absQM31 chi)
          p.transition.live_snapshot.next_pair_index.val (absVariant p.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
    (zc : Array aspis_core.field.QM31 10#usize) (mu : aspis_core.field.QM31)
    (czc : ∀ j, CanonQM31 (arrayAt zc j)) (cmu : CanonQM31 mu)
    (out : aspis_core.field.QM31) (c1 : Array aspis_core.field.QM31 16#usize)
    (mask : Array aspis_core.field.QM31 10#usize) (g : aspis_core.field.QM31)
    (h : terminal_parts p claims point lambda chi theta zc mu=.ok (.Ok (out,c1,mask,g))) :
    ∃ o s,
      aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point=.ok s ∧
      c1=o.z ∧ (∀ j, CanonQM31 (arrayAt o.z j)) ∧
      (∀ j, CanonQM31 (arrayAt o.succ_z j)) ∧ (∀ j, CanonQM31 (arrayAt o.xor12_z j)) ∧
      (∀ j, arrayAt o.z j=arrayAt claims ⟨j.val,by have := j.isLt; scalar_tac⟩) ∧
      (∀ j, arrayAt o.succ_z j=arrayAt claims ⟨28+j.val,by have := j.isLt; scalar_tac⟩) ∧
      (∀ j, arrayAt o.xor12_z j=arrayAt claims ⟨56+j.val,by have := j.isLt; scalar_tac⟩) ∧
      (∀ j, arrayAt mask j=arrayAt claims ⟨16+j.val,by have := j.isLt; scalar_tac⟩) ∧
      g=arrayAt claims ⟨27,by scalar_tac⟩ ∧ CanonQM31 out ∧
      absQM31 out=
        R0P.SemSource.eqValue (fun j => absQM31 (arrayAt zc j)) (fun j => absQM31 (arrayAt point j)) *
          compositionModelValue p o s (absQM31 lambda) (absQM31 chi) (absQM31 theta)
            (absQM31 (arrayAt claims ⟨26,by scalar_tac⟩)) +
        absQM31 mu * absQM31 (arrayAt claims ⟨26,by scalar_tac⟩) +
        absQM31 mu * absQM31 mu *
          ((1-R0P.copyActiveLiteral (absSelectors s))*absQM31 (arrayAt claims ⟨26,by scalar_tac⟩))
```

## terminal_qm31_source

`docs/research/future-version/lean/refine/AspisSemanticTerminalCall.lean:9`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem terminal_qm31_source (pub : r0.Public)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (point : Array aspis_core.field.QM31 10#usize) (c : aspis_core.state_only_prefix.r0.Challenges)
    (out : aspis_core.field.QM31)
    (h : r0.Public.terminal_qm31 pub claims point c=.ok (.Ok out)) :
    ∃ selected sp a m g,
      core.array.from_fn 84#usize
        r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=.ok selected ∧
      r0.Public.semantic pub=.ok sp ∧
      terminal_parts sp selected point c.lambda c.chi c.theta c.zc c.mu=.ok (.Ok (out,a,m,g))
```

## terminal_selected_read

`docs/research/future-version/lean/refine/AspisSemanticTerminalSelection.lean:18`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem terminal_selected_read
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize) :
    ∃ selected : Array aspis_core.field.QM31 84#usize,
      core.array.from_fn 84#usize
        r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=.ok selected ∧
      ∀ r : Fin 3, ∀ c : Fin 28,
        arrayAt selected ⟨28*r.val+c.val,by have := r.isLt; have := c.isLt; scalar_tac⟩=
          arrayAt (arrayAt claims r) ⟨c.val,by have := c.isLt; scalar_tac⟩
```

## terminal_qm31_model_refines

`docs/research/future-version/lean/refine/AspisSemanticTerminalExact.lean:13`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem terminal_qm31_model_refines
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (p : SemanticPublic) (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (point : Array aspis_core.field.QM31 10#usize) (c : aspis_core.state_only_prefix.r0.Challenges)
    (cc : ∀ r j, CanonQM31 (arrayAt (arrayAt claims r) j)) (cp : ∀ j, CanonQM31 (arrayAt point j))
    (ct : CanonQM31 c.theta) (ca : CanonM31 p.asset_id)
    (cw : CanonM31 (core.option.Option.unwrap_or p.withdrawal_amount 0#u32))
    (SemBFact_public_digest_packed : ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed p o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup p o s j)
    (SemBFact_evaluate_with_selectors : ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource p a h1 c.lambda c.chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 c.lambda) (absQM31 c.chi)
          p.transition.live_snapshot.next_pair_index.val (absVariant p.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
    (pub : r0.Public) (hp : r0.Public.semantic pub=.ok p)
    (czc : ∀ j, CanonQM31 (arrayAt c.zc j)) (cmu : CanonQM31 c.mu)
    (out : aspis_core.field.QM31)
    (h : r0.Public.terminal_qm31 pub claims point c=.ok (.Ok out)) :
    CanonQM31 out ∧ absQM31 out =
      R0P.SemSource.terminalValue (semanticPublic p) (absQM31 c.lambda) (absQM31 c.chi)
        (absQM31 c.theta) (absQM31 c.mu) (fun j => absQM31 (arrayAt c.zc j)) exactPackingBasis
        (fun r j => absQM31 (arrayAt (arrayAt claims r) j))
        (fun j => absQM31 (arrayAt point j))
```

## semantic_polynomial_low_sequence

`docs/research/future-version/lean/refine/AspisSemanticSumcheckRecord.lean:13`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem semantic_polynomial_low_sequence (row : Fin 25) (hr : 15 ≤ row.val)
    (s : Slice U8) (xs : SemanticCoefficientCodec.Coefficients)
    (h : SemanticRecordCodec.decode row (codecModelBytes s)=
      some ⟨.polynomial xs,by simpa only [SemanticRecordCodec.validRow] using hr⟩) :
    s.val.length=5+32*28 ∧
      SelectedFieldSequenceCodec.decodeLow 28
        (codecModelBytes (nativeSlice s 5 (32*28)))=some xs
```

## semantic_round_strict_equations

`docs/research/future-version/lean/refine/AspisSemanticSumcheckRecord.lean:45`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem semantic_round_strict_equations (H : Oracle) (p : r1_wire.Prefix)
    (t out : T) (alpha alpha' : Array aspis_core.field.QM31 10#usize)
    (running running' : aspis_core.field.QM31) (round : Usize) (hr : round.val < 10)
    (xs : SemanticCoefficientCodec.Coefficients)
    (hread : SemanticRecordCodec.decode ⟨15+round.val,by scalar_tac⟩
      (codecModelBytes (recordAt p (U8.wrapping_add 15#u8 (UScalar.cast .U8 round))))=
      some ⟨.polynomial xs,by simp only [SemanticRecordCodec.validRow]; omega⟩)
    (h : r1_semantic.semantic_round (dig H) p t alpha running round=.ok (.Ok (running',alpha',out))) :
    CanonQM31 running ∧ CanonQM31 running' ∧
    CanonQM31 (arrayAt alpha' ⟨round.val,by scalar_tac⟩) ∧
    (SemanticCoefficientCodec.polynomial xs).eval 0 +
        (SemanticCoefficientCodec.polynomial xs).eval 1 = maskEmbed (absQM31 running) ∧
    (SemanticCoefficientCodec.polynomial xs).eval
      (maskEmbed (absQM31 (arrayAt alpha' ⟨round.val,by scalar_tac⟩))) =
        maskEmbed (absQM31 running')
```

## ten_updates_final

`docs/research/future-version/lean/refine/AspisSemanticSumcheckEquations.lean:14`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem ten_updates_final
    (arrays : Fin 11 → Array aspis_core.field.QM31 10#usize)
    (h : ∀ j : Fin 10, ∃ q, Array.update (arrays j.castSucc)
      (Usize.ofNat j.val (by have := j.isLt; scalar_tac)) q=.ok (arrays j.succ)) :
    ∀ j : Fin 10, arrayAt (arrays j.succ) j=arrayAt (arrays 10) j
```

## semantic_rounds_strict_equations

`docs/research/future-version/lean/refine/AspisSemanticSumcheckEquations.lean:62`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem semantic_rounds_strict_equations (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (running : aspis_core.field.QM31) (alpha : Array aspis_core.field.QM31 10#usize)
    (xs : Fin 10 → SemanticCoefficientCodec.Coefficients)
    (hread : ∀ j : Fin 10, SemanticRecordCodec.decode ⟨15+j.val,by have := j.isLt; omega⟩
      (codecModelBytes (recordAt p (byteRow (15+j.val))))=
      some ⟨.polynomial (xs j),by simp only [SemanticRecordCodec.validRow]; omega⟩)
    (h : r1_semantic.semantic_rounds (dig H) p t=.ok (.Ok (running,alpha,out))) :
    ∃ vr init claim,
      r1_wire.Prefix.validated_record p 14#u8=.ok (.Ok vr) ∧
      r1_wire.ValidatedRecord.decode_k 1#usize vr 0#usize=.ok (.Ok init) ∧
      Array.index_usize init 0#usize=.ok claim ∧ CanonQM31 claim ∧ CanonQM31 running ∧
      (∀ j, CanonQM31 (arrayAt alpha j)) ∧
      R3SemanticEquationCore.Equations (maskEmbed (absQM31 claim)) (maskEmbed (absQM31 running))
        (fun j => maskEmbed (absQM31 (arrayAt alpha j)))
        (fun j => SemanticCoefficientCodec.polynomial (xs j))
```

## decode_k_low1

`docs/research/future-version/lean/refine/AspisSemanticSumcheckInitial.lean:11`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem decode_k_low1 (self : r1_wire.ValidatedRecord) (n : Nat) (hn : n ≤ 116)
    (hlen : self.framed.val.length = 5+32*n)
    (xs : Fin n → SemanticCoefficientCodec.LowWide)
    (hx : SelectedFieldSequenceCodec.decodeLow n
      (codecModelBytes (nativeSlice self.framed 5 (32*n))) = some xs)
    (off : Usize) (hoff : off.val+1 ≤ n)
    (out : Array aspis_core.field.QM31 1#usize)
    (h : r1_wire.ValidatedRecord.decode_k 1#usize self off = .ok (.Ok out)) :
    ∀ j : Fin 1, CanonQM31 (Relation.arrayAt out j) ∧
      algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact
        (absQM31 (Relation.arrayAt out j)) = (xs ⟨off.val+j.val,by have := j.isLt; omega⟩).val
```

## semantic_maskSum_low_sequence

`docs/research/future-version/lean/refine/AspisSemanticSumcheckInitial.lean:63`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem semantic_maskSum_low_sequence (s : Slice U8) (x : SemanticCoefficientCodec.LowWide)
    (h : SemanticRecordCodec.decode 14 (codecModelBytes s)=
      some ⟨.maskSum x,by simp [SemanticRecordCodec.validRow]⟩) :
    s.val.length=5+32 ∧
      SelectedFieldSequenceCodec.decodeLow 1 (codecModelBytes (nativeSlice s 5 32))=
        some (fun _ : Fin 1 => x)
```

## semantic_initial_claim_values

`docs/research/future-version/lean/refine/AspisSemanticSumcheckInitial.lean:90`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem semantic_initial_claim_values (p : r1_wire.Prefix) (vr : r1_wire.ValidatedRecord)
    (a : Array aspis_core.field.QM31 1#usize) (claim : aspis_core.field.QM31)
    (x : SemanticCoefficientCodec.LowWide)
    (hvr : r1_wire.Prefix.validated_record p 14#u8=.ok (.Ok vr))
    (hd : r1_wire.ValidatedRecord.decode_k 1#usize vr 0#usize=.ok (.Ok a))
    (hi : Array.index_usize a 0#usize=.ok claim)
    (hread : SemanticRecordCodec.decode 14 (codecModelBytes (SemanticTranscript.recordAt p 14#u8))=
      some ⟨.maskSum x,by simp [SemanticRecordCodec.validRow]⟩) :
    CanonQM31 claim ∧ Semantic.maskEmbed (absQM31 claim)=x.val
```

## semantic_rounds_model_equations

`docs/research/future-version/lean/refine/AspisSemanticSumcheckInitial.lean:122`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem semantic_rounds_model_equations (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (running : aspis_core.field.QM31) (alpha : Array aspis_core.field.QM31 10#usize)
    (claim : SemanticCoefficientCodec.LowWide) (xs : Fin 10 → SemanticCoefficientCodec.Coefficients)
    (hc : SemanticRecordCodec.decode 14 (codecModelBytes (recordAt p 14#u8))=
      some ⟨.maskSum claim,by simp [SemanticRecordCodec.validRow]⟩)
    (hread : ∀ j : Fin 10, SemanticRecordCodec.decode ⟨15+j.val,by have := j.isLt; omega⟩
      (codecModelBytes (recordAt p (byteRow (15+j.val))))=
      some ⟨.polynomial (xs j),by simp only [SemanticRecordCodec.validRow]; omega⟩)
    (h : r1_semantic.semantic_rounds (dig H) p t=.ok (.Ok (running,alpha,out))) :
    CanonQM31 running ∧ (∀ j, CanonQM31 (arrayAt alpha j)) ∧
      R3SemanticEquationCore.Equations claim.val (maskEmbed (absQM31 running))
        (fun j => maskEmbed (absQM31 (arrayAt alpha j)))
        (fun j => SemanticCoefficientCodec.polynomial (xs j))
```

## verify_finish_arithmetic_source

`docs/research/future-version/lean/refine/AspisSemanticFinishArithmeticSource.lean:9`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem verify_finish_arithmetic_source (H : Oracle) (pub : Semantic.EmittedPublic)
    (p : r1_wire.Prefix) (t : T) (challenges : aspis_core.state_only_prefix.r0.Challenges)
    (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_finish_unobserved (dig H) pub p t challenges=.ok (.Ok sem)) :
    ∃ running alpha t1 claims terminal a m row0 g mask vr extra etaT sum eg masked,
      r1_semantic.semantic_rounds (dig H) p t=.ok (.Ok (running,alpha,t1)) ∧
      r1_semantic.claims p=.ok (.Ok claims) ∧
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
        pub claims alpha challenges=.ok (.Ok terminal) ∧
      core.array.from_fn 16#usize
        (r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 (dig H)) claims=.ok a ∧
      core.array.from_fn 10#usize
        (r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 (dig H)) claims=.ok m ∧
      Array.index_usize claims 0#usize=.ok row0 ∧ Array.index_usize row0 27#usize=.ok g ∧
      aspis_core.state_only_hiding.state_only_selected_mask_value a m g alpha=.ok mask ∧
      r1_wire.Prefix.validated_record p 25#u8=.ok (.Ok vr) ∧
      r1_wire.ValidatedRecord.decode_k 29#usize vr 87#usize=.ok (.Ok extra) ∧
      aspis_core.field.QM31.mul challenges.eta terminal=.ok etaT ∧
      aspis_core.field.QM31.add mask etaT=.ok sum ∧
      Array.index_usize extra 28#usize=.ok eg ∧
      aspis_core.field.QM31.add sum eg=.ok masked ∧ running=masked
```

## terminal_qm31_wide_refines

`docs/research/future-version/lean/refine/AspisSemanticTerminalWide.lean:7`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem terminal_qm31_wide_refines
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (p : SemanticPublic) (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (point : Array aspis_core.field.QM31 10#usize) (c : aspis_core.state_only_prefix.r0.Challenges)
    (cc : ∀ r j, CanonQM31 (arrayAt (arrayAt claims r) j)) (cp : ∀ j, CanonQM31 (arrayAt point j))
    (ct : CanonQM31 c.theta) (ca : CanonM31 p.asset_id)
    (cw : CanonM31 (core.option.Option.unwrap_or p.withdrawal_amount 0#u32))
    (SemBFact_public_digest_packed : ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed p o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup p o s j)
    (SemBFact_evaluate_with_selectors : ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource p a h1 c.lambda c.chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 c.lambda) (absQM31 c.chi)
          p.transition.live_snapshot.next_pair_index.val (absVariant p.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
    (pub : r0.Public) (hp : r0.Public.semantic pub=.ok p)
    (czc : ∀ j, CanonQM31 (arrayAt c.zc j)) (cmu : CanonQM31 c.mu)
    (out : aspis_core.field.QM31)
    (h : r0.Public.terminal_qm31 pub claims point c=.ok (.Ok out)) :
    CanonQM31 out ∧ maskEmbed (absQM31 out) =
      R0P.SemSource.terminalValue (AspisR1.SpendDataMap.mapPublic maskEmbed (semanticPublic p))
        (maskEmbed (absQM31 c.lambda)) (maskEmbed (absQM31 c.chi))
        (maskEmbed (absQM31 c.theta)) (maskEmbed (absQM31 c.mu))
        (fun j => maskEmbed (absQM31 (arrayAt c.zc j))) AspisR1.ConcretePackBasis.basis
        (fun r j => maskEmbed (absQM31 (arrayAt (arrayAt claims r) j)))
        (fun j => maskEmbed (absQM31 (arrayAt point j)))
```

## public_fields_loop_canonical

`docs/research/future-version/lean/refine/AspisSemanticPublicCanonical.lean:13`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem public_fields_loop_canonical (it : core.slice.iter.Iter aspis_core.field.M31)
    (out out' : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes.fields_loop it out=.ok (.Ok (),out')) :
    ∀ (j : Nat) (hj : j < it.slice.val.length), it.i ≤ j → CanonM31 (it.slice.val[j]'hj)
```

## public_fields_canonical

`docs/research/future-version/lean/refine/AspisSemanticPublicCanonical.lean:59`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem public_fields_canonical (out out' : alloc.vec.Vec U8) (values : Slice aspis_core.field.M31)
    (h : r0.Public.public_bytes.fields out values=.ok (.Ok (),out')) :
    ∀ x ∈ values.val, CanonM31 x
```

## read_eq_pairs_decodes

`docs/research/future-version/lean/refine/AspisSemanticReaderPayloads.lean:25`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem read_eq_pairs_decodes
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* E)
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (out : List (SemMsgZ E × E))
    (word : LiteralTranscript.C2Word)
    (hread : LiteralSemanticPrefix.read eK 0 rs = some out)
    (hlen : rs.length = 25)
    (hc2 : LiteralTranscript.c2At rs = some word) :
    ∃ payloads : (i : Fin 25) → SemanticRecordCodec.RowPayload i,
    ∃ challenges : Fin 25 → E,
      out = SemanticPayloadView.pairs
        (fun _ => LiteralSemanticPrefix.c2Pair eK word) payloads challenges ∧
      ∀ i : Fin 25, SemanticRecordCodec.decode i
        (LiteralSemanticCodecBridge.record (rs[i.val]'(by rw [hlen]; exact i.isLt)).1)=some (payloads i)
```

## semantic_reader_payloads

`docs/research/future-version/lean/refine/AspisSemanticEquationReader.lean:16`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem semantic_reader_payloads
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (mpub : Semantic.ModelPublic) (proof : Slice U8) (parsed : Parsed) (H : Oracle)
    (q : Fin 22 → Fin 262144)
    (hp : AspisOneTx.parseSummed (codecModelBytes proof)=some parsed)
    (view : LiteralOpeningView.View)
    (hview : LiteralOpeningView.read (readRows D X mpub (codecModelBytes proof) parsed H q)=some view) :
    ∃ payloads : (i : Fin 25) → SemanticRecordCodec.RowPayload i,
    ∃ challenges : Fin 25 → AspisWideTower.WideExact,
      view.semantic=SemanticPayloadView.pairs
        (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK view.c2) payloads challenges ∧
      ∀ i : Fin 25, 0 < i.val → SemanticRecordCodec.decode i (rowBytes parsed i.val)=some (payloads i)
```

## semantic_rounds_reader_equations

`docs/research/future-version/lean/refine/AspisSemanticEquationReader.lean:46`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem semantic_rounds_reader_equations
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (mpub : Semantic.ModelPublic) (proof : Slice U8) (parsed : Parsed) (H : Oracle)
    (source : verifier.View × r1_wire.Prefix) (q : Fin 22 → Fin 262144)
    (hp : AspisOneTx.parseSummed (codecModelBytes proof)=some parsed)
    (ha : Parser.abstractPackedParsed proof source=parsed)
    (t out : SemanticTranscript.T) (running : aspis_core.field.QM31)
    (alpha : Array aspis_core.field.QM31 10#usize)
    (hrounds : r1_semantic.semantic_rounds (dig H) source.2 t=.ok (.Ok (running,alpha,out)))
    (view : LiteralOpeningView.View) (claim : AspisWideTower.WideExact)
    (polys : Fin 10 → Polynomial AspisWideTower.WideExact)
    (hview : LiteralOpeningView.read (readRows D X mpub (codecModelBytes proof) parsed H q)=some view)
    (hc : R0P.Mask.claimOf (SelectedSemanticPrefixFacts.lift view.semantic)=some claim)
    (hpolys : R0P.Mask.semPolysZ (SelectedSemanticPrefixFacts.lift view.semantic)=some polys) :
    CanonQM31 running ∧ (∀ j, CanonQM31 (Semantic.arrayAt alpha j)) ∧
      R3SemanticEquationCore.Equations claim (Semantic.maskEmbed (absQM31 running))
        (fun j => Semantic.maskEmbed (absQM31 (Semantic.arrayAt alpha j))) polys
```

## verified_begin_source

`docs/research/future-version/lean/refine/AspisSemanticVerifiedBegin.lean:8`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem verified_begin_source (H : Oracle) (pub : Semantic.EmittedPublic)
    (bytes : Slice U8) (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_unobserved (dig H) pub bytes () = .ok (.Ok sem)) :
    ∃ p initial t challenges, r1_wire.Prefix.parse bytes = .ok (.Ok p) ∧
      r1_semantic.public_transcript (dig H) pub () p.c1_root=.ok (.Ok initial) ∧
      r1_wire.begin (dig H) p initial=.ok (.Ok challenges,t) ∧
      r1_semantic.verify_finish_unobserved (dig H) pub p t challenges = .ok (.Ok sem)
```

## point_mutation_value

`docs/research/future-version/lean/refine/AspisSemanticMutablePoint.lean:8`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem point_mutation_value (a : Array aspis_core.field.QM31 10#usize)
    (i : Usize) (hi : i.val<10)
    (out : aspis_core.field.QM31 × (aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize))
    (h : Array.index_mut_usize a i=.ok out) :
    ∀ value j, arrayAt (out.2 value) j = if j.val=i.val then value else arrayAt a j
```

## begin_challenge_values

`docs/research/future-version/lean/refine/AspisSemanticBeginValues.lean:19`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem begin_challenge_values (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (challenges : aspis_core.state_only_prefix.r0.Challenges)
    (h : r1_wire.begin (dig H) p t=.ok (.Ok challenges,out)) :
    ∀ j : Fin 15, CanonQM31 (beginChallengeAt challenges j) ∧
      absQM31 (beginChallengeAt challenges j)=R0P.SemSource.qm31Sample
        (recordBlock H p (byteRow j.val) ((rowList j.val).foldl (prefixStep H p) t))
```

## finish_openings_read

`docs/research/future-version/lean/refine/AspisSemanticFinishMaskSelection.lean:10`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem finish_openings_read (H : Oracle)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize) :
    ∃ out : Array aspis_core.field.QM31 16#usize,
      core.array.from_fn 16#usize (r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 (dig H)) claims=.ok out ∧
      ∀ j, arrayAt out j=arrayAt (arrayAt claims ⟨0,by scalar_tac⟩) ⟨0+j.val,by have := j.isLt; scalar_tac⟩
```

## finish_mask_read

`docs/research/future-version/lean/refine/AspisSemanticFinishMaskSelection.lean:30`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem finish_mask_read (H : Oracle)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize) :
    ∃ out : Array aspis_core.field.QM31 10#usize,
      core.array.from_fn 10#usize (r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 (dig H)) claims=.ok out ∧
      ∀ j, arrayAt out j=arrayAt (arrayAt claims ⟨0,by scalar_tac⟩) ⟨16+j.val,by have := j.isLt; scalar_tac⟩
```

## verify_finish_masked_model

`docs/research/future-version/lean/refine/AspisSemanticFinishMasked.lean:17`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem verify_finish_masked_model
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (H : Oracle) (pub : Semantic.EmittedPublic) (p : r1_wire.Prefix) (t : T)
    (c : aspis_core.state_only_prefix.r0.Challenges) (sem : r1_semantic.Verified Unit)
    (sp : SemanticPublic) (hp : r0.Public.semantic pub=.ok sp)
    (cc : ∀ r j, CanonQM31 (arrayAt (arrayAt sem.claims r) j))
    (ce : ∀ j, CanonQM31 (arrayAt sem.extra j))
    (ct : CanonQM31 c.theta) (cmu : CanonQM31 c.mu) (ceta : CanonQM31 c.eta)
    (czc : ∀ j, CanonQM31 (arrayAt c.zc j))
    (ca : CanonM31 sp.asset_id)
    (cw : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (SemBFact_public_digest_packed : ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed sp o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup sp o s j)
    (SemBFact_evaluate_with_selectors : ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource sp a h1 c.lambda c.chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 c.lambda) (absQM31 c.chi)
          sp.transition.live_snapshot.next_pair_index.val (absVariant sp.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
    (h : r1_semantic.verify_finish_unobserved (dig H) pub p t c=.ok (.Ok sem)) :
    ∃ running t1,
      r1_semantic.semantic_rounds (dig H) p t=.ok (.Ok (running,sem.alpha,t1)) ∧
      maskEmbed (absQM31 running)=
        R0P.Mask.terminalZ (R0P.Mask.maskClaimsR0 AspisR1.ConcretePackBasis.basis)
          (AspisR1.SpendDataMap.mapPublic maskEmbed (semanticPublic sp))
          (maskEmbed (absQM31 c.lambda)) (maskEmbed (absQM31 c.chi))
          (maskEmbed (absQM31 c.theta)) (maskEmbed (absQM31 c.mu)) (maskEmbed (absQM31 c.eta))
          (fun j => maskEmbed (absQM31 (arrayAt c.zc j))) AspisR1.ConcretePackBasis.basis
          (fun r j => maskEmbed (absQM31 (arrayAt (arrayAt sem.claims r) j)))
          (fun j => maskEmbed (absQM31 (arrayAt sem.extra j)))
          (fun j => maskEmbed (absQM31 (arrayAt sem.alpha j)))
```

## begin_challenge_record_values

`docs/research/future-version/lean/refine/AspisSemanticBeginDomains.lean:9`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem begin_challenge_record_values (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (h : r1_wire.begin (dig H) p t=.ok (.Ok c,out)) :
    ∀ j : Fin 15, CanonQM31 (beginChallengeAt c j) ∧
      absQM31 (beginChallengeAt c j)=R0P.SemSource.qm31Sample
        (recordChallenge H p j.val (FinalRows.stateOfBytes t.state))
```

## begin_challenge_canonical

`docs/research/future-version/lean/refine/AspisSemanticBeginDomains.lean:21`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem begin_challenge_canonical (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (h : r1_wire.begin (dig H) p t=.ok (.Ok c,out)) :
    CanonQM31 c.lambda ∧ CanonQM31 c.chi ∧ CanonQM31 c.theta ∧
      (∀ j, CanonQM31 (arrayAt c.zc j)) ∧ CanonQM31 c.mu ∧ CanonQM31 c.eta
```

## public_frontier_canonical

`docs/research/future-version/lean/refine/AspisSemanticPublicFrontierCanonical.lean:11`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem public_frontier_canonical (out out' : alloc.vec.Vec U8) (f : FrontierArray)
    (h : r0.Public.public_bytes.frontier out f=.ok (.Ok (),out')) :
    ∀ j, ∀ x ∈ (arrayAt f j).val, CanonM31 x
```

## public_transfer_scan_calls

`docs/research/future-version/lean/refine/AspisSemanticPublicScanCalls.lean:12`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem public_transfer_scan_calls
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1) (t : Transition)
    (out : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes (.Transfer p t)=.ok (.Ok out)) :
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice p.anchor_root)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice p.nullifier)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice (Array.make 1#usize [p.asset_id]))=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice p.recipient_commitment)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice p.change_commitment)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.frontier before t.live_snapshot.frontier=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice t.candidate_afterstate.next_root)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.frontier before t.candidate_afterstate.next_frontier=.ok (.Ok u,after))
```

## public_withdrawal_scan_calls

`docs/research/future-version/lean/refine/AspisSemanticPublicScanCalls.lean:32`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem public_withdrawal_scan_calls
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1) (t : Transition)
    (out : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes (.Withdrawal p t)=.ok (.Ok out)) :
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice p.anchor_root)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice p.nullifier)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice (Array.make 1#usize [p.asset_id]))=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice p.change_commitment)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice (Array.make 1#usize [p.amount]))=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.frontier before t.live_snapshot.frontier=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice t.candidate_afterstate.next_root)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.frontier before t.candidate_afterstate.next_frontier=.ok (.Ok u,after))
```

## public_serialized_array_canonical

`docs/research/future-version/lean/refine/AspisSemanticPublicDomains.lean:9`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem public_serialized_array_canonical {N : Usize} (a : Array aspis_core.field.M31 N)
    (h : ∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice a)=.ok (.Ok u,after)) :
    ∀ x ∈ a.val, CanonM31 x
```

## public_serialized_frontier_canonical

`docs/research/future-version/lean/refine/AspisSemanticPublicDomains.lean:17`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem public_serialized_frontier_canonical (a : FrontierArray)
    (h : ∃ before after u, r0.Public.public_bytes.frontier before a=.ok (.Ok u,after)) :
    ∀ j, ∀ x ∈ (arrayAt a j).val, CanonM31 x
```

## public_transfer_canonical_from_success

`docs/research/future-version/lean/refine/AspisSemanticPublicDomains.lean:25`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem public_transfer_canonical_from_success
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1) (t : Transition)
    (out : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes (.Transfer p t)=.ok (.Ok out)) :
    (∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x) ∧ CanonTransitionBytes t
```

## public_withdrawal_canonical_from_success

`docs/research/future-version/lean/refine/AspisSemanticPublicDomains.lean:52`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem public_withdrawal_canonical_from_success
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1) (t : Transition)
    (out : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes (.Withdrawal p t)=.ok (.Ok out)) :
    (∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.change_commitment.val ++ [p.amount], CanonM31 x) ∧ CanonTransitionBytes t
```

## verify_finish_challenges

`docs/research/future-version/lean/refine/AspisSemanticPackedBegin.lean:14`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem verify_finish_challenges (H : Oracle) (pub : Semantic.EmittedPublic)
    (p : r1_wire.Prefix) (t : T) (c : aspis_core.state_only_prefix.r0.Challenges)
    (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_finish_unobserved (dig H) pub p t c=.ok (.Ok sem)) :
    sem.challenges=c
```

## packed_begin_record_values

`docs/research/future-version/lean/refine/AspisSemanticPackedBegin.lean:25`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem packed_begin_record_values
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub=.ok (some mpub))
    (hsource : Parser.packedBufferedParsePath proof source)
    (hverify : r1_semantic.verify_unobserved (dig H) pub source.1.semantic ()=.ok (.Ok sem)) :
    ∃ initial t,
      r1_wire.begin (dig H) source.2 initial=.ok (.Ok sem.challenges,t) ∧
      r1_semantic.verify_finish_unobserved (dig H) pub source.2 t sem.challenges=.ok (.Ok sem) ∧
      ∀ j : Fin 15, CanonQM31 (beginChallengeAt sem.challenges j) ∧
        absQM31 (beginChallengeAt sem.challenges j)=R0P.SemSource.qm31Sample
          (recordChallenge H source.2 j.val
            (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
              (Messages.rootState (codecModelBytes proof)))))
```

## context_semantic_claims

`docs/research/future-version/lean/refine/AspisSemanticContextClaims.lean:14`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem context_semantic_claims
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) :
    ∃ source : verifier.View × r1_wire.Prefix, ∃ sem : r1_semantic.Verified Unit,
      Parser.packedBufferedParsePath proof source ∧
      Parser.abstractPackedParsed proof source=parsed ∧
      r1_semantic.verify_unobserved (dig H) pub source.1.semantic ()=.ok (.Ok sem) ∧
      verifier.Prepared.new (dig H) sem source.1 ()
        (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO)=.ok (.Ok p,g) ∧
      Relation.CanonSem sem ∧
      (∀ (r : Fin 3) (l : Fin 29), Semantic.maskEmbed
        (absQM31 (Semantic.arrayAt (Semantic.arrayAt sem.claims r) l))=
          i.data.Y ⟨r.val,by have := r.isLt; omega⟩ l) ∧
      (∀ l : Fin 29, Semantic.maskEmbed (absQM31 (Semantic.arrayAt sem.extra l))=i.data.Y 3 l)
```

## semanticBase_wide

`docs/research/future-version/lean/refine/AspisSemanticPublicTransport.lean:11`

Mathematical/representation identity; no independent native acceptance or hsem claim.

```lean
theorem semanticBase_wide (x : aspis_core.field.M31) :
    maskEmbed (semanticBase x)=ExactBaseProjection.embed (absM31 x)
```

## semantic_transfer_public_wide

`docs/research/future-version/lean/refine/AspisSemanticPublicTransport.lean:16`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem semantic_transfer_public_wide
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition) (sp : SemanticPublic)
    (h : r0.Public.semantic (.Transfer p t)=.ok sp) :
    AspisR1.SpendDataMap.mapPublic maskEmbed (semanticPublic sp)=
      AspisR1.SpendDataMap.mapPublic ExactBaseProjection.embed
        (SemanticPublicWire.toPublic (BindPublicEmission.transferWire p t))
```

## semantic_withdrawal_public_wide

`docs/research/future-version/lean/refine/AspisSemanticPublicTransport.lean:34`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem semantic_withdrawal_public_wide
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition) (sp : SemanticPublic)
    (h : r0.Public.semantic (.Withdrawal p t)=.ok sp) :
    AspisR1.SpendDataMap.mapPublic maskEmbed (semanticPublic sp)=
      AspisR1.SpendDataMap.mapPublic ExactBaseProjection.embed
        (SemanticPublicWire.toPublic (BindPublicEmission.withdrawalWire p t))
```

## readRows_zero_challenge

`docs/research/future-version/lean/refine/AspisSemanticInitialModel.lean:15`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem readRows_zero_challenge (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Oracle)
    (q : Fin 22 → Fin 262144) (hb : ParseFact_rowBounds b parsed) :
    LiteralChallengeRead.ordinaryAt (readRows D X pub b parsed H q) 0=
      some (SelectedChallengeMap.sigma 0 (step H
        (H (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState b)))))).1)
```

## packed_begin_view_values

`docs/research/future-version/lean/refine/AspisSemanticInitialModel.lean:38`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem packed_begin_view_values
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (parsed : Parsed) (sem : r1_semantic.Verified Unit) (q : Fin 22 → Fin 262144)
    (hpub : Semantic.absPublic pub=.ok (some mpub))
    (hp : AspisOneTx.parseSummed (codecModelBytes proof)=some parsed)
    (hsource : Parser.packedBufferedParsePath proof source)
    (ha : Parser.abstractPackedParsed proof source=parsed)
    (hverify : r1_semantic.verify_unobserved (dig H) pub source.1.semantic ()=.ok (.Ok sem))
    (view : LiteralOpeningView.View)
    (hview : LiteralOpeningView.read (readRows D X mpub (codecModelBytes proof) parsed H q)=some view) :
    ∃ initial t,
      r1_wire.begin (dig H) source.2 initial=.ok (.Ok sem.challenges,t) ∧
      r1_semantic.verify_finish_unobserved (dig H) pub source.2 t sem.challenges=.ok (.Ok sem) ∧
      ∀ j : Fin 15, CanonQM31 (beginChallengeAt sem.challenges j) ∧
        Semantic.maskEmbed (absQM31 (beginChallengeAt sem.challenges j))=
          (view.semantic.map Prod.snd).getD j.val 0
```

## public_semantic_projection

`docs/research/future-version/lean/refine/AspisSemanticPublicProjection.lean:12`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem public_semantic_projection
    (pub : EmittedPublic) (mpub : ModelPublic) (sp : SemanticPublic)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (hpub : absPublic pub=.ok (some mpub))
    (hsp : r0.Public.semantic pub=.ok sp)
    (hd : SemanticPublicWire.parsePublic mpub.pubBytes=some decoded) :
    CanonM31 sp.asset_id ∧
    CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32) ∧
    SpendDataMap.mapPublic maskEmbed (semanticPublic sp)=
      SpendDataMap.mapPublic ExactBaseProjection.embed decoded
```

## public_semantic_input_canonical

`docs/research/future-version/lean/refine/AspisSemanticPublicInputCanonical.lean:10`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem public_semantic_input_canonical
    (pub : EmittedPublic) (mpub : ModelPublic) (sp : SemanticPublic)
    (hpub : absPublic pub=.ok (some mpub))
    (hsp : r0.Public.semantic pub=.ok sp) :
    (∀ x ∈ sp.anchor.val, CanonM31 x) ∧
    (∀ x ∈ sp.nullifier.val, CanonM31 x) ∧
    (∀ a ∈ sp.recipient, ∀ x ∈ a.val, CanonM31 x) ∧
    (∀ x ∈ sp.change.val, CanonM31 x) ∧
    (∀ j, ∀ x ∈ (arrayAt sp.transition.live_snapshot.frontier j).val, CanonM31 x) ∧
    (∀ x ∈ sp.transition.candidate_afterstate.next_root.val, CanonM31 x) ∧
    (∀ j, ∀ x ∈ (arrayAt sp.transition.candidate_afterstate.next_frontier j).val, CanonM31 x)
```

## equations_alpha_congr

`docs/research/future-version/lean/refine/AspisSemanticEquationCongruence.lean:6`

Mathematical/representation identity; no independent native acceptance or hsem claim.

```lean
theorem equations_alpha_congr
    (claim terminal : AspisWideTower.WideExact)
    (a b : Fin 10 → AspisWideTower.WideExact)
    (polys : Fin 10 → Polynomial AspisWideTower.WideExact)
    (ha : ∀ j, a j=b j)
    (h : R3SemanticEquationCore.Equations claim terminal a polys) :
    R3SemanticEquationCore.Equations claim terminal b polys
```

## masked_terminal_reader

`docs/research/future-version/lean/refine/AspisSemanticTerminalReader.lean:16`

Mathematical/representation identity; no independent native acceptance or hsem claim.

```lean
theorem masked_terminal_reader
    (sp : SemanticPublic) (sem : aspis_r1_cost_probe.r1_semantic.Verified Unit)
    (view : LiteralOpeningView.View)
    (decoded : R0P.Public SemanticPublicWire.M31) (data : MatchingSupport.Data AspisWideTower.WideExact)
    (epub : SpendDataMap.mapPublic maskEmbed (semanticPublic sp)=SpendDataMap.mapPublic ExactBaseProjection.embed decoded)
    (cv : ∀ j : Fin 15, maskEmbed (absQM31 (beginChallengeAt sem.challenges j))=
      (view.semantic.map Prod.snd).getD j.val 0)
    (claims : ∀ (r : Fin 3) (l : Fin 29), maskEmbed (absQM31 (arrayAt (arrayAt sem.claims r) l))=data.Y ⟨r.val,by have := r.isLt; omega⟩ l)
    (extra : ∀ l : Fin 29, maskEmbed (absQM31 (arrayAt sem.extra l))=data.Y 3 l)
    (ea : ∀ j : Fin 10, maskEmbed (absQM31 (arrayAt sem.alpha j))=(view.semantic.map Prod.snd).getD (15+j.val) 0) :
R0P.Mask.terminalZ (R0P.Mask.maskClaimsR0 AspisR1.ConcretePackBasis.basis)
          (AspisR1.SpendDataMap.mapPublic maskEmbed (semanticPublic sp))
          (maskEmbed (absQM31 sem.challenges.lambda)) (maskEmbed (absQM31 sem.challenges.chi))
          (maskEmbed (absQM31 sem.challenges.theta)) (maskEmbed (absQM31 sem.challenges.mu)) (maskEmbed (absQM31 sem.challenges.eta))
          (fun j => maskEmbed (absQM31 (arrayAt sem.challenges.zc j))) AspisR1.ConcretePackBasis.basis
          (fun r j => maskEmbed (absQM31 (arrayAt (arrayAt sem.claims r) j)))
          (fun j => maskEmbed (absQM31 (arrayAt sem.extra j)))
          (fun j => maskEmbed (absQM31 (arrayAt sem.alpha j)))=R3SemanticRemainingJoins.terminal decoded view data
```

## context_decoded_public

`docs/research/future-version/lean/refine/AspisSemanticContextPublic.lean:10`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem context_decoded_public
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) :
    SemanticPublicWire.parsePublic mpub.pubBytes=some i.decoded
```

## context_finish_model

`docs/research/future-version/lean/refine/AspisSemanticContextFinish.lean:24`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem context_finish_model
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (SemBFact_public_digest_packed : ∀ (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
      (∀ x ∈ sp.anchor.val, CanonM31 x) →
      (∀ x ∈ sp.nullifier.val, CanonM31 x) →
      (∀ a ∈ sp.recipient, ∀ x ∈ a.val, CanonM31 x) →
      (∀ x ∈ sp.change.val, CanonM31 x) →
      (∀ j, ∀ x ∈ (arrayAt sp.transition.live_snapshot.frontier j).val, CanonM31 x) →
      (∀ x ∈ sp.transition.candidate_afterstate.next_root.val, CanonM31 x) →
      (∀ j, ∀ x ∈ (arrayAt sp.transition.candidate_afterstate.next_frontier j).val, CanonM31 x) →
      ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed sp o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup sp o s j)
    (SemBFact_evaluate_with_selectors : ∀ (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
      ∀ (lambda chi : aspis_core.field.QM31), CanonQM31 lambda → CanonQM31 chi →
      ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource sp a h1 lambda chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 lambda) (absQM31 chi)
          sp.transition.live_snapshot.next_pair_index.val (absVariant sp.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) :
    ∃ (source : verifier.View × r1_wire.Prefix) (sem : r1_semantic.Verified Unit)
      (sp : SemanticPublic) (t t1 : SemanticTranscript.T) (running : aspis_core.field.QM31),
      Parser.packedBufferedParsePath proof source ∧ Parser.abstractPackedParsed proof source=parsed ∧
      r1_semantic.verify_unobserved (dig H) pub source.1.semantic ()=.ok (.Ok sem) ∧
      verifier.Prepared.new (dig H) sem source.1 ()
        (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO)=.ok (.Ok p,g) ∧
      r1_semantic.semantic_rounds (dig H) source.2 t=.ok (.Ok (running,sem.alpha,t1)) ∧
      (SpendDataMap.mapPublic maskEmbed (semanticPublic sp)=SpendDataMap.mapPublic ExactBaseProjection.embed i.decoded) ∧
      (∀ (r : Fin 3) (l : Fin 29), maskEmbed (absQM31 (arrayAt (arrayAt sem.claims r) l))=i.data.Y ⟨r.val,by have := r.isLt; omega⟩ l) ∧
      (∀ l : Fin 29, maskEmbed (absQM31 (arrayAt sem.extra l))=i.data.Y 3 l) ∧
      maskEmbed (absQM31 running)=
R0P.Mask.terminalZ (R0P.Mask.maskClaimsR0 AspisR1.ConcretePackBasis.basis)
          (AspisR1.SpendDataMap.mapPublic maskEmbed (semanticPublic sp))
          (maskEmbed (absQM31 sem.challenges.lambda)) (maskEmbed (absQM31 sem.challenges.chi))
          (maskEmbed (absQM31 sem.challenges.theta)) (maskEmbed (absQM31 sem.challenges.mu)) (maskEmbed (absQM31 sem.challenges.eta))
          (fun j => maskEmbed (absQM31 (arrayAt sem.challenges.zc j))) AspisR1.ConcretePackBasis.basis
          (fun r j => maskEmbed (absQM31 (arrayAt (arrayAt sem.claims r) j)))
          (fun j => maskEmbed (absQM31 (arrayAt sem.extra j)))
          (fun j => maskEmbed (absQM31 (arrayAt sem.alpha j)))
```

## context_terminal_values

`docs/research/future-version/lean/refine/AspisSemanticContextTerminal.lean:24`

Local source-helper refinement/control-flow/reader/domain result; its complete stated native or model domain remains explicit. No independent hsem, release-artifact or security-bound claim.

```lean
theorem context_terminal_values
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (SemBFact_public_digest_packed : ∀ (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
      (∀ x ∈ sp.anchor.val, CanonM31 x) →
      (∀ x ∈ sp.nullifier.val, CanonM31 x) →
      (∀ a ∈ sp.recipient, ∀ x ∈ a.val, CanonM31 x) →
      (∀ x ∈ sp.change.val, CanonM31 x) →
      (∀ j, ∀ x ∈ (arrayAt sp.transition.live_snapshot.frontier j).val, CanonM31 x) →
      (∀ x ∈ sp.transition.candidate_afterstate.next_root.val, CanonM31 x) →
      (∀ j, ∀ x ∈ (arrayAt sp.transition.candidate_afterstate.next_frontier j).val, CanonM31 x) →
      ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed sp o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup sp o s j)
    (SemBFact_evaluate_with_selectors : ∀ (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
      ∀ (lambda chi : aspis_core.field.QM31), CanonQM31 lambda → CanonQM31 chi →
      ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource sp a h1 lambda chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 lambda) (absQM31 chi)
          sp.transition.live_snapshot.next_pair_index.val (absVariant sp.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (view : LiteralOpeningView.View)
    (hview : LiteralOpeningView.read (readRows D X mpub (codecModelBytes proof) parsed H q)=some view) :
    ∃ (source : verifier.View × r1_wire.Prefix) (sem : r1_semantic.Verified Unit)
      (t t1 : SemanticTranscript.T) (running : aspis_core.field.QM31),
      Parser.abstractPackedParsed proof source=parsed ∧
      r1_semantic.semantic_rounds (dig H) source.2 t=.ok (.Ok (running,sem.alpha,t1)) ∧
      maskEmbed (absQM31 running)=R3SemanticRemainingJoins.terminal i.decoded view i.data ∧
      ∀ j : Fin 10, maskEmbed (absQM31 (arrayAt sem.alpha j))=(view.semantic.map Prod.snd).getD (15+j.val) 0
```

## context_equation_endpoint

`docs/research/future-version/lean/refine/AspisSemanticEquationEndpoint.lean:12`

Refinement of the unchanged model EquationEndpoint on actual Context and exact transcript; conditional on named SEM-B kernels and std contracts. Does not establish acceptance_join hsem or a security bound.

```lean
theorem context_equation_endpoint
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (SemBFact_public_digest_packed : ∀ (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
      (∀ x ∈ sp.anchor.val, CanonM31 x) →
      (∀ x ∈ sp.nullifier.val, CanonM31 x) →
      (∀ a ∈ sp.recipient, ∀ x ∈ a.val, CanonM31 x) →
      (∀ x ∈ sp.change.val, CanonM31 x) →
      (∀ j, ∀ x ∈ (arrayAt sp.transition.live_snapshot.frontier j).val, CanonM31 x) →
      (∀ x ∈ sp.transition.candidate_afterstate.next_root.val, CanonM31 x) →
      (∀ j, ∀ x ∈ (arrayAt sp.transition.candidate_afterstate.next_frontier j).val, CanonM31 x) →
      ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed sp o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup sp o s j)
    (SemBFact_evaluate_with_selectors : ∀ (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
      ∀ (lambda chi : aspis_core.field.QM31), CanonQM31 lambda → CanonQM31 chi →
      ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource sp a h1 lambda chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 lambda) (absQM31 chi)
          sp.transition.live_snapshot.next_pair_index.val (absVariant sp.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) :
    R3SemanticRemainingJoins.EquationEndpoint i.decoded
      ((typedRows parsed q (transcript D X mpub (codecModelBytes proof) parsed H 40)).take 33) i.data
```

## context_semantic_endpoint

`docs/research/future-version/lean/refine/AspisSemanticContextEndpoint.lean:16`

Composition of Guard/readers, EquationEndpoint and landed DIG RelationInputs/rho on actual Context. Does not remove Context prepare_packed success and is not the separate acceptance_join hsem family.

```lean
theorem context_semantic_endpoint
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (SemBFact_public_digest_packed : ∀ (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
      (∀ x ∈ sp.anchor.val, CanonM31 x) →
      (∀ x ∈ sp.nullifier.val, CanonM31 x) →
      (∀ a ∈ sp.recipient, ∀ x ∈ a.val, CanonM31 x) →
      (∀ x ∈ sp.change.val, CanonM31 x) →
      (∀ j, ∀ x ∈ (arrayAt sp.transition.live_snapshot.frontier j).val, CanonM31 x) →
      (∀ x ∈ sp.transition.candidate_afterstate.next_root.val, CanonM31 x) →
      (∀ j, ∀ x ∈ (arrayAt sp.transition.candidate_afterstate.next_frontier j).val, CanonM31 x) →
      ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed sp o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup sp o s j)
    (SemBFact_evaluate_with_selectors : ∀ (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
      ∀ (lambda chi : aspis_core.field.QM31), CanonQM31 lambda → CanonQM31 chi →
      ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource sp a h1 lambda chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 lambda) (absQM31 chi)
          sp.transition.live_snapshot.next_pair_index.val (absVariant sp.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) :
    let tr := transcript D X mpub (codecModelBytes proof) parsed H 40
    OraclePortAdmission.Guard (AspisOneTx.take33 tr) ∧
      LiteralMatchingData.read ((typedRows parsed q tr).take 33)=some i.data ∧
      R3SemanticRemainingJoins.EquationEndpoint i.decoded ((typedRows parsed q tr).take 33) i.data ∧
      LiteralQueryRead.decode i.queryBytes=some q ∧
      Join.RelationInputs proof p i.data ∧ CanonQM31 p.rho ∧
      absQM31 p.rho=SelectedChallengeMap.rhoOf i.rho
```
