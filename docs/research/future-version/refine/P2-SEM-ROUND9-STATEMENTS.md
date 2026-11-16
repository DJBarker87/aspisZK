# P2-SEM round 9 full statements

Only the named SemB kernel facts remain open in the new source consumers. The exact transcript EquationEndpoint is not claimed.

## result_of_spec

`docs/research/future-version/lean/refine/AspisSemanticCompositionColumns.lean:7`

```lean
private theorem result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m=.ok a ∧ p a
```

## selected_h1_column

`docs/research/future-version/lean/refine/AspisSemanticCompositionColumns.lean:14`

```lean
theorem selected_h1_column : SELECTED_H1_COLUMN=.ok 26#usize
```

## selected_g_column

`docs/research/future-version/lean/refine/AspisSemanticCompositionColumns.lean:21`

```lean
theorem selected_g_column : SELECTED_G_COLUMN=.ok 27#usize
```

## composition_horner_refines

`docs/research/future-version/lean/refine/AspisSemanticCompositionHorner.lean:11`

```lean
theorem composition_horner_refines
    (theta copy : aspis_core.field.QM31)
    (semantic : Array aspis_core.field.QM31 24#usize)
    (poseidon : Array aspis_core.field.QM31 4#usize)
    (ht : CanonQM31 theta) (hc : CanonQM31 copy)
    (hs : ∀ j, CanonQM31 (arrayAt semantic j))
    (hp : ∀ j, CanonQM31 (arrayAt poseidon j)) :
    ∃ out, (do
      let prepared ← aspis_core.field.PreparedQm31Multiplier.new theta
      let c ← composition_parts_loop0 semantic prepared copy 24#usize
      composition_parts_loop1 poseidon prepared c 4#usize) = .ok out ∧
      CanonQM31 out ∧
      absQM31 out = ((poseidon.val++semantic.val).map absQM31).foldr
        (fun x acc => absQM31 theta*acc+x) (absQM31 copy)
```

## composition_parts_model_refines

`docs/research/future-version/lean/refine/AspisSemanticCompositionModel.lean:42`

```lean
theorem composition_parts_model_refines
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
      (∀ j, arrayAt o.z j=arrayAt claims ⟨j.val,by have
```

## result_of_spec

`docs/research/future-version/lean/refine/AspisSemanticCompositionRead.lean:10`

```lean
private theorem result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m=.ok a ∧ p a
```

## selected_columns

`docs/research/future-version/lean/refine/AspisSemanticCompositionRead.lean:17`

```lean
theorem selected_columns : POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1=.ok 28#usize
```

## selected_claim_address

`docs/research/future-version/lean/refine/AspisSemanticCompositionRead.lean:30`

```lean
theorem selected_claim_address (point column : Usize) (hp : point.val<3) (hc : column.val<28) :
    (Usize.wrapping_add (Usize.wrapping_mul point 28#usize) column).val=28*point.val+column.val
```

## selected_claim_refines

`docs/research/future-version/lean/refine/AspisSemanticCompositionRead.lean:44`

```lean
theorem selected_claim_refines (claims : Array aspis_core.field.QM31 84#usize)
    (point column : Usize) (hp : point.val<3) (hc : column.val<28) :
    selected_claim claims point column=.ok (arrayAt claims ⟨28*point.val+column.val,by scalar_tac⟩)
```

## composition_array_cells

`docs/research/future-version/lean/refine/AspisSemanticCompositionRead.lean:54`

```lean
theorem composition_array_cells {N : Usize} {C : Type}
    (f : core.ops.function.FnMut C Usize aspis_core.field.QM31) (c : C)
    (value : Nat → aspis_core.field.QM31)
    (hc : ∀ i : Usize, i.val<N.val → f.call_mut c i=.ok (value i.val,c)) :
    ∃ out : Array aspis_core.field.QM31 N,
      core.array.from_fn N f c=.ok out ∧ ∀ j, arrayAt out j=value j.val
```

## composition_openings0_read

`docs/research/future-version/lean/refine/AspisSemanticCompositionRead.lean:69`

```lean
theorem composition_openings0_read (claims : Array aspis_core.field.QM31 84#usize) :
    ∃ out : Array aspis_core.field.QM31 16#usize,
      core.array.from_fn 16#usize composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=.ok out ∧
      ∀ j, arrayAt out j=arrayAt claims ⟨28*0+j.val,by have
```

## composition_openings1_read

`docs/research/future-version/lean/refine/AspisSemanticCompositionRead.lean:83`

```lean
theorem composition_openings1_read (claims : Array aspis_core.field.QM31 84#usize) :
    ∃ out : Array aspis_core.field.QM31 16#usize,
      core.array.from_fn 16#usize composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=.ok out ∧
      ∀ j, arrayAt out j=arrayAt claims ⟨28*1+j.val,by have
```

## composition_openings2_read

`docs/research/future-version/lean/refine/AspisSemanticCompositionRead.lean:97`

```lean
theorem composition_openings2_read (claims : Array aspis_core.field.QM31 84#usize) :
    ∃ out : Array aspis_core.field.QM31 16#usize,
      core.array.from_fn 16#usize composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=.ok out ∧
      ∀ j, arrayAt out j=arrayAt claims ⟨28*2+j.val,by have
```

## composition_mask_read

`docs/research/future-version/lean/refine/AspisSemanticCompositionRead.lean:111`

```lean
theorem composition_mask_read (claims : Array aspis_core.field.QM31 84#usize) :
    ∃ out : Array aspis_core.field.QM31 10#usize,
      core.array.from_fn 10#usize composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=.ok out ∧
      ∀ j, arrayAt out j=arrayAt claims ⟨16+j.val,by have
```

## packing_exact_coordinates

`docs/research/future-version/lean/refine/AspisSemanticExactPacking.lean:12`

```lean
theorem packing_exact_coordinates (a b c d : M31Exact) :
    packingBaseEmbed a + (⟨AspisWideTower.cm31I,0⟩ : QM31Exact)*packingBaseEmbed b +
      AspisWideTower.wideU*packingBaseEmbed c +
      (⟨AspisWideTower.cm31I,0⟩ : QM31Exact)*AspisWideTower.wideU*packingBaseEmbed d =
      (⟨⟨a,b⟩,⟨c,d⟩⟩ : QM31Exact)
```

## exactPackingBasis_i

`docs/research/future-version/lean/refine/AspisSemanticExactPacking.lean:31`

```lean
theorem exactPackingBasis_i : exactPackingBasis.i=(⟨AspisWideTower.cm31I,0⟩ : QM31Exact)
```

## exactPackingBasis_u

`docs/research/future-version/lean/refine/AspisSemanticExactPacking.lean:33`

```lean
theorem exactPackingBasis_u : exactPackingBasis.u=AspisWideTower.wideU
```

## semanticPackedLane_scalar

`docs/research/future-version/lean/refine/AspisSemanticExactPacking.lean:37`

```lean
theorem semanticPackedLane_scalar (pub : R0P.Public QM31Exact) (t : R0P.Trace QM31Exact)
    (b : Fin 1024) (g : Fin 24) :
    R0P.semanticPackedLane exactPackingBasis pub t b g =
      R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k => R0P.SemSource.scalarLaneAt pub (R0P.rowOpenings t b) (R0P.rowSel b) (4*g.val+k.val))
```

## semantic_laneAt_scalar

`docs/research/future-version/lean/refine/AspisSemanticExactPacking.lean:46`

```lean
theorem semantic_laneAt_scalar (pub : R0P.Public QM31Exact) (o : R0P.Openings QM31Exact)
    (sel : R0P.Sel QM31Exact) (lambda chi h1 : QM31Exact) (g : Fin 24) :
    R0P.SemSource.laneAt pub lambda chi exactPackingBasis o h1 sel ⟨4+g.val,by omega⟩ =
      R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k => R0P.SemSource.scalarLaneAt pub o sel (4*g.val+k.val))
```

## semantic_packed_model_refines

`docs/research/future-version/lean/refine/AspisSemanticPackedEndpoint.lean:12`

```lean
theorem semantic_packed_model_refines
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (point : Array aspis_core.field.QM31 10#usize)
    (cp : ∀ j, CanonQM31 (arrayAt point j))
    (hs : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point=.ok s)
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cu : ∀ j, CanonQM31 (arrayAt o.succ_z j))
    (cv : ∀ j, CanonQM31 (arrayAt o.xor12_z j))
    (ca : CanonM31 p.asset_id)
    (cw : CanonM31 (core.option.Option.unwrap_or p.withdrawal_amount 0#u32))
    (SemBFact_public_digest_packed : ∃ digests : Array aspis_core.field.QM31 2#usize,
      public_digest_packed p o s = .ok digests ∧
      (∀ j, CanonQM31 (arrayAt digests j)) ∧
      (∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup p o s j)) :
    ∃ out, semantic_packed p o s = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k => R0P.SemSource.scalarLaneAt (semanticPublic p) (semanticOpenings o)
          (R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))) (4*j.val+k.val)))
```

## semantic_packed_laneAt_refines

`docs/research/future-version/lean/refine/AspisSemanticPackedLane.lean:12`

```lean
theorem semantic_packed_laneAt_refines
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (point : Array aspis_core.field.QM31 10#usize)
    (cp : ∀ j, CanonQM31 (arrayAt point j))
    (hs : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point=.ok s)
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cu : ∀ j, CanonQM31 (arrayAt o.succ_z j))
    (cv : ∀ j, CanonQM31 (arrayAt o.xor12_z j))
    (ca : CanonM31 p.asset_id)
    (cw : CanonM31 (core.option.Option.unwrap_or p.withdrawal_amount 0#u32))
    (SemBFact_public_digest_packed : ∃ digests : Array aspis_core.field.QM31 2#usize,
      public_digest_packed p o s = .ok digests ∧
      (∀ j, CanonQM31 (arrayAt digests j)) ∧
      (∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup p o s j)) :
    ∃ out, semantic_packed p o s = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=
        R0P.SemSource.laneAt (semanticPublic p) 0 0 exactPackingBasis (semanticOpenings o) 0
          (R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))) ⟨4+j.val,by have
```

## semanticPackedValue_model

`docs/research/future-version/lean/refine/AspisSemanticPackedModel.lean:17`

```lean
theorem semanticPackedValue_model (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (point : Array aspis_core.field.QM31 10#usize) (s : Selectors)
    (cp : ∀ j, CanonQM31 (arrayAt point j))
    (hs : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point=.ok s)
    (g : Nat) :
    semanticPackedValue p o s g =
      R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k => R0P.SemSource.scalarLaneAt (semanticPublic p) (semanticOpenings o)
          (R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))) (4*g+k.val))
```

## poseidon_selectors_refines

`docs/research/future-version/lean/refine/AspisSemanticPoseidonSelector.lean:13`

```lean
theorem poseidon_selectors_refines (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (s : Selectors) (ch : ∀ j, CanonQM31 (arrayAt s.high j))
    (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ ps, poseidon_selectors s=.ok ps ∧ CanonQM31 ps.block ∧
      (∀ j, CanonQM31 (arrayAt ps.local j)) ∧
      absQM31 ps.block=highSum s 0 57 ∧ ps.local=s.low
```

## windowAt_bounded

`docs/research/future-version/lean/refine/AspisSemanticScalarWindows.lean:6`

```lean
private theorem windowAt_bounded (xs : List QM31Exact) (start i : Nat) :
    windowAt xs start i =
      if start ≤ i ∧ i < start+xs.length then (xs[i-start]?).getD 0 else 0
```

## scalarLaneAt_windows

`docs/research/future-version/lean/refine/AspisSemanticScalarWindows.lean:15`

```lean
theorem scalarLaneAt_windows (pub : R0P.Public QM31Exact) (o : R0P.Openings QM31Exact)
    (sel : R0P.Sel QM31Exact) (i : Nat) :
    R0P.SemSource.scalarLaneAt pub o sel i =
      (((((windowAt (R0P.scheduleFamily.residuals pub o sel) 0 i +
        windowAt (R0P.pathFamily.residuals pub o sel) 32 i) +
        windowAt (R0P.valueFamily.residuals pub o sel) 49 i) +
        windowAt (R0P.occupancyFamily.residuals pub o sel) 0 i) +
        windowAt (R0P.digestFamily.residuals pub o sel) 84 i) +
        windowAt (R0P.assetFamily.residuals pub o sel) 92 i)
```

## scalarLaneAt_packed_windows

`docs/research/future-version/lean/refine/AspisSemanticScalarWindows.lean:44`

```lean
theorem scalarLaneAt_packed_windows (pub : R0P.Public QM31Exact)
    (o : R0P.Openings QM31Exact) (sel : R0P.Sel QM31Exact) (g : Nat) :
    R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k => R0P.SemSource.scalarLaneAt pub o sel (4*g+k.val)) =
      (((((packedWindow (R0P.scheduleFamily.residuals pub o sel) 0 g +
        packedWindow (R0P.pathFamily.residuals pub o sel) 32 g) +
        packedWindow (R0P.valueFamily.residuals pub o sel) 49 g) +
        packedWindow (R0P.occupancyFamily.residuals pub o sel) 0 g) +
        packedWindow (R0P.digestFamily.residuals pub o sel) 84 g) +
        packedWindow (R0P.assetFamily.residuals pub o sel) 92 g)
```

## terminal_parts_model_refines

`docs/research/future-version/lean/refine/AspisSemanticTerminalModel.lean:14`

```lean
theorem terminal_parts_model_refines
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
      (∀ j, arrayAt o.z j=arrayAt claims ⟨j.val,by have
```

## verified_carried_fields

`docs/research/future-version/lean/refine/AspisSemanticVerifiedCarried.lean:10`

```lean
theorem verified_carried_fields (H : Oracle) (pub : Semantic.EmittedPublic)
    (bytes : Slice U8) (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_unobserved (dig H) pub bytes ()=.ok (.Ok sem)) :
    ∃ (p : r1_wire.Prefix) (t : T) (challenges : aspis_core.state_only_prefix.r0.Challenges),
      r1_wire.Prefix.parse bytes=.ok (.Ok p) ∧
    ∃ running alpha t1 claims vr25 extra vr26 before z0 z1 raw c2,
      r1_semantic.semantic_rounds (dig H) p t=.ok (.Ok (running,alpha,t1)) ∧
      r1_semantic.claims p = .ok (.Ok claims) ∧
      r1_wire.Prefix.validated_record p 25#u8 = .ok (.Ok vr25) ∧
      r1_wire.ValidatedRecord.decode_k 29#usize vr25 87#usize = .ok (.Ok extra) ∧
      r1_wire.Prefix.validated_record p 26#u8 = .ok (.Ok vr26) ∧
      r1_wire.ValidatedRecord.decode_k 29#usize vr26 0#usize = .ok (.Ok before) ∧
      r1_wire.Prefix.payload p 2#u8=.ok (.Ok raw) ∧
      (∃ converted, core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 raw=.ok converted ∧
        core.result.Result.unwrap core.fmt.DebugTryFromSliceError converted=.ok c2) ∧
      sem.claims = claims ∧ sem.extra = extra ∧ sem.before_z1 = before ∧
      sem.roots=Array.make 2#usize [p.c1_root,c2] ∧ sem.alpha=alpha ∧
      sem.z=Array.make 2#usize [z0,z1] ∧ sem.challenges=challenges
```

## windowAt_outside

`docs/research/future-version/lean/refine/AspisSemanticWindowAlgebra.lean:11`

```lean
theorem windowAt_outside (xs : List QM31Exact) (start i : Nat)
    (h : i < start ∨ start + xs.length ≤ i) : windowAt xs start i = 0
```

## windowAt_append

`docs/research/future-version/lean/refine/AspisSemanticWindowAlgebra.lean:19`

```lean
theorem windowAt_append (xs ys : List QM31Exact) (start i : Nat) :
    windowAt (xs ++ ys) start i =
      windowAt xs start i + windowAt ys (start+xs.length) i
```

## windowAt_map_mul

`docs/research/future-version/lean/refine/AspisSemanticWindowAlgebra.lean:35`

```lean
theorem windowAt_map_mul (xs : List QM31Exact) (w : QM31Exact) (start i : Nat) :
    windowAt (xs.map (w * ·)) start i = w * windowAt xs start i
```

## packedWindow_add

`docs/research/future-version/lean/refine/AspisSemanticWindowAlgebra.lean:43`

```lean
theorem packedWindow_add (xs ys : Nat → QM31Exact) (g : Nat) :
    R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k => xs (4*g+k.val)+ys (4*g+k.val)) =
    R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k => xs (4*g+k.val)) +
    R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k => ys (4*g+k.val))
```

## packedWindow_mul

`docs/research/future-version/lean/refine/AspisSemanticWindowAlgebra.lean:53`

```lean
theorem packedWindow_mul (xs : Nat → QM31Exact) (w : QM31Exact) (g : Nat) :
    R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k => w*xs (4*g+k.val)) =
    w * R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k => xs (4*g+k.val))
```

## packedWindow_append

`docs/research/future-version/lean/refine/AspisSemanticWindowPacking.lean:8`

```lean
theorem packedWindow_append (xs ys : List QM31Exact) (start g : Nat) :
    packedWindow (xs++ys) start g = packedWindow xs start g +
      packedWindow ys (start+xs.length) g
```

## packedWindow_map_mul

`docs/research/future-version/lean/refine/AspisSemanticWindowPacking.lean:15`

```lean
theorem packedWindow_map_mul (xs : List QM31Exact) (w : QM31Exact) (start g : Nat) :
    packedWindow (xs.map (w * ·)) start g = w*packedWindow xs start g
```

## packedWindow_digest

`docs/research/future-version/lean/refine/AspisSemanticWindowPacking.lean:22`

```lean
theorem packedWindow_digest (d : Fin 8 → QM31Exact) (g : Nat) :
    packedWindow (List.ofFn d) 84 g =
      (if g=21 then R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact)
        AspisWideTower.wideU (fun k : Fin 4 => d ⟨k.val,by omega⟩) else 0) +
      (if g=22 then R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact)
        AspisWideTower.wideU (fun k : Fin 4 => d ⟨4+k.val,by omega⟩) else 0)
```
