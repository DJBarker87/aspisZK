# P2-SEM-B Round 2 checked statements

Each declaration below is copied from its checked source. The full elaborated `#check` output and axiom output are retained in the selected successful compile entry in COMPILES. Canonicality is the arithmetic input domain named in the lane brief; finite bounds on helper declarations are discharged at their actual callers. Prepared multiplier invariants occur only on reused internal helpers, never on the final digest producer. No native execution equation or model output is a hypothesis of the final digest producer.

## SemBFact_append_levels_packed_selector_tensor

docs/research/future-version/lean/refine/AspisSemBAppend.lean:8

```lean
theorem SemBFact_append_levels_packed_selector_tensor
    (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (index : U64) (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : Array aspis_core.field.QM31 64#usize)
    (co : ∀ j, CanonQM31 (arrayAt opened j)) (ch : ∀ j, CanonQM31 (arrayAt high j))
    (cf : ∀ k j, CanonM31 (arrayAt (arrayAt frontier k) j)) :
    ∃ out, append_levels_packed_selector_tensor index frontier opened high=.ok out ∧
      (∀ (side : Bool) j, CanonQM31 (arrayAt (if side then out.2 else out.1) j)) ∧
      (∀ (side : Bool) (j : Fin 2), absQM31 (arrayAt (if side then out.2 else out.1) j)=
        semBAppendSum index frontier opened high 0 side j)
```

## semB_level_cast

docs/research/future-version/lean/refine/AspisSemBAppendFactor.lean:12

```lean
theorem semB_level_cast (level : Usize) (hl : level.val<20) :
    (UScalar.cast .U32 level).val=level.val
```

## semB_append_factor

docs/research/future-version/lean/refine/AspisSemBAppendFactor.lean:19

```lean
theorem semB_append_factor (index : U64) (level : Usize)
    (frontier : Array aspis_core.field.M31 8#usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : aspis_core.field.QM31)
    (hl : level.val<20) (ch : CanonQM31 high) :
    append_level_packed_selector_tensor index level frontier opened high =
      if (index.val >>> level.val) &&& 1=0 then
        (do let expected ← empty_root level
            let a ← semBRightSource expected opened high
            .ok (a,Array.repeat 2#usize aspis_core.field.QM31.ZERO))
      else (do let a ← left_digest_packed_selector_tensor high opened frontier
               .ok (Array.repeat 2#usize aspis_core.field.QM31.ZERO,a))
```

## SemBFact_append_level_packed_selector_tensor

docs/research/future-version/lean/refine/AspisSemBAppendLevel.lean:30

```lean
theorem SemBFact_append_level_packed_selector_tensor
    (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (index : U64) (level : Usize)
    (frontier : Array aspis_core.field.M31 8#usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : aspis_core.field.QM31)
    (hl : level.val<20) (ch : CanonQM31 high)
    (co : ∀ j, CanonQM31 (arrayAt opened j))
    (cf : ∀ j, CanonM31 (arrayAt frontier j)) :
    ∃ out, append_level_packed_selector_tensor index level frontier opened high=.ok out ∧
      (∀ (side : Bool) j, CanonQM31 (arrayAt (if side then out.2 else out.1) j)) ∧
      (∀ (side : Bool) (j : Fin 2), absQM31 (arrayAt (if side then out.2 else out.1) j)=
        semBAppendTerm index ⟨level.val,hl⟩ frontier opened high side j)
```

## semB_append_sum_step

docs/research/future-version/lean/refine/AspisSemBAppendSum.lean:18

```lean
theorem semB_append_sum_step (index : U64)
    (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : Array aspis_core.field.QM31 64#usize)
    (start : Nat) (h : start<20) (side : Bool) (j : Fin 2) :
    semBAppendSum index frontier opened high start side j =
      semBAppendTerm index ⟨start,h⟩ (arrayAt frontier ⟨start,by scalar_tac⟩) opened
        (arrayAt high ⟨34+start,by scalar_tac⟩) side j+
      semBAppendSum index frontier opened high (start+1) side j
```

## semB_append_body

docs/research/future-version/lean/refine/AspisSemBAppendSum.lean:32

```lean
theorem semB_append_body (index : U64)
    (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : Array aspis_core.field.QM31 64#usize)
    (a b : Array aspis_core.field.QM31 2#usize) (level : Usize) :
    append_levels_packed_selector_tensor_loop.body index frontier opened high a b level =
      if level<20#usize then (do
        let f ← Array.index_usize frontier level
        let h ← Array.index_usize high (Usize.wrapping_add 34#usize level)
        let (x,y) ← append_level_packed_selector_tensor index level f opened h
        let a1 ← semBAdd2 a x
        let b1 ← semBAdd2 b y
        .ok (.cont (a1,b1,Usize.wrapping_add level 1#usize)))
      else .ok (.done (a,b))
```

## semB_append_loop

docs/research/future-version/lean/refine/AspisSemBAppendSum.lean:50

```lean
theorem semB_append_loop (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (index : U64) (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : Array aspis_core.field.QM31 64#usize)
    (a b : Array aspis_core.field.QM31 2#usize) (level : Usize)
    (co : ∀ j, CanonQM31 (arrayAt opened j)) (ch : ∀ j, CanonQM31 (arrayAt high j))
    (cf : ∀ k j, CanonM31 (arrayAt (arrayAt frontier k) j))
    (ca : ∀ j, CanonQM31 (arrayAt a j)) (cb : ∀ j, CanonQM31 (arrayAt b j)) :
    ∃ out, append_levels_packed_selector_tensor_loop index frontier opened high a b level=.ok out ∧
      (∀ (side : Bool) j, CanonQM31 (arrayAt (if side then out.2 else out.1) j)) ∧
      (∀ (side : Bool) (j : Fin 2), absQM31 (arrayAt (if side then out.2 else out.1) j)=
        absQM31 (arrayAt (if side then b else a) j)+semBAppendSum index frontier opened high level.val side j)
```

## semB_array_set

docs/research/future-version/lean/refine/AspisSemBArrayCells.lean:7

```lean
theorem semB_array_set {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (j : Fin n.val) :
    arrayAt (Aeneas.Std.Array.set a i v) j=if j.val=i.val then v else arrayAt a j
```

## semB_repeat_at

docs/research/future-version/lean/refine/AspisSemBArrayCells.lean:12

```lean
theorem semB_repeat_at {α : Type} (n : Usize) (v : α) (j : Fin n.val) :
    arrayAt (Array.repeat n v) j=v
```

## semB_read2_0

docs/research/future-version/lean/refine/AspisSemBArraySmall.lean:6

```lean
theorem semB_read2_0 {α : Type} (a : Array α 2#usize) :
    Array.index_usize a 0#usize = .ok (arrayAt a ⟨0,by scalar_tac⟩)
```

## semB_update2_0

docs/research/future-version/lean/refine/AspisSemBArraySmall.lean:9

```lean
theorem semB_update2_0 {α : Type} (a : Array α 2#usize) (x : α) :
    Array.update a 0#usize x = .ok (Aeneas.Std.Array.set a 0#usize x)
```

## semB_read2_1

docs/research/future-version/lean/refine/AspisSemBArraySmall.lean:12

```lean
theorem semB_read2_1 {α : Type} (a : Array α 2#usize) :
    Array.index_usize a 1#usize = .ok (arrayAt a ⟨1,by scalar_tac⟩)
```

## semB_update2_1

docs/research/future-version/lean/refine/AspisSemBArraySmall.lean:15

```lean
theorem semB_update2_1 {α : Type} (a : Array α 2#usize) (x : α) :
    Array.update a 1#usize x = .ok (Aeneas.Std.Array.set a 1#usize x)
```

## semB_read3_0

docs/research/future-version/lean/refine/AspisSemBArraySmall.lean:18

```lean
theorem semB_read3_0 {α : Type} (a : Array α 3#usize) :
    Array.index_usize a 0#usize = .ok (arrayAt a ⟨0,by scalar_tac⟩)
```

## semB_read3_1

docs/research/future-version/lean/refine/AspisSemBArraySmall.lean:21

```lean
theorem semB_read3_1 {α : Type} (a : Array α 3#usize) :
    Array.index_usize a 1#usize = .ok (arrayAt a ⟨1,by scalar_tac⟩)
```

## semB_read3_2

docs/research/future-version/lean/refine/AspisSemBArraySmall.lean:24

```lean
theorem semB_read3_2 {α : Type} (a : Array α 3#usize) :
    Array.index_usize a 2#usize = .ok (arrayAt a ⟨2,by scalar_tac⟩)
```

## semB_m31_map

docs/research/future-version/lean/refine/AspisSemBEmptyRoot.lean:13

```lean
theorem semB_m31_map (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    {n : Usize} (a : Array U32 n) :
    core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleU32M31 a
      aspis_core.field.M31.constructor = .ok a
```

## semB_empty_table

docs/research/future-version/lean/refine/AspisSemBEmptyRoot.lean:45

```lean
theorem semB_empty_table (level : Fin 21) (j : Fin 8) :
    let a := arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1
      ⟨level.val,by have := level.isLt; scalar_tac⟩
    CanonM31 (arrayAt a ⟨j.val,by have := j.isLt; scalar_tac⟩) ∧
    (arrayAt a ⟨j.val,by have := j.isLt; scalar_tac⟩).val=R0P.emptyRootsNat level j
```

## SemBFact_empty_root

docs/research/future-version/lean/refine/AspisSemBEmptyRoot.lean:54

```lean
theorem SemBFact_empty_root (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (level : Usize) :
    if h : level.val<21 then
      ∃ out, empty_root level=.ok out ∧ (∀ j, CanonM31 (arrayAt out j)) ∧
        (∀ j : Fin 8, (arrayAt out ⟨j.val,by have := j.isLt; scalar_tac⟩).val=
          R0P.emptyRootsNat ⟨level.val,h⟩ j)
    else empty_root level=.fail .arrayOutOfBounds
```

## semB_empty_target

docs/research/future-version/lean/refine/AspisSemBEmptyTarget.lean:10

```lean
theorem semB_empty_target (level : Fin 20) (lane : Fin 8) :
    (R0P.emptyRootRightTarget level lane : QM31Exact)=
      if lane.val=7 then (R0P.emptyRootsNat level.castSucc lane : QM31Exact)+
        (aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK.val : QM31Exact)
      else (R0P.emptyRootsNat level.castSucc lane : QM31Exact)
```

## semB_add2

docs/research/future-version/lean/refine/AspisSemBPairAdd.lean:22

```lean
theorem semB_add2 (a b : Array aspis_core.field.QM31 2#usize)
    (ca : ∀ j, CanonQM31 (arrayAt a j)) (cb : ∀ j, CanonQM31 (arrayAt b j)) :
    ∃ out, semBAdd2 a b=.ok out ∧ (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=absQM31 (arrayAt a j)+absQM31 (arrayAt b j))
```

## SemBFact_Selectors_boxed_at_point

docs/research/future-version/lean/refine/AspisSemBPointSelectors.lean:10

```lean
theorem SemBFact_Selectors_boxed_at_point (point : Array aspis_core.field.QM31 10#usize)
    (hc : ∀ j, CanonQM31 (arrayAt point j)) :
    ∃ s, Selectors.boxed_at_point point=.ok s ∧
      (∀ j, CanonQM31 (arrayAt s.high j)) ∧ (∀ j, CanonQM31 (arrayAt s.low j)) ∧
      absSelectors s=R0P.copySelectors (R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))) ∧
      R0P.copySelectorRow (absSelectors s)=R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))
```

## SemBFact_Selectors_at_point

docs/research/future-version/lean/refine/AspisSemBPointSelectors.lean:18

```lean
theorem SemBFact_Selectors_at_point (point : Array aspis_core.field.QM31 10#usize)
    (hc : ∀ j, CanonQM31 (arrayAt point j)) :
    ∃ s, Selectors.at_point point=.ok s ∧
      (∀ j, CanonQM31 (arrayAt s.high j)) ∧ (∀ j, CanonQM31 (arrayAt s.low j)) ∧
      absSelectors s=R0P.copySelectors (R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))) ∧
      R0P.copySelectorRow (absSelectors s)=R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))
```

## SemBFact_public_digest_packed

docs/research/future-version/lean/refine/AspisSemBPublicDigest.lean:11

```lean
theorem SemBFact_public_digest_packed (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (p : SemanticPublic) (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (co : ∀ j, CanonQM31 (arrayAt o.z j))
    (ca : ∀ j, CanonM31 (arrayAt p.anchor j)) (cn : ∀ j, CanonM31 (arrayAt p.nullifier j))
    (cr : ∀ r, p.recipient=some r → ∀ j, CanonM31 (arrayAt r j))
    (cc : ∀ j, CanonM31 (arrayAt p.change j))
    (cf : ∀ k j, CanonM31 (arrayAt (arrayAt p.transition.live_snapshot.frontier k) j))
    (ct : ∀ j, CanonM31 (arrayAt p.transition.candidate_afterstate.next_root j))
    (cu : ∀ k j, CanonM31 (arrayAt (arrayAt p.transition.candidate_afterstate.next_frontier k) j)) :
    ∃ out, public_digest_packed p o s=.ok out ∧ (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 2, absQM31 (arrayAt out j)=semanticDigestGroup p o s j)
```

## semB_g2_div

docs/research/future-version/lean/refine/AspisSemBPublicEquality.lean:13

```lean
theorem semB_g2_div (h : Fin 64) (l : Fin 16) : (R0P.g2Row h l).val/16=h.val
```

## semB_g2_mod

docs/research/future-version/lean/refine/AspisSemBPublicEquality.lean:17

```lean
theorem semB_g2_mod (h : Fin 64) (l : Fin 16) : (R0P.g2Row h l).val%16=l.val
```

## semB_public_model

docs/research/future-version/lean/refine/AspisSemBPublicEquality.lean:22

```lean
theorem semB_public_model (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) (j : Fin 2) :
    semBPublicValue p o s j=semanticDigestGroup p o s j
```

## semB_public_factor

docs/research/future-version/lean/refine/AspisSemBPublicFactor.lean:67

```lean
theorem semB_public_factor (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) :
    public_digest_packed p o s=semBPublicSource p o s
```

## semB_base_cast

docs/research/future-version/lean/refine/AspisSemBPublicModel.lean:35

```lean
theorem semB_base_cast (x : aspis_core.field.M31) : semanticBase x=(x.val : QM31Exact)
```

## semB_row_g2

docs/research/future-version/lean/refine/AspisSemBPublicModel.lean:38

```lean
theorem semB_row_g2 (s : Selectors) (h : Fin 64) (l : Fin 16) :
    R0P.copySelectorRow (absSelectors s) (R0P.g2Row h l)=
      absQM31 (arrayAt s.high h)*absQM31 (arrayAt s.low l)
```

## semB_frontier_term

docs/research/future-version/lean/refine/AspisSemBPublicModel.lean:47

```lean
theorem semB_frontier_term (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (j : Fin 2) (level : Fin 20) :
    R0P.copySelectorRow (absSelectors s) (R0P.digestRow (semanticPublic p) (.frontier level)) *
      R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k : Fin 4 =>
        (semanticOpenings o).z ⟨(R0P.digestStart (semanticPublic p) (.frontier level)).val+(4*j.val+k.val),
          by have := (R0P.digestStart (semanticPublic p) (.frontier level)).isLt; have := j.isLt; have := k.isLt; omega⟩-
        R0P.digestTarget (semanticPublic p) (.frontier level)
          ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; omega⟩) =
    absQM31 (arrayAt s.low ⟨0,by scalar_tac⟩) * semBAppendTerm p.transition.live_snapshot.next_pair_index level
      (arrayAt p.transition.live_snapshot.frontier ⟨level.val,by have := level.isLt; scalar_tac⟩) o.z
      (arrayAt s.high ⟨34+level.val,by have := level.isLt; scalar_tac⟩) false j+
    absQM31 (arrayAt s.low ⟨12,by scalar_tac⟩) * semBAppendTerm p.transition.live_snapshot.next_pair_index level
      (arrayAt p.transition.live_snapshot.frontier ⟨level.val,by have := level.isLt; scalar_tac⟩) o.z
      (arrayAt s.high ⟨34+level.val,by have := level.isLt; scalar_tac⟩) true j
```

## semB_public_native

docs/research/future-version/lean/refine/AspisSemBPublicNative.lean:13

```lean
theorem semB_public_native (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (p : SemanticPublic) (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (co : ∀ j, CanonQM31 (arrayAt o.z j))
    (ca : ∀ j, CanonM31 (arrayAt p.anchor j)) (cn : ∀ j, CanonM31 (arrayAt p.nullifier j))
    (cr : ∀ r, p.recipient=some r → ∀ j, CanonM31 (arrayAt r j))
    (cc : ∀ j, CanonM31 (arrayAt p.change j))
    (cf : ∀ k j, CanonM31 (arrayAt (arrayAt p.transition.live_snapshot.frontier k) j))
    (ct : ∀ j, CanonM31 (arrayAt p.transition.candidate_afterstate.next_root j))
    (cu : ∀ k j, CanonM31 (arrayAt (arrayAt p.transition.candidate_afterstate.next_frontier k) j)) :
    ∃ out, public_digest_packed p o s=.ok out ∧ (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 2, absQM31 (arrayAt out j)=semBPublicValue p o s j)
```

## semB_right_digest

docs/research/future-version/lean/refine/AspisSemBRightDigest.lean:82

```lean
theorem semB_right_digest (high : aspis_core.field.QM31)
    (opened : Array aspis_core.field.QM31 16#usize) (expected : Array aspis_core.field.M31 8#usize)
    (ch : CanonQM31 high) (co : ∀ j, CanonQM31 (arrayAt opened j))
    (ce : ∀ j, CanonM31 (arrayAt expected j)) :
    ∃ out, semBRightSource expected opened high=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 2, absQM31 (arrayAt out j)=absQM31 high *
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 =>
            absQM31 (arrayAt opened ⟨8+(4*j.val+k.val),by have := j.isLt; have := k.isLt; scalar_tac⟩)-
            (if (4*j.val+k.val)=7 then
              ((arrayAt expected ⟨7,by scalar_tac⟩).val : QM31Exact)+
                (aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK.val : QM31Exact)
            else ((arrayAt expected ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; scalar_tac⟩).val : QM31Exact))))
```

## semB_weighted_add2

docs/research/future-version/lean/refine/AspisSemBWeightedAdd.lean:10

```lean
theorem semB_weighted_add2 (a b : Array aspis_core.field.QM31 2#usize)
    (low : aspis_core.field.QM31) (cl : CanonQM31 low)
    (ca : ∀ j, CanonQM31 (arrayAt a j)) (cb : ∀ j, CanonQM31 (arrayAt b j)) :
    ∃ out, semBWeightedAdd2 a b low=.ok out ∧ (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=absQM31 (arrayAt a j)+absQM31 low*absQM31 (arrayAt b j))
```
