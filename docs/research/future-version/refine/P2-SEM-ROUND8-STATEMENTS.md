# Round-eight declaration statements

All names below are in AspisRefine.Semantic. Source/model classification and hypothesis justifications are in P2-SEM-ROUND8.md. Definitions are coordinate abstractions or local source/model expressions, not changes to the protocol model.

## packed_add_cell — AspisSemanticDigestInsert.lean:25

```lean
theorem packed_add_cell (packed : Array aspis_core.field.QM31 24#usize)
    (g : Usize) (hg : g.val<24) (x : aspis_core.field.QM31)
    (cp : ∀ j, CanonQM31 (arrayAt packed j)) (cx : CanonQM31 x) :
    ∃ out, (do
      let old ← Array.index_usize packed g
      let sum ← aspis_core.field.QM31.add old x
      Array.update packed g sum) = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=absQM31 (arrayAt packed j)+
        if j.val=g.val then absQM31 x else 0)
```

## digest_insert_refines — AspisSemanticDigestInsert.lean:47

```lean
theorem digest_insert_refines (packed : Array aspis_core.field.QM31 24#usize)
    (digests : Array aspis_core.field.QM31 2#usize)
    (cp : ∀ j, CanonQM31 (arrayAt packed j)) (cd : ∀ j, CanonQM31 (arrayAt digests j)) :
    ∃ out, digestInsertSource packed digests = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=(absQM31 (arrayAt packed j)+
        if j.val=21 then absQM31 (arrayAt digests ⟨0,by scalar_tac⟩) else 0)+
        if j.val=22 then absQM31 (arrayAt digests ⟨1,by scalar_tac⟩) else 0)
```

## semantic_packed_factor — AspisSemanticPacked.lean:31

```lean
theorem semantic_packed_factor (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) :
    semantic_packed p o s=semanticPackedSource p o s
```

## semantic_packed_refines — AspisSemanticPacked.lean:65

```lean
theorem semantic_packed_refines
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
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
      (∀ j, absQM31 (arrayAt out j)=semanticPackedValue p o s j.val)
```

## selector_expand_refines — AspisSemanticPointSelectors.lean:11

```lean
theorem selector_expand_refines (N : Usize) (coords : Slice aspis_core.field.QM31)
    (hc : ∀ x ∈ coords.val, CanonQM31 x) (hn : N.val≤64) (hpos : 0<N.val)
    (hb : 2^coords.val.length≤N.val) :
    ∃ out, Selectors.expand N coords=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=selectorExpandValue coords.val 1
        (fun j => if j.val=0 then 1 else 0) j)
```

## point_selectors_refines — AspisSemanticPointSelectors.lean:49

```lean
theorem point_selectors_refines (point : Array aspis_core.field.QM31 10#usize)
    (hc : ∀ j, CanonQM31 (arrayAt point j)) :
    ∃ s, Selectors.boxed_at_point point=.ok s ∧
      (∀ j, CanonQM31 (arrayAt s.high j)) ∧
      (∀ j, CanonQM31 (arrayAt s.low j)) ∧
      (∀ j, absQM31 (arrayAt s.high j)=selectorExpandValue (point.val.take 6) 1
        (fun j => if j.val=0 then 1 else 0) j) ∧
      (∀ j, absQM31 (arrayAt s.low j)=selectorExpandValue (point.val.drop 6) 1
        (fun j => if j.val=0 then 1 else 0) j)
```

## lift_base_refines — AspisSemanticScalarFinish.lean:64

```lean
theorem lift_base_refines (x : aspis_core.field.M31) (hx : CanonM31 x) :
    ∃ out, lift_m31 x = .ok out ∧ CanonQM31 out ∧
      absQM31 out = (⟨⟨absM31 x,0⟩,0⟩ : QM31Exact)
```

## scalar_finish_refines — AspisSemanticScalarFinish.lean:72

```lean
theorem scalar_finish_refines (pub : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (packed : Array aspis_core.field.QM31 24#usize)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cp : ∀ j, CanonQM31 (arrayAt packed j))
    (ca : CanonM31 pub.asset_id)
    (cw : CanonM31 (core.option.Option.unwrap_or pub.withdrawal_amount 0#u32)) :
    let row := R0P.copySelectorRow (absSelectors s)
    let diff := absQM31 (arrayAt o.z ⟨1,by scalar_tac⟩) - (⟨⟨absM31 pub.asset_id,0⟩,0⟩ : QM31Exact)
    let wd := absQM31 (arrayAt o.z ⟨10,by scalar_tac⟩) -
      (⟨⟨absM31 (core.option.Option.unwrap_or pub.withdrawal_amount 0#u32),0⟩,0⟩ : QM31Exact)
    ∃ out, scalarFinishSource packed pub o s = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=absQM31 (arrayAt packed j)+packedWindow
        (R0P.assetScalarLanes (absVariant pub.variant) (core.option.Option.is_some pub.withdrawal_amount)
          (row 44*diff) (row 508*diff) (row 460*diff) (row 1010*wd)) 92 j.val)
```

## high_sum_model — AspisSemanticScheduleModel.lean:16

```lean
theorem high_sum_model (s : Selectors) (sel : R0P.Sel QM31Exact)
    (hhigh : ∀ j : Fin 64, absQM31 (arrayAt s.high j)=R0P.g2High sel j)
    (start count : Nat) (hb : start+count≤64) :
    highSum s start count=R0P.g2SumHigh sel start count hb
```

## point_schedule_model — AspisSemanticScheduleModel.lean:29

```lean
theorem point_schedule_model (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (point : Array aspis_core.field.QM31 10#usize) (s : Selectors)
    (cp : ∀ j, CanonQM31 (arrayAt point j))
    (hs : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point=.ok s) :
    (∀ j, scheduleInitialValues p.variant o s j =
      R0P.scheduleInitial (absVariant p.variant) (semanticOpenings o)
        (selAt (fun j => absQM31 (arrayAt point j))) j) ∧
    (∀ j, scheduleAbsorptionValues p.variant o s j =
      R0P.scheduleAbsorption (absVariant p.variant) (semanticOpenings o)
        (selAt (fun j => absQM31 (arrayAt point j))) j)
```

## selector_bitWeight_succ — AspisSemanticSelectorBits.lean:12

```lean
theorem selector_bitWeight_succ (n : Nat) (v : Fin (n+1) → QM31Exact) (r : Nat) :
    bitWeight (n+1) v r = bitWeight n (fun c => v c.castSucc) (r/2)*
      bitFactor (r.testBit 0) (v (Fin.last n))
```

## selector_bitValue_append — AspisSemanticSelectorBits.lean:30

```lean
theorem selector_bitValue_append (xs : List aspis_core.field.QM31)
    (x : aspis_core.field.QM31) (r : Nat) :
    selectorBitValue (xs++[x]) r=selectorBitValue xs (r/2)*bitFactor (r.testBit 0) (absQM31 x)
```

## selector_bitFactor_zero — AspisSemanticSelectorBits.lean:42

```lean
theorem selector_bitFactor_zero (r : Nat) (x : QM31Exact) :
    bitFactor (r.testBit 0) x=(if r%2=0 then 1-x else x)
```

## selector_expand_append — AspisSemanticSelectorBits.lean:49

```lean
theorem selector_expand_append {n : Nat} (xs ys : List aspis_core.field.QM31)
    (count : Nat) (f : Fin n → QM31Exact) :
    selectorExpandValue (xs++ys) count f =
      selectorExpandValue ys (2^xs.length*count) (selectorExpandValue xs count f)
```

## selector_expand_bits — AspisSemanticSelectorBits.lean:62

```lean
theorem selector_expand_bits {n : Nat} (xs : List aspis_core.field.QM31) (j : Fin n) :
    selectorExpandValue xs 1 (fun j => if j.val=0 then 1 else 0) j =
      if j.val<2^xs.length then selectorBitValue xs j.val else 0
```

## selector_expand_loop_refines — AspisSemanticSelectorExpand.lean:24

```lean
theorem selector_expand_loop_refines {N : Usize}
    (it : core.slice.iter.Iter aspis_core.field.QM31)
    (a : Array aspis_core.field.QM31 N) (len : Usize)
    (hc : ∀ x ∈ it.slice.val, CanonQM31 x)
    (ca : ∀ j, CanonQM31 (arrayAt a j)) (hn : N.val≤64)
    (hb : len.val*2^(it.slice.val.length-it.i)≤N.val) :
    ∃ out, Selectors.expand_loop0 it a len=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=selectorExpandValue (it.slice.val.drop it.i) len.val
        (fun j => absQM31 (arrayAt a j)) j)
```

## point_selectors_model — AspisSemanticSelectorModel.lean:13

```lean
theorem point_selectors_model (point : Array aspis_core.field.QM31 10#usize)
    (hc : ∀ j, CanonQM31 (arrayAt point j)) :
    ∃ s, Selectors.boxed_at_point point=.ok s ∧
      (∀ j, CanonQM31 (arrayAt s.high j)) ∧
      (∀ j, CanonQM31 (arrayAt s.low j)) ∧
      absSelectors s=R0P.copySelectors (selAt (fun j => absQM31 (arrayAt point j))) ∧
      R0P.copySelectorRow (absSelectors s)=selAt (fun j => absQM31 (arrayAt point j))
```

## selector_split_refines — AspisSemanticSelectorSplit.lean:23

```lean
theorem selector_split_refines {N : Usize} (a : Array aspis_core.field.QM31 N)
    (p : aspis_core.field.PreparedQm31Multiplier) (x : aspis_core.field.QM31)
    (i : Usize) (hp : PreparedInv p x) (ca : ∀ j, CanonQM31 (arrayAt a j))
    (hn : N.val≤64) (hi : 2*i.val≤N.val) :
    ∃ out, Selectors.expand_loop0_loop0 a p i=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=selectorSplitValue a x i.val j)
```
