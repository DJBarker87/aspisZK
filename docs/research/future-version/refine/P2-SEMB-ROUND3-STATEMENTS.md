# P2-SEM-B Round 3 checked statements

Each declaration below is copied from its checked source. The full elaborated `#check` output and axiom output are retained in the selected successful compile entry in COMPILES. Canonicality is the arithmetic input domain named in the lane brief; finite helper bounds are explicit; proved complete producers discharge their own caller premises. Unused general helpers do not establish caller closure. No native execution equation or model output is a hypothesis of the complete active, coordinate-table or link-weight producers.

## SemBFact_Selectors_active_mask_basis

docs/research/future-version/lean/refine/AspisSemBActive.lean:13

```lean
theorem SemBFact_Selectors_active_mask_basis (s : Selectors)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ out, Selectors.active_mask_basis s=.ok out ∧ CanonQM31 out ∧
      absQM31 out=R0P.copyActiveLiteral (absSelectors s)
```

## SemBFact_Selectors_active

docs/research/future-version/lean/refine/AspisSemBActive.lean:31

```lean
theorem SemBFact_Selectors_active (s : Selectors)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ out, Selectors.active s=.ok out ∧ CanonQM31 out ∧
      absQM31 out=R0P.copyActiveLiteral (absSelectors s)
```

## semB_group_keys_unique

docs/research/future-version/lean/refine/AspisSemBCopyCoordinates.lean:24

```lean
theorem semB_group_keys_unique (a b : Fin 30) (h : semBGroupKey a=semBGroupKey b) : a=b
```

## semB_pattern_keys_unique

docs/research/future-version/lean/refine/AspisSemBCopyCoordinates.lean:28

```lean
theorem semB_pattern_keys_unique (a b : Fin 43) (h : semBPatternKey a=semBPatternKey b) : a=b
```

## semB_group_key_source

docs/research/future-version/lean/refine/AspisSemBCopyCoordinates.lean:32

```lean
theorem semB_group_key_source (i : Fin 30) :
    (arrayAt COPY_GROUP_LOCAL_COORDINATE_GROUPS ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBGroupKey i).1.val ∧
    (arrayAt COPY_GROUP_LOCAL_COORDINATE_LOCALS ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBGroupKey i).2.val
```

## semB_pattern_key_source

docs/research/future-version/lean/refine/AspisSemBCopyCoordinates.lean:37

```lean
theorem semB_pattern_key_source (i : Fin 43) :
    (arrayAt COPY_PATTERN_LOCAL_COORDINATE_GROUPS ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBPatternKey i).1.val ∧
    (arrayAt COPY_PATTERN_LOCAL_COORDINATE_PATTERNS ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBPatternKey i).2.1.val ∧
    (arrayAt COPY_PATTERN_LOCAL_COORDINATE_LOCALS ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBPatternKey i).2.2.val ∧
    (arrayAt COPY_PATTERN_LOCAL_OUTPUT_COORDINATES ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBPatternOut i).val
```

## semB_endpoint_group_key

docs/research/future-version/lean/refine/AspisSemBCopyCoordinates.lean:44

```lean
theorem semB_endpoint_group_key (i : Fin 136) (side : Bool) :
    (semBGroupKey (semBEndpointGroup i side)).1.val=
      (if side then 2 else 0)+(semBNativeEndpoint i side).slot.val ∧
    (semBGroupKey (semBEndpointGroup i side)).2.val=(semBNativeEndpoint i side).row.val%16
```

## semB_endpoint_pattern_key

docs/research/future-version/lean/refine/AspisSemBCopyCoordinates.lean:50

```lean
theorem semB_endpoint_pattern_key (i : Fin 136) (side : Bool) :
    (semBPatternKey (semBEndpointPattern i side)).1.val=
      (if side then 2 else 0)+(semBNativeEndpoint i side).slot.val ∧
    (semBPatternKey (semBEndpointPattern i side)).2.1.val=(semBNativeEndpoint i side).pattern.val ∧
    (semBPatternKey (semBEndpointPattern i side)).2.2.val=(semBNativeEndpoint i side).row.val%16
```

## semB_pattern_output_key

docs/research/future-version/lean/refine/AspisSemBCopyCoordinates.lean:57

```lean
theorem semB_pattern_output_key (i : Fin 43) :
    semBPatternId (semBPatternOut i)=(semBPatternKey i).2.1 ∧
    semBPatternOffset ⟨(semBPatternKey i).1.val,by have := (semBPatternKey i).1.isLt; omega⟩≤(semBPatternOut i).val ∧
    (semBPatternOut i).val<semBPatternOffset ⟨(semBPatternKey i).1.val+1,by have := (semBPatternKey i).1.isLt; omega⟩
```

## semB_copy_endpoint_slot

docs/research/future-version/lean/refine/AspisSemBCopyFold.lean:8

```lean
theorem semB_copy_endpoint_slot (values weights : Fin 2 → QM31Exact)
    (endpoint : R0P.CopyEndpoint) (tag : Nat) (weight : QM31Exact)
    (patterns : Fin 14 → QM31Exact) (selectors : R0P.CopySelectors QM31Exact) (j : Fin 2) :
    (R0P.copyAccumulateEndpoint values weights endpoint tag weight patterns selectors).1 j=
      values j+(if j=endpoint.slot then
        R0P.copySelectorRow selectors endpoint.row*((tag : QM31Exact)+patterns endpoint.pattern) else 0) ∧
    (R0P.copyAccumulateEndpoint values weights endpoint tag weight patterns selectors).2 j=
      weights j+(if j=endpoint.slot then R0P.copySelectorRow selectors endpoint.row*weight else 0)
```

## semB_copy_fold_step

docs/research/future-version/lean/refine/AspisSemBCopyFold.lean:44

```lean
theorem semB_copy_fold_step (patterns : Fin 14 → QM31Exact) (selectors : R0P.CopySelectors QM31Exact)
    (index : Nat) (variant : R0P.Variant) (row : R0P.CopyRowExtension QM31Exact)
    (link : R0P.CopyLink) (weight side : Bool) (j : Fin 2) :
    semBCopyRowCell (semBCopyFoldStep patterns selectors index variant row link) weight side j=
      semBCopyRowCell row weight side j+semBCopyLinkCell patterns selectors index variant weight side j link
```

## semB_copy_fold_sum

docs/research/future-version/lean/refine/AspisSemBCopyFold.lean:57

```lean
theorem semB_copy_fold_sum (links : List R0P.CopyLink) (patterns : Fin 14 → QM31Exact)
    (selectors : R0P.CopySelectors QM31Exact) (index : Nat) (variant : R0P.Variant)
    (row : R0P.CopyRowExtension QM31Exact) (weight side : Bool) (j : Fin 2) :
    semBCopyRowCell (links.foldl (semBCopyFoldStep patterns selectors index variant) row) weight side j=
      semBCopyRowCell row weight side j+
        (links.map (semBCopyLinkCell patterns selectors index variant weight side j)).sum
```

## semB_key_lookup_key

docs/research/future-version/lean/refine/AspisSemBCopyKeyPrefix.lean:12

```lean
theorem semB_key_lookup_key {α β : Type} (key : α → β) (hi : Function.Injective key) (a : α) :
    semBKeyLookup key (key a)=some a
```

## semB_key_lookup_sound

docs/research/future-version/lean/refine/AspisSemBCopyKeyPrefix.lean:21

```lean
theorem semB_key_lookup_sound {α β : Type} (key : α → β) (b : β) (a : α)
    (h : semBKeyLookup key b=some a) : key a=b
```

## semB_index_byte_cast

docs/research/future-version/lean/refine/AspisSemBCopyKeyPrefix.lean:32

```lean
theorem semB_index_byte_cast (i : Usize) : UScalar.cast .U8 i=semBIndexByte i.val
```

## semB_key_prefix_step

docs/research/future-version/lean/refine/AspisSemBCopyKeyPrefix.lean:44

```lean
theorem semB_key_prefix_step {N : Nat} {β : Type} [DecidableEq β] (key : Fin N → β) (hi : Function.Injective key)
    (n : Nat) (hn : n<N) (b : β) :
    semBKeyPrefix key (n+1) b=if b=key ⟨n,hn⟩ then semBIndexByte n else semBKeyPrefix key n b
```

## semB_key_prefix_zero

docs/research/future-version/lean/refine/AspisSemBCopyKeyPrefix.lean:67

```lean
theorem semB_key_prefix_zero {N : Nat} {β : Type} (key : Fin N → β) (b : β) :
    semBKeyPrefix key 0 b=core.num.U8.MAX
```

## semB_copy_links_length

docs/research/future-version/lean/refine/AspisSemBCopyLinks.lean:8

```lean
theorem semB_copy_links_length : R0P.copyLinks.length=136
```

## semB_copy_link_registry

docs/research/future-version/lean/refine/AspisSemBCopyLinks.lean:17

```lean
theorem semB_copy_link_registry (i : Fin 136) :
    (semBNativeLink i).tag.val=(semBModelLink i).tag ∧
    (semBNativeLink i).weight_kind.val=(semBModelLink i).weightKind.val ∧
    (semBNativeLink i).weight_level.val=(semBModelLink i).weightLevel ∧
    (semBNativeLink i).producer.row.val=(semBModelLink i).producer.row.val ∧
    (semBNativeLink i).producer.slot.val=(semBModelLink i).producer.slot.val ∧
    (semBNativeLink i).producer.pattern.val=(semBModelLink i).producer.pattern.val ∧
    (semBNativeLink i).consumer.row.val=(semBModelLink i).consumer.row.val ∧
    (semBNativeLink i).consumer.slot.val=(semBModelLink i).consumer.slot.val ∧
    (semBNativeLink i).consumer.pattern.val=(semBModelLink i).consumer.pattern.val
```

## semB_copy_link_bounds

docs/research/future-version/lean/refine/AspisSemBCopyLinks.lean:29

```lean
theorem semB_copy_link_bounds (i : Fin 136) :
    CanonM31 (semBNativeLink i).tag ∧ (semBNativeLink i).weight_kind.val<5 ∧
    (semBNativeLink i).weight_level.val<64 ∧
    (semBNativeLink i).producer.row.val<1024 ∧ (semBNativeLink i).producer.slot.val<2 ∧
    (semBNativeLink i).producer.pattern.val<14 ∧
    (semBNativeLink i).consumer.row.val<1024 ∧ (semBNativeLink i).consumer.slot.val<2 ∧
    (semBNativeLink i).consumer.pattern.val<14
```

## semB_pattern_offsets

docs/research/future-version/lean/refine/AspisSemBCopyPatternData.lean:14

```lean
theorem semB_pattern_offsets (g : Fin 5) :
    (arrayAt COPY_PATTERN_GROUP_OFFSETS ⟨g.val,by have := g.isLt; scalar_tac⟩).val=semBPatternOffset g
```

## semB_pattern_ids

docs/research/future-version/lean/refine/AspisSemBCopyPatternData.lean:18

```lean
theorem semB_pattern_ids (k : Fin 26) :
    (arrayAt COPY_PATTERN_COORDINATE_PATTERNS ⟨k.val,by have := k.isLt; scalar_tac⟩).val=(semBPatternId k).val
```

## semB_pattern_group_bounds

docs/research/future-version/lean/refine/AspisSemBCopyPatternData.lean:22

```lean
theorem semB_pattern_group_bounds (g : Fin 4) :
    semBPatternOffset ⟨g.val,by omega⟩≤semBPatternOffset ⟨g.val+1,by omega⟩ ∧
    semBPatternOffset ⟨g.val+1,by omega⟩≤26
```

## semB_pattern_range_step

docs/research/future-version/lean/refine/AspisSemBCopyPatternData.lean:37

```lean
theorem semB_pattern_range_step (selectors : Array aspis_core.field.QM31 26#usize)
    (patterns : Array aspis_core.field.QM31 14#usize) (start stop : Nat) (hs : start<stop) :
    semBPatternRange selectors patterns start stop=semBPatternTerm selectors patterns start+
      semBPatternRange selectors patterns (start+1) stop
```

## semB_copy_pattern_outer

docs/research/future-version/lean/refine/AspisSemBCopyPatternFinish.lean:16

```lean
theorem semB_copy_pattern_outer (values : Array aspis_core.field.QM31 4#usize)
    (selectors : Array aspis_core.field.QM31 26#usize) (patterns : Array aspis_core.field.QM31 14#usize)
    (group : Usize)
    (cv : ∀ j, CanonQM31 (arrayAt values j)) (cs : ∀ j, CanonQM31 (arrayAt selectors j))
    (cp : ∀ j, CanonQM31 (arrayAt patterns j)) :
    ∃ out, finish_pattern_basis_values_loop0 values selectors patterns group=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 4, absQM31 (arrayAt out j)=absQM31 (arrayAt values j)+
        if group.val≤j.val then semBPatternGroupValue selectors patterns j else 0)
```

## SemBFact_finish_pattern_basis_values

docs/research/future-version/lean/refine/AspisSemBCopyPatternFinish.lean:68

```lean
theorem SemBFact_finish_pattern_basis_values (values : Array aspis_core.field.QM31 4#usize)
    (selectors : Array aspis_core.field.QM31 26#usize) (patterns : Array aspis_core.field.QM31 14#usize)
    (cv : ∀ j, CanonQM31 (arrayAt values j)) (cs : ∀ j, CanonQM31 (arrayAt selectors j))
    (cp : ∀ j, CanonQM31 (arrayAt patterns j)) :
    ∃ out, finish_pattern_basis_values values selectors patterns=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 4, absQM31 (arrayAt out j)=absQM31 (arrayAt values j)+semBPatternGroupValue selectors patterns j)
```

## semB_copy_pattern_inner

docs/research/future-version/lean/refine/AspisSemBCopyPatternInner.lean:13

```lean
theorem semB_copy_pattern_inner (values : Array aspis_core.field.QM31 4#usize)
    (selectors : Array aspis_core.field.QM31 26#usize) (patterns : Array aspis_core.field.QM31 14#usize)
    (group coordinate : Usize) (hg : group.val<4)
    (cv : ∀ j, CanonQM31 (arrayAt values j)) (cs : ∀ j, CanonQM31 (arrayAt selectors j))
    (cp : ∀ j, CanonQM31 (arrayAt patterns j)) :
    ∃ out, finish_pattern_basis_values_loop0_loop0 values selectors patterns group coordinate=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=absQM31 (arrayAt values j)+
        if j.val=group.val then semBPatternRange selectors patterns coordinate.val
          (semBPatternOffset ⟨group.val+1,by omega⟩) else 0)
```

## SemBFact_copy_residual

docs/research/future-version/lean/refine/AspisSemBCopyResidual.lean:15

```lean
theorem SemBFact_copy_residual (row : CopyRowExtension) (helper chi : aspis_core.field.QM31)
    (cpv : ∀ j, CanonQM31 (arrayAt row.producer_values j))
    (cpw : ∀ j, CanonQM31 (arrayAt row.producer_weights j))
    (ccv : ∀ j, CanonQM31 (arrayAt row.consumer_values j))
    (ccw : ∀ j, CanonQM31 (arrayAt row.consumer_weights j))
    (ch : CanonQM31 helper) (cc : CanonQM31 chi) :
    ∃ out, copy_residual row helper chi=.ok out ∧ CanonQM31 out ∧
      absQM31 out=R0P.copyResidual (semBCopyRow row) (absQM31 helper) (absQM31 chi)
```

## semB_key_prefix_key

docs/research/future-version/lean/refine/AspisSemBCopyTables.lean:9

```lean
theorem semB_key_prefix_key {N : Nat} {β : Type} (key : Fin N → β)
    (hi : Function.Injective key) (i : Fin N) :
    semBKeyPrefix key N (key i)=semBIndexByte i.val
```

## SemBFact_copy_coordinate_tables

docs/research/future-version/lean/refine/AspisSemBCopyTables.lean:16

```lean
theorem SemBFact_copy_coordinate_tables :
    ∃ groups patterns,
      COPY_GROUP_LOCAL_COORDINATES=.ok groups ∧
      COPY_PATTERN_LOCAL_COORDINATES=.ok patterns ∧
      (∀ i : Fin 136, ∀ side : Bool,
        semBGroupCell groups (semBGroupKey (semBEndpointGroup i side)).1
          (semBGroupKey (semBEndpointGroup i side)).2=semBIndexByte (semBEndpointGroup i side).val) ∧
      (∀ i : Fin 136, ∀ side : Bool,
        semBPatternCell patterns (semBPatternKey (semBEndpointPattern i side)).1
          (semBPatternKey (semBEndpointPattern i side)).2.1
          (semBPatternKey (semBEndpointPattern i side)).2.2=semBIndexByte (semBEndpointPattern i side).val)
```

## semB_tag_word_bounds

docs/research/future-version/lean/refine/AspisSemBCopyTagBase.lean:7

```lean
theorem semB_tag_word_bounds (i : Fin 272) :
    (arrayAt COPY_TAG_TERMS.1 ⟨i.val,by have := i.isLt; scalar_tac⟩).val<64 ∧
    CanonM31 (arrayAt COPY_TAG_TERMS.2 ⟨i.val,by have := i.isLt; scalar_tac⟩)
```

## semB_tag_offset_bounds

docs/research/future-version/lean/refine/AspisSemBCopyTagBase.lean:13

```lean
theorem semB_tag_offset_bounds (c : Fin 30) :
    semBTagOffset ⟨c.val,by omega⟩≤semBTagOffset ⟨c.val+1,by omega⟩ ∧
    semBTagOffset ⟨c.val+1,by omega⟩≤272
```

## semB_tag_pair_left_inverse

docs/research/future-version/lean/refine/AspisSemBCopyTagBase.lean:19

```lean
theorem semB_tag_pair_left_inverse (i : Fin 272) :
    semBTagPosition (semBTagLink i) (semBTagSide i)=i
```

## semB_tag_pair_injective

docs/research/future-version/lean/refine/AspisSemBCopyTagBase.lean:23

```lean
theorem semB_tag_pair_injective : Function.Injective (fun i : Fin 272 => (semBTagLink i,semBTagSide i))
```

## semB_tag_registry_chunk0

docs/research/future-version/lean/refine/AspisSemBCopyTagChunk0.lean:5

```lean
theorem semB_tag_registry_chunk0 (i : Fin 68) :
    SemBTagRegistryAt ⟨i.val+0,by have := i.isLt; omega⟩
```

## semB_tag_registry_chunk1

docs/research/future-version/lean/refine/AspisSemBCopyTagChunk1.lean:5

```lean
theorem semB_tag_registry_chunk1 (i : Fin 68) :
    SemBTagRegistryAt ⟨i.val+68,by have := i.isLt; omega⟩
```

## semB_tag_registry_chunk2

docs/research/future-version/lean/refine/AspisSemBCopyTagChunk2.lean:5

```lean
theorem semB_tag_registry_chunk2 (i : Fin 68) :
    SemBTagRegistryAt ⟨i.val+136,by have := i.isLt; omega⟩
```

## semB_tag_registry_chunk3

docs/research/future-version/lean/refine/AspisSemBCopyTagChunk3.lean:5

```lean
theorem semB_tag_registry_chunk3 (i : Fin 68) :
    SemBTagRegistryAt ⟨i.val+204,by have := i.isLt; omega⟩
```

## semB_tag_registry

docs/research/future-version/lean/refine/AspisSemBCopyTagData.lean:12

```lean
theorem semB_tag_registry (i : Fin 272) :
    (arrayAt COPY_TAG_TERMS.1 ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBTagHigh i).val ∧
    (arrayAt COPY_TAG_TERMS.2 ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBNativeLink (semBTagLink i)).tag.val ∧
    (semBTagHigh i).val=(semBNativeEndpoint (semBTagLink i) (semBTagSide i)).row.val/16 ∧
    semBTagCoordinate i=semBEndpointGroup (semBTagLink i) (semBTagSide i) ∧
    semBTagOffset ⟨(semBTagCoordinate i).val,by have := (semBTagCoordinate i).isLt; omega⟩ ≤ i.val ∧
    i.val<semBTagOffset ⟨(semBTagCoordinate i).val+1,by have := (semBTagCoordinate i).isLt; omega⟩
```

## SemBFact_link_weight

docs/research/future-version/lean/refine/AspisSemBCopyWeight.lean:12

```lean
theorem SemBFact_link_weight (i : Fin 136) (index : U64)
    (variant : PoolV1PairForestCompiledVariantV1) :
    ∃ out, link_weight (semBNativeLink i) index variant=.ok out ∧ out.val≤1 ∧
      (out.val : QM31Exact)=R0P.copyLinkWeight (semBModelLink i) index.val (semBCopyVariant variant)
```

## semB_copy_variant_eq

docs/research/future-version/lean/refine/AspisSemBCopyWeightBits.lean:14

```lean
theorem semB_copy_variant_eq (a b : PoolV1PairForestCompiledVariantV1) :
    PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq a b=
      .ok (decide (semBCopyVariant a=semBCopyVariant b))
```

## semB_copy_weight_bit

docs/research/future-version/lean/refine/AspisSemBCopyWeightBits.lean:21

```lean
theorem semB_copy_weight_bit (index : U64) (level : U8) (hl : level.val<64) :
    let bit := UScalar.cast .U32 (U64.wrapping_shr index (core.convert.num.FromU32U8.from level) &&& 1#u64)
    bit.val=(index.val >>> level.val) &&& 1 ∧ bit.val≤1
```

## semB_group_build_loop

docs/research/future-version/lean/refine/AspisSemBGroupBuild.lean:9

```lean
theorem semB_group_build_loop (a : SemBGroupTable) (coordinate : Usize)
    (hc : coordinate.val≤30) (ha : SemBGroupPrefix a coordinate.val) :
    ∃ out, build_group_local_coordinates_loop a coordinate=.ok out ∧ SemBGroupPrefix out 30
```

## SemBFact_copy_group_coordinates

docs/research/future-version/lean/refine/AspisSemBGroupBuild.lean:63

```lean
theorem SemBFact_copy_group_coordinates :
    ∃ out, COPY_GROUP_LOCAL_COORDINATES=.ok out ∧ SemBGroupPrefix out 30
```

## semB_group_scatter

docs/research/future-version/lean/refine/AspisSemBGroupTable.lean:16

```lean
theorem semB_group_scatter (a : SemBGroupTable) (g : Fin 4) (l : Fin 16) (v : U8) :
    let gi := Usize.ofNat g.val (by have := g.isLt; scalar_tac)
    let li := Usize.ofNat l.val (by have := l.isLt; scalar_tac)
    ∃ out, (do let (row,back) ← Array.index_mut_usize a gi
               let row1 ← Array.update row li v
               .ok (back row1))=.ok out ∧
      ∀ g' l', semBGroupCell out g' l'=if (g',l')=(g,l) then v else semBGroupCell a g' l'
```

## semB_fold_add

docs/research/future-version/lean/refine/AspisSemBMaskAlgebra.lean:10

```lean
theorem semB_fold_add {α : Type} (xs : List α) (f : α → QM31Exact) (acc : QM31Exact) :
    xs.foldl (fun a x => a+f x) acc=acc+(xs.map f).sum
```

## semB_mask_nonzero

docs/research/future-version/lean/refine/AspisSemBMaskAlgebra.lean:16

```lean
theorem semB_mask_nonzero (g : Fin 7) : semBMaskNat g≠0
```

## semB_mask_basis_model

docs/research/future-version/lean/refine/AspisSemBMaskAlgebra.lean:20

```lean
theorem semB_mask_basis_model (s : Selectors) :
    (∑ g : Fin 7, semBMaskHighSum s 0 g*semBMaskLowValue (absSelectors s).low g)=
      R0P.copyActiveLiteral (absSelectors s)
```

## semB_mask_finish_step

docs/research/future-version/lean/refine/AspisSemBMaskFinish.lean:15

```lean
theorem semB_mask_finish_step (s : Selectors) (high : Array aspis_core.field.QM31 7#usize)
    (start : Nat) (hs : start<7) :
    semBMaskFinishSum s high start=absQM31 (arrayAt high ⟨start,by scalar_tac⟩)*
      semBMaskLowValue (absSelectors s).low ⟨start,hs⟩+semBMaskFinishSum s high (start+1)
```

## semB_mask_finish_body

docs/research/future-version/lean/refine/AspisSemBMaskFinish.lean:24

```lean
theorem semB_mask_finish_body (s : Selectors) (high : Array aspis_core.field.QM31 7#usize)
    (sum : aspis_core.field.QM31) (c : Usize) (hc : c.val<7) :
    Selectors.active_mask_basis_loop1.body s high sum c = (do
      let low ← semBMaskLowSource s ⟨c.val,hc⟩
      let h ← Array.index_usize high c
      let p ← aspis_core.field.QM31.mul h low
      let sum1 ← aspis_core.field.QM31.add sum p
      .ok (.cont (sum1,Usize.wrapping_add c 1#usize)))
```

## semB_mask_finish_loop

docs/research/future-version/lean/refine/AspisSemBMaskFinish.lean:40

```lean
theorem semB_mask_finish_loop (s : Selectors) (high : Array aspis_core.field.QM31 7#usize)
    (sum : aspis_core.field.QM31) (c : Usize)
    (cl : ∀ j, CanonQM31 (arrayAt s.low j)) (ch : ∀ j, CanonQM31 (arrayAt high j)) (cs : CanonQM31 sum) :
    ∃ out, Selectors.active_mask_basis_loop1 s high sum c=.ok out ∧ CanonQM31 out ∧
      absQM31 out=absQM31 sum+semBMaskFinishSum s high c.val
```

## semB_mask_high_step

docs/research/future-version/lean/refine/AspisSemBMaskHigh.lean:16

```lean
theorem semB_mask_high_step (s : Selectors) (start : Nat) (h : start<64) (j : Fin 7) :
    semBMaskHighSum s start j=(if semBMaskGroup ⟨start,h⟩=j then
      absQM31 (arrayAt s.high ⟨start,by scalar_tac⟩) else 0)+semBMaskHighSum s (start+1) j
```

## semB_mask_high_body

docs/research/future-version/lean/refine/AspisSemBMaskHigh.lean:25

```lean
theorem semB_mask_high_body (s : Selectors) (a : Array aspis_core.field.QM31 7#usize) (b : Usize) :
    Selectors.active_mask_basis_loop0.body s a b = (do
      let len := Slice.len (Array.to_slice constants.ACTIVE_ROW_MASKS)
      if b<len then
        let mask ← Array.index_usize constants.ACTIVE_ROW_MASKS b
        let c ← semBMaskDispatch mask
        let x ← Array.index_usize a c
        let y ← Array.index_usize s.high b
        let z ← aspis_core.field.QM31.add x y
        let out ← Array.update a c z
        .ok (.cont (out,Usize.wrapping_add b 1#usize))
      else .ok (.done (s,a)))
```

## semB_mask_high_loop

docs/research/future-version/lean/refine/AspisSemBMaskHigh.lean:41

```lean
theorem semB_mask_high_loop (s : Selectors) (a : Array aspis_core.field.QM31 7#usize) (b : Usize)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (ca : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ out, Selectors.active_mask_basis_loop0 s a b=.ok (s,out) ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 7, absQM31 (arrayAt out j)=absQM31 (arrayAt a j)+semBMaskHighSum s b.val j)
```

## semB_mask_bits

docs/research/future-version/lean/refine/AspisSemBMaskLow.lean:14

```lean
theorem semB_mask_bits (g : Fin 7) :
    ((List.finRange 16).filter (fun i => (semBMaskNat g).testBit i.val))=semBMaskPositions g ∧
    (semBMaskPositions g).length≤8
```

## semB_mask_low_model

docs/research/future-version/lean/refine/AspisSemBMaskLow.lean:22

```lean
theorem semB_mask_low_model (low : Fin 16 → QM31Exact) (g : Fin 7) :
    R0P.copySelectorMaskSum16 low (semBMaskNat g)=semBMaskLowValue low g
```

## semB_mask_low

docs/research/future-version/lean/refine/AspisSemBMaskLow.lean:95

```lean
theorem semB_mask_low (self : Selectors) (g : Fin 7)
    (cl : ∀ j, CanonQM31 (arrayAt self.low j)) :
    ∃ out, semBMaskLowSource self g=.ok out ∧ CanonQM31 out ∧
      absQM31 out=semBMaskLowValue (absSelectors self).low g
```

## semB_mask_registry

docs/research/future-version/lean/refine/AspisSemBMaskRegistry.lean:29

```lean
theorem semB_mask_registry (block : Fin 64) :
    semBMaskDispatch (arrayAt constants.ACTIVE_ROW_MASKS ⟨block.val,by have := block.isLt; scalar_tac⟩)=
      .ok (Usize.ofNat (semBMaskGroup block).val (by have := (semBMaskGroup block).isLt; scalar_tac)) ∧
    R0P.copyActiveRowMasks block=semBMaskNat (semBMaskGroup block)
```

## semB_pattern_scatter

docs/research/future-version/lean/refine/AspisSemBPatternBuild.lean:13

```lean
theorem semB_pattern_scatter (a : SemBPatternTable) (g : Fin 4) (p : Fin 14) (l : Fin 16) (v : U8) :
    let gi := Usize.ofNat g.val (by have := g.isLt; scalar_tac)
    let pi := Usize.ofNat p.val (by have := p.isLt; scalar_tac)
    let li := Usize.ofNat l.val (by have := l.isLt; scalar_tac)
    ∃ out, (do let (row,back) ← Array.index_mut_usize a gi
               let (line,back1) ← Array.index_mut_usize row pi
               let line1 ← Array.update line li v
               .ok (back (back1 line1)))=.ok out ∧
      ∀ g' p' l', semBPatternCell out g' p' l'=
        if (g',p',l')=(g,p,l) then v else semBPatternCell a g' p' l'
```

## semB_pattern_build_loop

docs/research/future-version/lean/refine/AspisSemBPatternBuild.lean:53

```lean
theorem semB_pattern_build_loop (a : SemBPatternTable) (coordinate : Usize)
    (hc : coordinate.val≤43) (ha : SemBPatternPrefix a coordinate.val) :
    ∃ out, build_pattern_local_coordinates_loop a coordinate=.ok out ∧ SemBPatternPrefix out 43
```

## SemBFact_copy_pattern_coordinates

docs/research/future-version/lean/refine/AspisSemBPatternBuild.lean:115

```lean
theorem SemBFact_copy_pattern_coordinates :
    ∃ out, COPY_PATTERN_LOCAL_COORDINATES=.ok out ∧ SemBPatternPrefix out 43
```

## semB_nested_scatter

docs/research/future-version/lean/refine/AspisSemBPatternTable.lean:8

```lean
theorem semB_nested_scatter {α : Type} {n m : Usize} (a : Array (Array α m) n)
    (g : Fin n.val) (l : Fin m.val) (v : α) :
    let gi := Usize.ofNatCore g.val (Nat.lt_trans g.isLt n.hBounds)
    let li := Usize.ofNatCore l.val (Nat.lt_trans l.isLt m.hBounds)
    ∃ out, (do let (row,back) ← Array.index_mut_usize a gi
               let row1 ← Array.update row li v
               .ok (back row1))=.ok out ∧
      ∀ g' l', arrayAt (arrayAt out g') l'=
        if (g',l')=(g,l) then v else arrayAt (arrayAt a g') l'
```

## semB_slice_index

docs/research/future-version/lean/refine/AspisSemBSliceCells.lean:7

```lean
theorem semB_slice_index {α : Type} (s : Slice α) (i : Usize) (hi : i.val<s.val.length) :
    Slice.index_usize s i=.ok (s.val[i.val]'hi)
```

## semB_slice_update

docs/research/future-version/lean/refine/AspisSemBSliceCells.lean:12

```lean
theorem semB_slice_update {α : Type} (s : Slice α) (i : Usize) (x : α) (hi : i.val<s.val.length) :
    ∃ out, Slice.update s i x=.ok out ∧ ∃ hlen : out.val.length=s.val.length,
      ∀ (j : Nat) (hj : j<s.val.length),
        out.val[j]'(by rw [hlen]; exact hj)=if j=i.val then x else s.val[j]'hj
```
