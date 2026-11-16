# Round 3 complete elaborated checks

These blocks are copied without truncation from the final successful per-module receipt; every binder printed by `#check` is retained.

## AspisSemBActive

```lean
AspisRefine.Semantic.SemBFact_Selectors_active_mask_basis (s : Selectors)
  (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) (cl : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt s.low j)) :
  ∃ out,
    Selectors.active_mask_basis s = Result.ok out ∧ CanonQM31 out ∧ absQM31 out = R0P.copyActiveLiteral (absSelectors s)
AspisRefine.Semantic.SemBFact_Selectors_active (s : Selectors)
  (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) (cl : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt s.low j)) :
  ∃ out, Selectors.active s = Result.ok out ∧ CanonQM31 out ∧ absQM31 out = R0P.copyActiveLiteral (absSelectors s)
'AspisRefine.Semantic.SemBFact_Selectors_active_mask_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.SemBFact_Selectors_active' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyCoordinates

```lean
AspisRefine.Semantic.semB_group_keys_unique (a b : Fin 30) (h : semBGroupKey a = semBGroupKey b) : a = b
'AspisRefine.Semantic.semB_group_keys_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_pattern_keys_unique (a b : Fin 43) (h : semBPatternKey a = semBPatternKey b) : a = b
'AspisRefine.Semantic.semB_pattern_keys_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_group_key_source (i : Fin 30) :
  ↑(arrayAt COPY_GROUP_LOCAL_COORDINATE_GROUPS ⟨↑i, ⋯⟩) = ↑(semBGroupKey i).1 ∧
    ↑(arrayAt COPY_GROUP_LOCAL_COORDINATE_LOCALS ⟨↑i, ⋯⟩) = ↑(semBGroupKey i).2
'AspisRefine.Semantic.semB_group_key_source' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_pattern_key_source (i : Fin 43) :
  ↑(arrayAt COPY_PATTERN_LOCAL_COORDINATE_GROUPS ⟨↑i, ⋯⟩) = ↑(semBPatternKey i).1 ∧
    ↑(arrayAt COPY_PATTERN_LOCAL_COORDINATE_PATTERNS ⟨↑i, ⋯⟩) = ↑(semBPatternKey i).2.1 ∧
      ↑(arrayAt COPY_PATTERN_LOCAL_COORDINATE_LOCALS ⟨↑i, ⋯⟩) = ↑(semBPatternKey i).2.2 ∧
        ↑(arrayAt COPY_PATTERN_LOCAL_OUTPUT_COORDINATES ⟨↑i, ⋯⟩) = ↑(semBPatternOut i)
'AspisRefine.Semantic.semB_pattern_key_source' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_endpoint_group_key (i : Fin 136) (side : Bool) :
  ↑(semBGroupKey (semBEndpointGroup i side)).1 = (if side = true then 2 else 0) + ↑(semBNativeEndpoint i side).slot ∧
    ↑(semBGroupKey (semBEndpointGroup i side)).2 = ↑(semBNativeEndpoint i side).row % 16
'AspisRefine.Semantic.semB_endpoint_group_key' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_endpoint_pattern_key (i : Fin 136) (side : Bool) :
  ↑(semBPatternKey (semBEndpointPattern i side)).1 =
      (if side = true then 2 else 0) + ↑(semBNativeEndpoint i side).slot ∧
    ↑(semBPatternKey (semBEndpointPattern i side)).2.1 = ↑(semBNativeEndpoint i side).pattern ∧
      ↑(semBPatternKey (semBEndpointPattern i side)).2.2 = ↑(semBNativeEndpoint i side).row % 16
'AspisRefine.Semantic.semB_endpoint_pattern_key' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_pattern_output_key (i : Fin 43) :
  semBPatternId (semBPatternOut i) = (semBPatternKey i).2.1 ∧
    semBPatternOffset ⟨↑(semBPatternKey i).1, ⋯⟩ ≤ ↑(semBPatternOut i) ∧
      ↑(semBPatternOut i) < semBPatternOffset ⟨↑(semBPatternKey i).1 + 1, ⋯⟩
'AspisRefine.Semantic.semB_pattern_output_key' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyFold

```lean
AspisRefine.Semantic.semB_copy_endpoint_slot (values weights : Fin 2 → QM31Exact) (endpoint : R0P.CopyEndpoint)
  (tag : ℕ) (weight : QM31Exact) (patterns : Fin 14 → QM31Exact) (selectors : R0P.CopySelectors QM31Exact) (j : Fin 2) :
  ((R0P.copyAccumulateEndpoint values weights endpoint tag weight patterns selectors).1 j =
      values j +
        if j = endpoint.slot then R0P.copySelectorRow selectors endpoint.row * (↑tag + patterns endpoint.pattern)
        else 0) ∧
    (R0P.copyAccumulateEndpoint values weights endpoint tag weight patterns selectors).2 j =
      weights j + if j = endpoint.slot then R0P.copySelectorRow selectors endpoint.row * weight else 0
AspisRefine.Semantic.semB_copy_fold_step (patterns : Fin 14 → QM31Exact) (selectors : R0P.CopySelectors QM31Exact)
  (index : ℕ) (variant : R0P.Variant) (row : R0P.CopyRowExtension QM31Exact) (link : R0P.CopyLink) (weight side : Bool)
  (j : Fin 2) :
  semBCopyRowCell (semBCopyFoldStep patterns selectors index variant row link) weight side j =
    semBCopyRowCell row weight side j + semBCopyLinkCell patterns selectors index variant weight side j link
AspisRefine.Semantic.semB_copy_fold_sum (links : List R0P.CopyLink) (patterns : Fin 14 → QM31Exact)
  (selectors : R0P.CopySelectors QM31Exact) (index : ℕ) (variant : R0P.Variant) (row : R0P.CopyRowExtension QM31Exact)
  (weight side : Bool) (j : Fin 2) :
  semBCopyRowCell (List.foldl (semBCopyFoldStep patterns selectors index variant) row links) weight side j =
    semBCopyRowCell row weight side j +
      (List.map (semBCopyLinkCell patterns selectors index variant weight side j) links).sum
'AspisRefine.Semantic.semB_copy_endpoint_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_copy_fold_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_copy_fold_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyKeyPrefix

```lean
AspisRefine.Semantic.semB_key_lookup_key {α β : Type} (key : α → β) (hi : Function.Injective key) (a : α) :
  semBKeyLookup key (key a) = some a
AspisRefine.Semantic.semB_key_lookup_sound {α β : Type} (key : α → β) (b : β) (a : α)
  (h : semBKeyLookup key b = some a) : key a = b
AspisRefine.Semantic.semB_index_byte_cast (i : Usize) : UScalar.cast UScalarTy.U8 i = semBIndexByte ↑i
AspisRefine.Semantic.semB_key_prefix_step {N : ℕ} {β : Type} [DecidableEq β] (key : Fin N → β)
  (hi : Function.Injective key) (n : ℕ) (hn : n < N) (b : β) :
  semBKeyPrefix key (n + 1) b = if b = key ⟨n, hn⟩ then semBIndexByte n else semBKeyPrefix key n b
AspisRefine.Semantic.semB_key_prefix_zero {N : ℕ} {β : Type} (key : Fin N → β) (b : β) :
  semBKeyPrefix key 0 b = core.num.U8.MAX
'AspisRefine.Semantic.semB_key_lookup_key' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_key_lookup_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_index_byte_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_key_prefix_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_key_prefix_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyLinks

```lean
AspisRefine.Semantic.semB_copy_links_length : R0P.copyLinks.length = 136
AspisRefine.Semantic.semB_copy_link_registry (i : Fin 136) :
  ↑(semBNativeLink i).tag = (semBModelLink i).tag ∧
    ↑(semBNativeLink i).weight_kind = ↑(semBModelLink i).weightKind ∧
      ↑(semBNativeLink i).weight_level = (semBModelLink i).weightLevel ∧
        ↑(semBNativeLink i).producer.row = ↑(semBModelLink i).producer.row ∧
          ↑(semBNativeLink i).producer.slot = ↑(semBModelLink i).producer.slot ∧
            ↑(semBNativeLink i).producer.pattern = ↑(semBModelLink i).producer.pattern ∧
              ↑(semBNativeLink i).consumer.row = ↑(semBModelLink i).consumer.row ∧
                ↑(semBNativeLink i).consumer.slot = ↑(semBModelLink i).consumer.slot ∧
                  ↑(semBNativeLink i).consumer.pattern = ↑(semBModelLink i).consumer.pattern
AspisRefine.Semantic.semB_copy_link_bounds (i : Fin 136) :
  CanonM31 (semBNativeLink i).tag ∧
    ↑(semBNativeLink i).weight_kind < 5 ∧
      ↑(semBNativeLink i).weight_level < 64 ∧
        ↑(semBNativeLink i).producer.row < 1024 ∧
          ↑(semBNativeLink i).producer.slot < 2 ∧
            ↑(semBNativeLink i).producer.pattern < 14 ∧
              ↑(semBNativeLink i).consumer.row < 1024 ∧
                ↑(semBNativeLink i).consumer.slot < 2 ∧ ↑(semBNativeLink i).consumer.pattern < 14
'AspisRefine.Semantic.semB_copy_links_length' depends on axioms: [propext]
'AspisRefine.Semantic.semB_copy_link_registry' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_copy_link_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyPatternData

```lean
AspisRefine.Semantic.semB_pattern_offsets (g : Fin 5) :
  ↑(arrayAt COPY_PATTERN_GROUP_OFFSETS ⟨↑g, ⋯⟩) = semBPatternOffset g
AspisRefine.Semantic.semB_pattern_ids (k : Fin 26) :
  ↑(arrayAt COPY_PATTERN_COORDINATE_PATTERNS ⟨↑k, ⋯⟩) = ↑(semBPatternId k)
AspisRefine.Semantic.semB_pattern_group_bounds (g : Fin 4) :
  semBPatternOffset ⟨↑g, ⋯⟩ ≤ semBPatternOffset ⟨↑g + 1, ⋯⟩ ∧ semBPatternOffset ⟨↑g + 1, ⋯⟩ ≤ 26
AspisRefine.Semantic.semB_pattern_range_step (selectors : Std.Array aspis_core.field.QM31 26#usize)
  (patterns : Std.Array aspis_core.field.QM31 14#usize) (start stop : ℕ) (hs : start < stop) :
  semBPatternRange selectors patterns start stop =
    semBPatternTerm selectors patterns start + semBPatternRange selectors patterns (start + 1) stop
'AspisRefine.Semantic.semB_pattern_offsets' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_pattern_ids' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_pattern_group_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_pattern_range_step' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyPatternFinish

```lean
AspisRefine.Semantic.semB_copy_pattern_outer (values : Std.Array aspis_core.field.QM31 4#usize)
  (selectors : Std.Array aspis_core.field.QM31 26#usize) (patterns : Std.Array aspis_core.field.QM31 14#usize)
  (group : Usize) (cv : ∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt values j))
  (cs : ∀ (j : Fin ↑26#usize), CanonQM31 (arrayAt selectors j))
  (cp : ∀ (j : Fin ↑14#usize), CanonQM31 (arrayAt patterns j)) :
  ∃ out,
    finish_pattern_basis_values_loop0 values selectors patterns group = Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out j)) ∧
        ∀ (j : Fin 4),
          absQM31 (arrayAt out j) =
            absQM31 (arrayAt values j) + if ↑group ≤ ↑j then semBPatternGroupValue selectors patterns j else 0
AspisRefine.Semantic.SemBFact_finish_pattern_basis_values (values : Std.Array aspis_core.field.QM31 4#usize)
  (selectors : Std.Array aspis_core.field.QM31 26#usize) (patterns : Std.Array aspis_core.field.QM31 14#usize)
  (cv : ∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt values j))
  (cs : ∀ (j : Fin ↑26#usize), CanonQM31 (arrayAt selectors j))
  (cp : ∀ (j : Fin ↑14#usize), CanonQM31 (arrayAt patterns j)) :
  ∃ out,
    finish_pattern_basis_values values selectors patterns = Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out j)) ∧
        ∀ (j : Fin 4), absQM31 (arrayAt out j) = absQM31 (arrayAt values j) + semBPatternGroupValue selectors patterns j
'AspisRefine.Semantic.semB_copy_pattern_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.SemBFact_finish_pattern_basis_values' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyPatternInner

```lean
AspisRefine.Semantic.semB_copy_pattern_inner (values : Std.Array aspis_core.field.QM31 4#usize)
  (selectors : Std.Array aspis_core.field.QM31 26#usize) (patterns : Std.Array aspis_core.field.QM31 14#usize)
  (group coordinate : Usize) (hg : ↑group < 4) (cv : ∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt values j))
  (cs : ∀ (j : Fin ↑26#usize), CanonQM31 (arrayAt selectors j))
  (cp : ∀ (j : Fin ↑14#usize), CanonQM31 (arrayAt patterns j)) :
  ∃ out,
    finish_pattern_basis_values_loop0_loop0 values selectors patterns group coordinate = Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out j)) ∧
        ∀ (j : Fin ↑4#usize),
          absQM31 (arrayAt out j) =
            absQM31 (arrayAt values j) +
              if ↑j = ↑group then semBPatternRange selectors patterns (↑coordinate) (semBPatternOffset ⟨↑group + 1, ⋯⟩)
              else 0
'AspisRefine.Semantic.semB_copy_pattern_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyResidual

```lean
AspisRefine.Semantic.SemBFact_copy_residual (row : CopyRowExtension) (helper chi : aspis_core.field.QM31)
  (cpv : ∀ (j : Fin ↑2#usize), CanonQM31 (arrayAt row.producer_values j))
  (cpw : ∀ (j : Fin ↑2#usize), CanonQM31 (arrayAt row.producer_weights j))
  (ccv : ∀ (j : Fin ↑2#usize), CanonQM31 (arrayAt row.consumer_values j))
  (ccw : ∀ (j : Fin ↑2#usize), CanonQM31 (arrayAt row.consumer_weights j)) (ch : CanonQM31 helper)
  (cc : CanonQM31 chi) :
  ∃ out,
    copy_residual row helper chi = Result.ok out ∧
      CanonQM31 out ∧ absQM31 out = R0P.copyResidual (semBCopyRow row) (absQM31 helper) (absQM31 chi)
'AspisRefine.Semantic.SemBFact_copy_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyTables

```lean
AspisRefine.Semantic.semB_key_prefix_key {N : ℕ} {β : Type} (key : Fin N → β) (hi : Function.Injective key)
  (i : Fin N) : semBKeyPrefix key N (key i) = semBIndexByte ↑i
'AspisRefine.Semantic.semB_key_prefix_key' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.SemBFact_copy_coordinate_tables :
  ∃ groups patterns,
    COPY_GROUP_LOCAL_COORDINATES = Result.ok groups ∧
      COPY_PATTERN_LOCAL_COORDINATES = Result.ok patterns ∧
        (∀ (i : Fin 136) (side : Bool),
            semBGroupCell groups (semBGroupKey (semBEndpointGroup i side)).1
                (semBGroupKey (semBEndpointGroup i side)).2 =
              semBIndexByte ↑(semBEndpointGroup i side)) ∧
          ∀ (i : Fin 136) (side : Bool),
            semBPatternCell patterns (semBPatternKey (semBEndpointPattern i side)).1
                (semBPatternKey (semBEndpointPattern i side)).2.1 (semBPatternKey (semBEndpointPattern i side)).2.2 =
              semBIndexByte ↑(semBEndpointPattern i side)
'AspisRefine.Semantic.SemBFact_copy_coordinate_tables' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyTagBase

```lean
AspisRefine.Semantic.semB_tag_word_bounds (i : Fin 272) :
  ↑(arrayAt COPY_TAG_TERMS.1 ⟨↑i, ⋯⟩) < 64 ∧ CanonM31 (arrayAt COPY_TAG_TERMS.2 ⟨↑i, ⋯⟩)
'AspisRefine.Semantic.semB_tag_word_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_offset_bounds (c : Fin 30) :
  semBTagOffset ⟨↑c, ⋯⟩ ≤ semBTagOffset ⟨↑c + 1, ⋯⟩ ∧ semBTagOffset ⟨↑c + 1, ⋯⟩ ≤ 272
'AspisRefine.Semantic.semB_tag_offset_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_pair_left_inverse (i : Fin 272) : semBTagPosition (semBTagLink i) (semBTagSide i) = i
'AspisRefine.Semantic.semB_tag_pair_left_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_pair_injective : Function.Injective fun i => (semBTagLink i, semBTagSide i)
'AspisRefine.Semantic.semB_tag_pair_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyTagChunk0

```lean
AspisRefine.Semantic.semB_tag_registry_chunk0 (i : Fin 68) : SemBTagRegistryAt ⟨↑i + 0, ⋯⟩
'AspisRefine.Semantic.semB_tag_registry_chunk0' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyTagChunk1

```lean
AspisRefine.Semantic.semB_tag_registry_chunk1 (i : Fin 68) : SemBTagRegistryAt ⟨↑i + 68, ⋯⟩
'AspisRefine.Semantic.semB_tag_registry_chunk1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyTagChunk2

```lean
AspisRefine.Semantic.semB_tag_registry_chunk2 (i : Fin 68) : SemBTagRegistryAt ⟨↑i + 136, ⋯⟩
'AspisRefine.Semantic.semB_tag_registry_chunk2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyTagChunk3

```lean
AspisRefine.Semantic.semB_tag_registry_chunk3 (i : Fin 68) : SemBTagRegistryAt ⟨↑i + 204, ⋯⟩
'AspisRefine.Semantic.semB_tag_registry_chunk3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyTagData

```lean
AspisRefine.Semantic.semB_tag_registry (i : Fin 272) :
  ↑(arrayAt COPY_TAG_TERMS.1 ⟨↑i, ⋯⟩) = ↑(semBTagHigh i) ∧
    ↑(arrayAt COPY_TAG_TERMS.2 ⟨↑i, ⋯⟩) = ↑(semBNativeLink (semBTagLink i)).tag ∧
      ↑(semBTagHigh i) = ↑(semBNativeEndpoint (semBTagLink i) (semBTagSide i)).row / 16 ∧
        semBTagCoordinate i = semBEndpointGroup (semBTagLink i) (semBTagSide i) ∧
          semBTagOffset ⟨↑(semBTagCoordinate i), ⋯⟩ ≤ ↑i ∧ ↑i < semBTagOffset ⟨↑(semBTagCoordinate i) + 1, ⋯⟩
'AspisRefine.Semantic.semB_tag_registry' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyWeight

```lean
AspisRefine.Semantic.SemBFact_link_weight (i : Fin 136) (index : U64) (variant : PoolV1PairForestCompiledVariantV1) :
  ∃ out,
    link_weight (semBNativeLink i) index variant = Result.ok out ∧
      ↑out ≤ 1 ∧ ↑↑out = R0P.copyLinkWeight (semBModelLink i) (↑index) (semBCopyVariant variant)
'AspisRefine.Semantic.SemBFact_link_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBCopyWeightBits

```lean
AspisRefine.Semantic.semB_copy_variant_eq (a b : PoolV1PairForestCompiledVariantV1) :
  PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq a b =
    Result.ok (decide (semBCopyVariant a = semBCopyVariant b))
AspisRefine.Semantic.semB_copy_weight_bit (index : U64) (level : U8) (hl : ↑level < 64) :
  have bit := UScalar.cast UScalarTy.U32 (index.wrapping_shr (core.convert.num.FromU32U8.from level) &&& 1#u64);
  ↑bit = ↑index >>> ↑level &&& 1 ∧ ↑bit ≤ 1
'AspisRefine.Semantic.semB_copy_variant_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_copy_weight_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBGroupBuild

```lean
AspisRefine.Semantic.SemBFact_copy_group_coordinates :
  ∃ out, COPY_GROUP_LOCAL_COORDINATES = Result.ok out ∧ SemBGroupPrefix out 30
'AspisRefine.Semantic.SemBFact_copy_group_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_group_build_loop (a : SemBGroupTable) (coordinate : Usize) (hc : ↑coordinate ≤ 30)
  (ha : SemBGroupPrefix a ↑coordinate) :
  ∃ out, build_group_local_coordinates_loop a coordinate = Result.ok out ∧ SemBGroupPrefix out 30
'AspisRefine.Semantic.semB_group_build_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBGroupTable

```lean
AspisRefine.Semantic.semB_group_scatter (a : SemBGroupTable) (g : Fin 4) (l : Fin 16) (v : U8) :
  have gi := (↑g)#usize;
  have li := (↑l)#usize;
  ∃ out,
    (do
          let __x ← Array.index_mut_usize a gi
          match __x with
            | (row, back) => do
              let row1 ← row.update li v
              Result.ok (back row1)) =
        Result.ok out ∧
      ∀ (g' : Fin 4) (l' : Fin 16), semBGroupCell out g' l' = if (g', l') = (g, l) then v else semBGroupCell a g' l'
'AspisRefine.Semantic.semB_group_scatter' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBMaskAlgebra

```lean
AspisRefine.Semantic.semB_fold_add {α : Type} (xs : List α) (f : α → QM31Exact) (acc : QM31Exact) :
  List.foldl (fun a x => a + f x) acc xs = acc + (List.map f xs).sum
AspisRefine.Semantic.semB_mask_nonzero (g : Fin 7) : semBMaskNat g ≠ 0
AspisRefine.Semantic.semB_mask_basis_model (s : Selectors) :
  ∑ g, semBMaskHighSum s 0 g * semBMaskLowValue (absSelectors s).low g = R0P.copyActiveLiteral (absSelectors s)
'AspisRefine.Semantic.semB_fold_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_mask_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_mask_basis_model' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBMaskFinish

```lean
AspisRefine.Semantic.semB_mask_finish_step (s : Selectors) (high : Std.Array aspis_core.field.QM31 7#usize) (start : ℕ)
  (hs : start < 7) :
  semBMaskFinishSum s high start =
    absQM31 (arrayAt high ⟨start, ⋯⟩) * semBMaskLowValue (absSelectors s).low ⟨start, hs⟩ +
      semBMaskFinishSum s high (start + 1)
AspisRefine.Semantic.semB_mask_finish_body (s : Selectors) (high : Std.Array aspis_core.field.QM31 7#usize)
  (sum : aspis_core.field.QM31) (c : Usize) (hc : ↑c < 7) :
  Selectors.active_mask_basis_loop1.body s high sum c = do
    let low ← semBMaskLowSource s ⟨↑c, hc⟩
    let h ← high.index_usize c
    let p ← h.mul low
    let sum1 ← sum.add p
    Result.ok (ControlFlow.cont (sum1, c.wrapping_add 1#usize))
AspisRefine.Semantic.semB_mask_finish_loop (s : Selectors) (high : Std.Array aspis_core.field.QM31 7#usize)
  (sum : aspis_core.field.QM31) (c : Usize) (cl : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt s.low j))
  (ch : ∀ (j : Fin ↑7#usize), CanonQM31 (arrayAt high j)) (cs : CanonQM31 sum) :
  ∃ out,
    Selectors.active_mask_basis_loop1 s high sum c = Result.ok out ∧
      CanonQM31 out ∧ absQM31 out = absQM31 sum + semBMaskFinishSum s high ↑c
'AspisRefine.Semantic.semB_mask_finish_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_mask_finish_body' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_mask_finish_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBMaskHigh

```lean
AspisRefine.Semantic.semB_mask_high_step (s : Selectors) (start : ℕ) (h : start < 64) (j : Fin 7) :
  semBMaskHighSum s start j =
    (if semBMaskGroup ⟨start, h⟩ = j then absQM31 (arrayAt s.high ⟨start, ⋯⟩) else 0) + semBMaskHighSum s (start + 1) j
AspisRefine.Semantic.semB_mask_high_body (s : Selectors) (a : Std.Array aspis_core.field.QM31 7#usize) (b : Usize) :
  Selectors.active_mask_basis_loop0.body s a b =
    have len := constants.ACTIVE_ROW_MASKS.to_slice.len;
    if b < len then do
      let mask ← constants.ACTIVE_ROW_MASKS.index_usize b
      let c ← semBMaskDispatch mask
      let x ← a.index_usize c
      let y ← s.high.index_usize b
      let z ← x.add y
      let out ← a.update c z
      Result.ok (ControlFlow.cont (out, b.wrapping_add 1#usize))
    else Result.ok (ControlFlow.done (s, a))
AspisRefine.Semantic.semB_mask_high_loop (s : Selectors) (a : Std.Array aspis_core.field.QM31 7#usize) (b : Usize)
  (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) (ca : ∀ (j : Fin ↑7#usize), CanonQM31 (arrayAt a j)) :
  ∃ out,
    Selectors.active_mask_basis_loop0 s a b = Result.ok (s, out) ∧
      (∀ (j : Fin ↑7#usize), CanonQM31 (arrayAt out j)) ∧
        ∀ (j : Fin 7), absQM31 (arrayAt out j) = absQM31 (arrayAt a j) + semBMaskHighSum s (↑b) j
'AspisRefine.Semantic.semB_mask_high_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_mask_high_body' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_mask_high_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBMaskLow

```lean
AspisRefine.Semantic.semB_mask_bits (g : Fin 7) :
  List.filter (fun i => (semBMaskNat g).testBit ↑i) (List.finRange 16) = semBMaskPositions g ∧
    (semBMaskPositions g).length ≤ 8
AspisRefine.Semantic.semB_mask_low_model (low : Fin 16 → QM31Exact) (g : Fin 7) :
  R0P.copySelectorMaskSum16 low (semBMaskNat g) = semBMaskLowValue low g
AspisRefine.Semantic.semB_mask_low (self : Selectors) (g : Fin 7)
  (cl : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt self.low j)) :
  ∃ out,
    semBMaskLowSource self g = Result.ok out ∧ CanonQM31 out ∧ absQM31 out = semBMaskLowValue (absSelectors self).low g
'AspisRefine.Semantic.semB_mask_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_mask_low_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.semB_mask_low' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBMaskRegistry

```lean
AspisRefine.Semantic.semB_mask_registry (block : Fin 64) :
  semBMaskDispatch (arrayAt constants.ACTIVE_ROW_MASKS ⟨↑block, ⋯⟩) = Result.ok (↑(semBMaskGroup block))#usize ∧
    R0P.copyActiveRowMasks block = semBMaskNat (semBMaskGroup block)
'AspisRefine.Semantic.semB_mask_registry' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBPatternBuild

```lean
AspisRefine.Semantic.semB_pattern_scatter (a : SemBPatternTable) (g : Fin 4) (p : Fin 14) (l : Fin 16) (v : U8) :
  have gi := (↑g)#usize;
  have pi := (↑p)#usize;
  have li := (↑l)#usize;
  ∃ out,
    (do
          let __x ← Array.index_mut_usize a gi
          match __x with
            | (row, back) => do
              let __x ← row.index_mut_usize pi
              match __x with
                | (line, back1) => do
                  let line1 ← line.update li v
                  Result.ok (back (back1 line1))) =
        Result.ok out ∧
      ∀ (g' : Fin 4) (p' : Fin 14) (l' : Fin 16),
        semBPatternCell out g' p' l' = if (g', p', l') = (g, p, l) then v else semBPatternCell a g' p' l'
'AspisRefine.Semantic.semB_pattern_scatter' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_pattern_build_loop (a : SemBPatternTable) (coordinate : Usize) (hc : ↑coordinate ≤ 43)
  (ha : SemBPatternPrefix a ↑coordinate) :
  ∃ out, build_pattern_local_coordinates_loop a coordinate = Result.ok out ∧ SemBPatternPrefix out 43
'AspisRefine.Semantic.semB_pattern_build_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.SemBFact_copy_pattern_coordinates :
  ∃ out, COPY_PATTERN_LOCAL_COORDINATES = Result.ok out ∧ SemBPatternPrefix out 43
'AspisRefine.Semantic.SemBFact_copy_pattern_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBPatternTable

```lean
AspisRefine.Semantic.semB_nested_scatter {α : Type} {n m : Usize} (a : Std.Array (Std.Array α m) n) (g : Fin ↑n)
  (l : Fin ↑m) (v : α) :
  have gi := Usize.ofNatCore ↑g ⋯;
  have li := Usize.ofNatCore ↑l ⋯;
  ∃ out,
    (do
          let __x ← a.index_mut_usize gi
          match __x with
            | (row, back) => do
              let row1 ← row.update li v
              Result.ok (back row1)) =
        Result.ok out ∧
      ∀ (g' : Fin ↑n) (l' : Fin ↑m),
        arrayAt (arrayAt out g') l' = if (g', l') = (g, l) then v else arrayAt (arrayAt a g') l'
'AspisRefine.Semantic.semB_nested_scatter' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBRound3Audit

```lean
AspisRefine.Semantic.SemBFact_Selectors_active_mask_basis (s : Selectors)
  (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) (cl : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt s.low j)) :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis s = Aeneas.Std.Result.ok out ∧
      CanonQM31 out ∧ absQM31 out = R0P.copyActiveLiteral (absSelectors s)
'AspisRefine.Semantic.SemBFact_Selectors_active_mask_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.SemBFact_Selectors_active (s : Selectors)
  (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) (cl : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt s.low j)) :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active s = Aeneas.Std.Result.ok out ∧
      CanonQM31 out ∧ absQM31 out = R0P.copyActiveLiteral (absSelectors s)
'AspisRefine.Semantic.SemBFact_Selectors_active' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.SemBFact_copy_residual
  (row : AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.CopyRowExtension)
  (helper chi : AspisX1.aspis_core.field.QM31) (cpv : ∀ (j : Fin ↑2#usize), CanonQM31 (arrayAt row.producer_values j))
  (cpw : ∀ (j : Fin ↑2#usize), CanonQM31 (arrayAt row.producer_weights j))
  (ccv : ∀ (j : Fin ↑2#usize), CanonQM31 (arrayAt row.consumer_values j))
  (ccw : ∀ (j : Fin ↑2#usize), CanonQM31 (arrayAt row.consumer_weights j)) (ch : CanonQM31 helper)
  (cc : CanonQM31 chi) :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual row helper chi = Aeneas.Std.Result.ok out ∧
      CanonQM31 out ∧ absQM31 out = R0P.copyResidual (semBCopyRow row) (absQM31 helper) (absQM31 chi)
'AspisRefine.Semantic.SemBFact_copy_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.SemBFact_finish_pattern_basis_values
  (values : Aeneas.Std.Array AspisX1.aspis_core.field.QM31 4#usize)
  (selectors : Aeneas.Std.Array AspisX1.aspis_core.field.QM31 26#usize)
  (patterns : Aeneas.Std.Array AspisX1.aspis_core.field.QM31 14#usize)
  (cv : ∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt values j))
  (cs : ∀ (j : Fin ↑26#usize), CanonQM31 (arrayAt selectors j))
  (cp : ∀ (j : Fin ↑14#usize), CanonQM31 (arrayAt patterns j)) :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values values selectors patterns =
        Aeneas.Std.Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out j)) ∧
        ∀ (j : Fin 4), absQM31 (arrayAt out j) = absQM31 (arrayAt values j) + semBPatternGroupValue selectors patterns j
'AspisRefine.Semantic.SemBFact_finish_pattern_basis_values' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.SemBFact_copy_group_coordinates :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATES = Aeneas.Std.Result.ok out ∧
      SemBGroupPrefix out 30
'AspisRefine.Semantic.SemBFact_copy_group_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.SemBFact_copy_pattern_coordinates :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATES =
        Aeneas.Std.Result.ok out ∧
      SemBPatternPrefix out 43
'AspisRefine.Semantic.SemBFact_copy_pattern_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.SemBFact_copy_coordinate_tables :
  ∃ groups patterns,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATES =
        Aeneas.Std.Result.ok groups ∧
      AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATES =
          Aeneas.Std.Result.ok patterns ∧
        (∀ (i : Fin 136) (side : Bool),
            semBGroupCell groups (semBGroupKey (semBEndpointGroup i side)).1
                (semBGroupKey (semBEndpointGroup i side)).2 =
              semBIndexByte ↑(semBEndpointGroup i side)) ∧
          ∀ (i : Fin 136) (side : Bool),
            semBPatternCell patterns (semBPatternKey (semBEndpointPattern i side)).1
                (semBPatternKey (semBEndpointPattern i side)).2.1 (semBPatternKey (semBEndpointPattern i side)).2.2 =
              semBIndexByte ↑(semBEndpointPattern i side)
'AspisRefine.Semantic.SemBFact_copy_coordinate_tables' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.SemBFact_link_weight (i : Fin 136) (index : Aeneas.Std.U64)
  (variant : AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1) :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight (semBNativeLink i) index variant =
        Aeneas.Std.Result.ok out ∧
      ↑out ≤ 1 ∧ ↑↑out = R0P.copyLinkWeight (semBModelLink i) (↑index) (semBCopyVariant variant)
'AspisRefine.Semantic.SemBFact_link_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_registry (i : Fin 272) :
  ↑(arrayAt AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_TAG_TERMS.1 ⟨↑i, ⋯⟩) = ↑(semBTagHigh i) ∧
    ↑(arrayAt AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_TAG_TERMS.2 ⟨↑i, ⋯⟩) =
        ↑(semBNativeLink (semBTagLink i)).tag ∧
      ↑(semBTagHigh i) = ↑(semBNativeEndpoint (semBTagLink i) (semBTagSide i)).row / 16 ∧
        semBTagCoordinate i = semBEndpointGroup (semBTagLink i) (semBTagSide i) ∧
          semBTagOffset ⟨↑(semBTagCoordinate i), ⋯⟩ ≤ ↑i ∧ ↑i < semBTagOffset ⟨↑(semBTagCoordinate i) + 1, ⋯⟩
'AspisRefine.Semantic.semB_tag_registry' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_pair_injective : Function.Injective fun i => (semBTagLink i, semBTagSide i)
'AspisRefine.Semantic.semB_tag_pair_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_copy_fold_sum (links : List R0P.CopyLink)
  (patterns : Fin 14 → AspisV8R15.ExactTowerBase.QM31Exact)
  (selectors : R0P.CopySelectors AspisV8R15.ExactTowerBase.QM31Exact) (index : ℕ) (variant : R0P.Variant)
  (row : R0P.CopyRowExtension AspisV8R15.ExactTowerBase.QM31Exact) (weight side : Bool) (j : Fin 2) :
  semBCopyRowCell (List.foldl (semBCopyFoldStep patterns selectors index variant) row links) weight side j =
    semBCopyRowCell row weight side j +
      (List.map (semBCopyLinkCell patterns selectors index variant weight side j) links).sum
'AspisRefine.Semantic.semB_copy_fold_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBSliceCells

```lean
AspisRefine.Semantic.semB_slice_index {α : Type} (s : Slice α) (i : Usize) (hi : ↑i < (↑s).length) :
  s.index_usize i = Result.ok (↑s)[↑i]
AspisRefine.Semantic.semB_slice_update {α : Type} (s : Slice α) (i : Usize) (x : α) (hi : ↑i < (↑s).length) :
  ∃ out,
    s.update i x = Result.ok out ∧
      ∃ (hlen : (↑out).length = (↑s).length),
        ∀ (j : ℕ) (hj : j < (↑s).length), (↑out)[j] = if j = ↑i then x else (↑s)[j]
'AspisRefine.Semantic.semB_slice_index' depends on axioms: [propext, Quot.sound]
'AspisRefine.Semantic.semB_slice_update' depends on axioms: [propext, Classical.choice, Quot.sound]
```
