# Round 4 complete elaborated checks

These blocks are copied without truncation from the final successful per-module receipt; every binder printed by `#check` is retained.

## AspisSemBEndpoint

```lean
AspisRefine.Semantic.SemBFact_accumulate_endpoint (s : Slice aspis_core.field.QM31) (i : Fin 136) (side : Bool)
  (tag : U32) (weight : aspis_core.field.M31) (selectors : Selectors) (hs : 103 ≤ (↑s).length)
  (cs : ∀ (j : Fin (↑s).length), CanonQM31 (↑s)[↑j]) (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt selectors.high j))
  (bw : ↑weight ≤ 1) :
  ∃ out,
    accumulate_endpoint_selector_tensor_basis s (semBSide side) (semBNativeEndpoint i side) tag weight selectors =
        Result.ok out ∧
      ∃ (hl : (↑out).length = (↑s).length),
        (∀ (j : Fin (↑out).length), CanonQM31 (↑out)[↑j]) ∧
          ∀ (j : Fin (↑s).length),
            absQM31 (↑out)[↑j] =
              (absQM31 (↑s)[↑j] +
                  if ↑j = 30 + ↑(semBEndpointGroup i side) then
                    absQM31 (arrayAt selectors.high (semBEndpointHigh i side)) * ↑↑weight
                  else 0) +
                if ↑j = 60 + ↑(semBEndpointPattern i side) then
                  absQM31 (arrayAt selectors.high (semBEndpointHigh i side))
                else 0
'AspisRefine.Semantic.SemBFact_accumulate_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBEndpointAddress

```lean
AspisRefine.Semantic.semB_endpoint_address (i : Fin 136) (side : Bool) :
  have e := semBNativeEndpoint i side;
  have group := (semBSide side).wrapping_add (core.convert.num.FromUsizeU8.from e.slot);
  have row := core.convert.num.FromUsizeU16.from e.row;
  ↑group = ↑(semBGroupKey (semBEndpointGroup i side)).1 ∧
    ↑(row &&& 15#usize) = ↑(semBGroupKey (semBEndpointGroup i side)).2 ∧
      ↑(row.wrapping_shr 4#u32) = ↑(semBEndpointHigh i side) ∧
        ↑(core.convert.num.FromUsizeU8.from e.pattern) = ↑(semBPatternKey (semBEndpointPattern i side)).2.1 ∧
          (semBGroupKey (semBEndpointGroup i side)).1 = (semBPatternKey (semBEndpointPattern i side)).1 ∧
            (semBGroupKey (semBEndpointGroup i side)).2 = (semBPatternKey (semBEndpointPattern i side)).2.2
'AspisRefine.Semantic.semB_endpoint_address' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBResultSuccess

```lean
AspisRefine.Semantic.semB_result_success {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
  ∃ v, m = Result.ok v ∧ p v
'AspisRefine.Semantic.semB_result_success' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBRound4Audit

```lean
AspisRefine.Semantic.SemBFact_accumulate_endpoint (s : Aeneas.Std.Slice AspisX1.aspis_core.field.QM31) (i : Fin 136)
  (side : Bool) (tag : Aeneas.Std.U32) (weight : AspisX1.aspis_core.field.M31) (selectors : Selectors)
  (hs : 103 ≤ (↑s).length) (cs : ∀ (j : Fin (↑s).length), CanonQM31 (↑s)[↑j])
  (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt selectors.high j)) (bw : ↑weight ≤ 1) :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.accumulate_endpoint_selector_tensor_basis s
          (semBSide side) (semBNativeEndpoint i side) tag weight selectors =
        Aeneas.Std.Result.ok out ∧
      ∃ (hl : (↑out).length = (↑s).length),
        (∀ (j : Fin (↑out).length), CanonQM31 (↑out)[↑j]) ∧
          ∀ (j : Fin (↑s).length),
            absQM31 (↑out)[↑j] =
              (absQM31 (↑s)[↑j] +
                  if ↑j = 30 + ↑(semBEndpointGroup i side) then
                    absQM31 (arrayAt selectors.high (semBEndpointHigh i side)) * ↑↑weight
                  else 0) +
                if ↑j = 60 + ↑(semBEndpointPattern i side) then
                  absQM31 (arrayAt selectors.high (semBEndpointHigh i side))
                else 0
'AspisRefine.Semantic.SemBFact_accumulate_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_endpoint_address (i : Fin 136) (side : Bool) :
  have e := semBNativeEndpoint i side;
  have group := (semBSide side).wrapping_add (Aeneas.Std.core.convert.num.FromUsizeU8.from e.slot);
  have row := Aeneas.Std.core.convert.num.FromUsizeU16.from e.row;
  ↑group = ↑(semBGroupKey (semBEndpointGroup i side)).1 ∧
    ↑(row &&& 15#usize) = ↑(semBGroupKey (semBEndpointGroup i side)).2 ∧
      ↑(row.wrapping_shr 4#u32) = ↑(semBEndpointHigh i side) ∧
        ↑(Aeneas.Std.core.convert.num.FromUsizeU8.from e.pattern) = ↑(semBPatternKey (semBEndpointPattern i side)).2.1 ∧
          (semBGroupKey (semBEndpointGroup i side)).1 = (semBPatternKey (semBEndpointPattern i side)).1 ∧
            (semBGroupKey (semBEndpointGroup i side)).2 = (semBPatternKey (semBEndpointPattern i side)).2.2
'AspisRefine.Semantic.semB_endpoint_address' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_result_success {α : Type} {m : Aeneas.Std.Result α} {p : α → Prop}
  (h : Aeneas.Std.WP.spec m p) : ∃ v, m = Aeneas.Std.Result.ok v ∧ p v
'AspisRefine.Semantic.semB_result_success' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_scratch_add_two (s : Aeneas.Std.Slice AspisX1.aspis_core.field.QM31)
  (wi pi : Aeneas.Std.Usize) (w h : AspisX1.aspis_core.field.QM31) (bw : ↑wi < (↑s).length) (bp : ↑pi < (↑s).length)
  (hne : ↑wi ≠ ↑pi) (cs : ∀ (j : Fin (↑s).length), CanonQM31 (↑s)[↑j]) (cw : CanonQM31 w) (ch : CanonQM31 h) :
  ∃ out,
    (do
          let old ← s.index_usize wi
          let v ← old.add w
          let s1 ← s.update wi v
          let old1 ← s1.index_usize pi
          let v1 ← old1.add h
          s1.update pi v1) =
        Aeneas.Std.Result.ok out ∧
      ∃ (hl : (↑out).length = (↑s).length),
        (∀ (j : Fin (↑out).length), CanonQM31 (↑out)[↑j]) ∧
          ∀ (j : Fin (↑s).length),
            absQM31 (↑out)[↑j] =
              (absQM31 (↑s)[↑j] + if ↑j = ↑wi then absQM31 w else 0) + if ↑j = ↑pi then absQM31 h else 0
'AspisRefine.Semantic.semB_scratch_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_array_from_fn {N : Aeneas.Std.Usize} {C : Type}
  (f : Aeneas.Std.core.ops.function.FnMut C Aeneas.Std.Usize AspisX1.aspis_core.field.QM31) (c : C)
  (model : ℕ → AspisV8R15.ExactTowerBase.QM31Exact)
  (hc :
    ∀ (i : Aeneas.Std.Usize),
      ↑i < ↑N → ∃ v, f.call_mut c i = Aeneas.Std.Result.ok (v, c) ∧ CanonQM31 v ∧ absQM31 v = model ↑i) :
  ∃ out,
    Aeneas.Std.core.array.from_fn N f c = Aeneas.Std.Result.ok out ∧
      (∀ (j : Fin ↑N), CanonQM31 (arrayAt out j)) ∧ ∀ (j : Fin ↑N), absQM31 (arrayAt out j) = model ↑j
'AspisRefine.Semantic.semB_array_from_fn' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_cast_u8_usize (x : Aeneas.Std.U8) :
  Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.Usize x = Aeneas.Std.core.convert.num.FromUsizeU8.from x
'AspisRefine.Semantic.semB_cast_u8_usize' depends on axioms: [propext, Quot.sound]
AspisRefine.Semantic.semB_cast_u16_usize (x : Aeneas.Std.U16) :
  Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.Usize x = Aeneas.Std.core.convert.num.FromUsizeU16.from x
'AspisRefine.Semantic.semB_cast_u16_usize' depends on axioms: [propext, Quot.sound]
AspisRefine.Semantic.semB_tag_coordinate_reads :
  ∃ groups,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATES =
        Aeneas.Std.Result.ok groups ∧
      ∀ (i : Fin 136) (side : Bool),
        have g := (semBGroupKey (semBEndpointGroup i side)).1;
        groups.index_usize (semBTagGroup i side) = Aeneas.Std.Result.ok (arrayAt groups g) ∧
          (arrayAt groups g).index_usize (semBTagLocal i side) =
              Aeneas.Std.Result.ok (semBIndexByte ↑(semBEndpointGroup i side)) ∧
            Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.Usize (semBIndexByte ↑(semBEndpointGroup i side)) =
              semBTagCoord i side
'AspisRefine.Semantic.semB_tag_coordinate_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_count_step (n c : ℕ) : semBTagCount (n + 1) c = semBTagCount n c + semBTagCountTerm c n
'AspisRefine.Semantic.semB_tag_count_step' depends on axioms: [propext]
AspisRefine.Semantic.semB_tag_count_bound (n c : ℕ) : semBTagCount n c ≤ 2 * n
'AspisRefine.Semantic.semB_tag_count_bound' depends on axioms: [propext, Quot.sound]
AspisRefine.Semantic.semB_tag_count_increment (counts : Aeneas.Std.Array Aeneas.Std.U16 30#usize)
  (index : Aeneas.Std.Usize) (hi : ↑index < 30) (hc : ↑(arrayAt counts ⟨↑index, ⋯⟩) ≤ 272) :
  have value := (arrayAt counts ⟨↑index, ⋯⟩).wrapping_add 1#u16;
  ∃ out,
    counts.update index value = Aeneas.Std.Result.ok out ∧
      ∀ (j : Fin ↑30#usize), ↑(arrayAt out j) = ↑(arrayAt counts j) + if ↑j = ↑index then 1 else 0
'AspisRefine.Semantic.semB_tag_count_increment' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_count_loop (counts : Aeneas.Std.Array Aeneas.Std.U16 30#usize) (index : Aeneas.Std.Usize)
  (hc : ∀ (j : Fin ↑30#usize), ↑(arrayAt counts j) = semBTagCount ↑index ↑j) :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop0 counts index =
        Aeneas.Std.Result.ok out ∧
      ∀ (j : Fin ↑30#usize), ↑(arrayAt out j) = semBTagCount (max 136 ↑index) ↑j
'AspisRefine.Semantic.semB_tag_count_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_count_chunk0 (j : Fin 5) :
  semBTagCount 136 (↑j + 0) = semBTagOffset ⟨↑j + 0 + 1, ⋯⟩ - semBTagOffset ⟨↑j + 0, ⋯⟩
'AspisRefine.Semantic.semB_tag_count_chunk0' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_count_chunk1 (j : Fin 5) :
  semBTagCount 136 (↑j + 5) = semBTagOffset ⟨↑j + 5 + 1, ⋯⟩ - semBTagOffset ⟨↑j + 5, ⋯⟩
'AspisRefine.Semantic.semB_tag_count_chunk1' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_count_chunk2 (j : Fin 5) :
  semBTagCount 136 (↑j + 10) = semBTagOffset ⟨↑j + 10 + 1, ⋯⟩ - semBTagOffset ⟨↑j + 10, ⋯⟩
'AspisRefine.Semantic.semB_tag_count_chunk2' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_count_chunk3 (j : Fin 5) :
  semBTagCount 136 (↑j + 15) = semBTagOffset ⟨↑j + 15 + 1, ⋯⟩ - semBTagOffset ⟨↑j + 15, ⋯⟩
'AspisRefine.Semantic.semB_tag_count_chunk3' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_count_chunk4 (j : Fin 5) :
  semBTagCount 136 (↑j + 20) = semBTagOffset ⟨↑j + 20 + 1, ⋯⟩ - semBTagOffset ⟨↑j + 20, ⋯⟩
'AspisRefine.Semantic.semB_tag_count_chunk4' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_count_chunk5 (j : Fin 5) :
  semBTagCount 136 (↑j + 25) = semBTagOffset ⟨↑j + 25 + 1, ⋯⟩ - semBTagOffset ⟨↑j + 25, ⋯⟩
'AspisRefine.Semantic.semB_tag_count_chunk5' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_count_totals (j : Fin 30) :
  semBTagCount 136 ↑j = semBTagOffset ⟨↑j + 1, ⋯⟩ - semBTagOffset ⟨↑j, ⋯⟩
'AspisRefine.Semantic.semB_tag_count_totals' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_offset_upper (j : Fin 31) : semBTagOffset j ≤ 272
'AspisRefine.Semantic.semB_tag_offset_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.SemBFact_copy_tag_dot (coordinate : Aeneas.Std.Usize) (s : Selectors) (hc : ↑coordinate < 30)
  (cs : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot coordinate s =
        Aeneas.Std.Result.ok out ∧
      CanonQM31 out ∧ absQM31 out = semBTagDotValue s ⟨↑coordinate, hc⟩
'AspisRefine.Semantic.SemBFact_copy_tag_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_suffix_split (s : Selectors) (j : Fin 4) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
  semBTagRawSuffix s j a c = semBTagRawSuffix s j a b + semBTagRawSuffix s j b c
'AspisRefine.Semantic.semB_tag_suffix_split' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_dot_loop (selectors : Selectors)
  (output : Aeneas.Std.Array AspisX1.aspis_core.field.M31 4#usize) (index stop : Aeneas.Std.Usize) (hi : ↑index ≤ ↑stop)
  (he : ↑stop ≤ 272) (cs : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt selectors.high j))
  (co : ∀ (j : Fin ↑4#usize), CanonM31 (arrayAt output j)) :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0 selectors output index
          stop =
        Aeneas.Std.Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonM31 (arrayAt out j)) ∧
        ∀ (j : Fin ↑4#usize),
          absM31 (arrayAt out j) = absM31 (arrayAt output j) + ↑(semBTagRawSuffix selectors j ↑index ↑stop)
'AspisRefine.Semantic.semB_tag_dot_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_offsets_loop (counts : Aeneas.Std.Array Aeneas.Std.U16 30#usize)
  (offsets : Aeneas.Std.Array Aeneas.Std.U16 31#usize) (coordinate : Aeneas.Std.Usize) (hc : ↑coordinate ≤ 30)
  (hcounts : ∀ (j : Fin ↑30#usize), ↑(arrayAt counts j) = semBTagOffset ⟨↑j + 1, ⋯⟩ - semBTagOffset ⟨↑j, ⋯⟩)
  (hoff : ∀ (j : Fin ↑31#usize), ↑j ≤ ↑coordinate → ↑(arrayAt offsets j) = semBTagOffset ⟨↑j, ⋯⟩) :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop1 counts offsets
          coordinate =
        Aeneas.Std.Result.ok out ∧
      ∀ (j : Fin ↑31#usize), ↑(arrayAt out j) = semBTagOffset ⟨↑j, ⋯⟩
'AspisRefine.Semantic.semB_tag_offsets_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.SemBFact_copy_tag_offsets :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_TAG_COORDINATE_OFFSETS = Aeneas.Std.Result.ok out ∧
      ∀ (j : Fin 31), ↑(arrayAt out j) = semBTagOffset j
'AspisRefine.Semantic.SemBFact_copy_tag_offsets' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_raw_no_wrap (raw : Aeneas.Std.U64) (x tag : AspisX1.aspis_core.field.M31) (n : ℕ)
  (hn : n < 4) (hr : ↑raw ≤ n * 2147483646 ^ 2) (cx : CanonM31 x) (ct : CanonM31 tag) :
  have product :=
    (Aeneas.Std.core.convert.num.FromU64U32.from x).wrapping_mul (Aeneas.Std.core.convert.num.FromU64U32.from tag);
  have out := raw.wrapping_add product;
  ↑product = ↑x * ↑tag ∧ ↑out = ↑raw + ↑x * ↑tag ∧ ↑out ≤ (n + 1) * 2147483646 ^ 2
'AspisRefine.Semantic.semB_tag_raw_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_raw_loop (selectors : Selectors) (index stop : Aeneas.Std.Usize)
  (raw : Aeneas.Std.Array Aeneas.Std.U64 4#usize) (n : ℕ) (hi : ↑index ≤ ↑stop) (he : ↑stop ≤ 272)
  (hn : n + (↑stop - ↑index) ≤ 4) (cs : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt selectors.high j))
  (hr : ∀ (j : Fin ↑4#usize), ↑(arrayAt raw j) ≤ n * 2147483646 ^ 2) :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop0 selectors index stop
          raw =
        Aeneas.Std.Result.ok (selectors, stop, out) ∧
      (∀ (j : Fin ↑4#usize), ↑(arrayAt out j) = ↑(arrayAt raw j) + semBTagRawSuffix selectors j ↑index ↑stop) ∧
        ∀ (j : Fin ↑4#usize), ↑(arrayAt out j) ≤ (n + (↑stop - ↑index)) * 2147483646 ^ 2
'AspisRefine.Semantic.semB_tag_raw_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_qm_word_canon (x : AspisX1.aspis_core.field.QM31) (cx : CanonQM31 x) (j : Fin 4) :
  CanonM31 (semBQMWord x j)
'AspisRefine.Semantic.semB_qm_word_canon' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_raw_step (selectors : Selectors) (stop index : Aeneas.Std.Usize)
  (raw : Aeneas.Std.Array Aeneas.Std.U64 4#usize) (n : ℕ) (hn : n < 4) (hi : ↑index < ↑stop) (he : ↑stop ≤ 272)
  (cs : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt selectors.high j))
  (hr : ∀ (j : Fin ↑4#usize), ↑(arrayAt raw j) ≤ n * 2147483646 ^ 2) :
  let k := ⟨↑index, ⋯⟩;
  let high :=
    Aeneas.Std.core.convert.num.FromUsizeU8.from
      (arrayAt AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_TAG_TERMS.1 k);
  have value := arrayAt selectors.high ⟨↑high, ⋯⟩;
  have tag := arrayAt AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_TAG_TERMS.2 k;
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop0.body selectors stop
          index raw =
        Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.cont (index.wrapping_add 1#usize, out)) ∧
      (∀ (j : Fin ↑4#usize), ↑(arrayAt out j) = ↑(arrayAt raw j) + ↑(semBQMWord value j) * ↑tag) ∧
        ∀ (j : Fin ↑4#usize), ↑(arrayAt out j) ≤ (n + 1) * 2147483646 ^ 2
'AspisRefine.Semantic.semB_tag_raw_step' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_reduce_loop (output : Aeneas.Std.Array AspisX1.aspis_core.field.M31 4#usize)
  (raw : Aeneas.Std.Array Aeneas.Std.U64 4#usize) (limb : Aeneas.Std.Usize)
  (co : ∀ (j : Fin ↑4#usize), CanonM31 (arrayAt output j)) :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop1 output raw limb =
        Aeneas.Std.Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonM31 (arrayAt out j)) ∧
        ∀ (j : Fin ↑4#usize),
          absM31 (arrayAt out j) = absM31 (arrayAt output j) + if ↑limb ≤ ↑j then ↑↑(arrayAt raw j) else 0
'AspisRefine.Semantic.semB_tag_reduce_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_scratch_abs (s : Aeneas.Std.Slice AspisX1.aspis_core.field.QM31) (n : ℕ)
  (h : n < (↑s).length) : semBScratchAbs s n = absQM31 (↑s)[n]
'AspisRefine.Semantic.semB_scratch_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tensor_tags (s : Selectors) (scratch : Aeneas.Std.Slice AspisX1.aspis_core.field.QM31)
  (start count : Aeneas.Std.Usize) (hb : ↑start + ↑count ≤ 30)
  (cs : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) :
  ∃ out,
    Aeneas.Std.core.array.from_fn 4#usize
          AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
          (count, scratch, start, s) =
        Aeneas.Std.Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out j)) ∧
        ∀ (j : Fin ↑4#usize),
          absQM31 (arrayAt out j) = if h : ↑j < ↑count then semBTagDotValue s ⟨↑start + ↑j, ⋯⟩ else 0
'AspisRefine.Semantic.semB_tensor_tags' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tensor_weights (scratch : Aeneas.Std.Slice AspisX1.aspis_core.field.QM31)
  (start count : Aeneas.Std.Usize) (hb : ↑start + ↑count ≤ 30) (hs : 103 ≤ (↑scratch).length)
  (cs : ∀ (j : Fin (↑scratch).length), CanonQM31 (↑scratch)[↑j]) :
  ∃ out,
    Aeneas.Std.core.array.from_fn 4#usize
          AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
          (count, scratch, start) =
        Aeneas.Std.Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out j)) ∧
        ∀ (j : Fin ↑4#usize),
          absQM31 (arrayAt out j) = if ↑j < ↑count then semBScratchAbs scratch (30 + ↑start + ↑j) else 0
'AspisRefine.Semantic.semB_tensor_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tensor_lows (s : Selectors) (start count : Aeneas.Std.Usize) (hb : ↑start + ↑count ≤ 30)
  (cs : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt s.low j)) :
  ∃ out,
    Aeneas.Std.core.array.from_fn 4#usize
          AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
          (count, s, start) =
        Aeneas.Std.Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out j)) ∧
        ∀ (j : Fin ↑4#usize),
          absQM31 (arrayAt out j) =
            if h : ↑j < ↑count then absQM31 (arrayAt s.low (semBGroupKey ⟨↑start + ↑j, ⋯⟩).2) else 0
'AspisRefine.Semantic.semB_tensor_lows' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.SemBFact_copy_tensor_build (selectors : Selectors) (index : Aeneas.Std.U64)
  (variant : AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1)
  (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt selectors.high j)) :
  ∃ out,
    (do
          let v ←
            Aeneas.Std.alloc.vec.from_elem AspisX1.aspis_core.field.QM31.Insts.CoreCloneClone
                AspisX1.aspis_core.field.QM31.ZERO
                AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_SCRATCH
          AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop selectors index variant
              v 0#usize) =
        Aeneas.Std.Result.ok out ∧
      ∃ (hl : (↑out).length = 103),
        (∀ (j : Fin (↑out).length), CanonQM31 (↑out)[↑j]) ∧
          ∀ (j : Fin 103), absQM31 (↑out)[↑j] = semBTensorSuffix selectors (↑index) (semBCopyVariant variant) 0 ↑j
'AspisRefine.Semantic.SemBFact_copy_tensor_build' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.SemBFact_copy_tensor_loop (selectors : Selectors) (index : Aeneas.Std.U64)
  (variant : AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1)
  (v : Aeneas.Std.alloc.vec.Vec AspisX1.aspis_core.field.QM31) (linkIndex : Aeneas.Std.Usize) (hs : 103 ≤ (↑v).length)
  (cv : ∀ (j : Fin (↑v).length), CanonQM31 (↑v)[↑j])
  (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt selectors.high j)) :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop selectors index variant v
          linkIndex =
        Aeneas.Std.Result.ok out ∧
      ∃ (hl : (↑out).length = (↑v).length),
        (∀ (j : Fin (↑out).length), CanonQM31 (↑out)[↑j]) ∧
          ∀ (j : Fin (↑v).length),
            absQM31 (↑out)[↑j] =
              absQM31 (↑v)[↑j] + semBTensorSuffix selectors (↑index) (semBCopyVariant variant) ↑linkIndex ↑j
'AspisRefine.Semantic.SemBFact_copy_tensor_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.SemBFact_public_digest_packed (contract : AspisContracts.CoreArraySliceOps.arrayMap)
  (p : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
  (o : AspisX1.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
  (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) (cl : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt s.low j))
  (co : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt o.z j)) (ca : ∀ (j : Fin ↑8#usize), CanonM31 (arrayAt p.anchor j))
  (cn : ∀ (j : Fin ↑8#usize), CanonM31 (arrayAt p.nullifier j))
  (cr :
    ∀ (r : Aeneas.Std.Array AspisX1.aspis_core.field.M31 8#usize),
      p.recipient = some r → ∀ (j : Fin ↑8#usize), CanonM31 (arrayAt r j))
  (cc : ∀ (j : Fin ↑8#usize), CanonM31 (arrayAt p.change j))
  (cf : ∀ (k : Fin ↑20#usize) (j : Fin ↑8#usize), CanonM31 (arrayAt (arrayAt p.transition.live_snapshot.frontier k) j))
  (ct : ∀ (j : Fin ↑8#usize), CanonM31 (arrayAt p.transition.candidate_afterstate.next_root j))
  (cu :
    ∀ (k : Fin ↑20#usize) (j : Fin ↑8#usize),
      CanonM31 (arrayAt (arrayAt p.transition.candidate_afterstate.next_frontier k) j)) :
  ∃ out,
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_packed p o s =
        Aeneas.Std.Result.ok out ∧
      (∀ (j : Fin ↑2#usize), CanonQM31 (arrayAt out j)) ∧
        ∀ (j : Fin 2), absQM31 (arrayAt out j) = semanticDigestGroup p o s j
'AspisRefine.Semantic.SemBFact_public_digest_packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.array.Array.map]
```

## AspisSemBScratchAdd

```lean
AspisRefine.Semantic.semB_scratch_add_two (s : Slice aspis_core.field.QM31) (wi pi : Usize)
  (w h : aspis_core.field.QM31) (bw : ↑wi < (↑s).length) (bp : ↑pi < (↑s).length) (hne : ↑wi ≠ ↑pi)
  (cs : ∀ (j : Fin (↑s).length), CanonQM31 (↑s)[↑j]) (cw : CanonQM31 w) (ch : CanonQM31 h) :
  ∃ out,
    (do
          let old ← s.index_usize wi
          let v ← old.add w
          let s1 ← s.update wi v
          let old1 ← s1.index_usize pi
          let v1 ← old1.add h
          s1.update pi v1) =
        Result.ok out ∧
      ∃ (hl : (↑out).length = (↑s).length),
        (∀ (j : Fin (↑out).length), CanonQM31 (↑out)[↑j]) ∧
          ∀ (j : Fin (↑s).length),
            absQM31 (↑out)[↑j] =
              (absQM31 (↑s)[↑j] + if ↑j = ↑wi then absQM31 w else 0) + if ↑j = ↑pi then absQM31 h else 0
'AspisRefine.Semantic.semB_scratch_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBSourceArray

```lean
AspisRefine.Semantic.semB_array_from_fn {N : Usize} {C : Type}
  (f : core.ops.function.FnMut C Usize aspis_core.field.QM31) (c : C) (model : ℕ → QM31Exact)
  (hc : ∀ (i : Usize), ↑i < ↑N → ∃ v, f.call_mut c i = Result.ok (v, c) ∧ CanonQM31 v ∧ absQM31 v = model ↑i) :
  ∃ out,
    core.array.from_fn N f c = Result.ok out ∧
      (∀ (j : Fin ↑N), CanonQM31 (arrayAt out j)) ∧ ∀ (j : Fin ↑N), absQM31 (arrayAt out j) = model ↑j
'AspisRefine.Semantic.semB_array_from_fn' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagCoordinates

```lean
AspisRefine.Semantic.semB_cast_u8_usize (x : U8) : UScalar.cast UScalarTy.Usize x = core.convert.num.FromUsizeU8.from x
'AspisRefine.Semantic.semB_cast_u8_usize' depends on axioms: [propext, Quot.sound]
AspisRefine.Semantic.semB_cast_u16_usize (x : U16) :
  UScalar.cast UScalarTy.Usize x = core.convert.num.FromUsizeU16.from x
'AspisRefine.Semantic.semB_cast_u16_usize' depends on axioms: [propext, Quot.sound]
AspisRefine.Semantic.semB_tag_coordinate_reads :
  ∃ groups,
    COPY_GROUP_LOCAL_COORDINATES = Result.ok groups ∧
      ∀ (i : Fin 136) (side : Bool),
        have g := (semBGroupKey (semBEndpointGroup i side)).1;
        groups.index_usize (semBTagGroup i side) = Result.ok (arrayAt groups g) ∧
          (arrayAt groups g).index_usize (semBTagLocal i side) = Result.ok (semBIndexByte ↑(semBEndpointGroup i side)) ∧
            UScalar.cast UScalarTy.Usize (semBIndexByte ↑(semBEndpointGroup i side)) = semBTagCoord i side
'AspisRefine.Semantic.semB_tag_coordinate_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagCount

```lean
AspisRefine.Semantic.semB_tag_count_step (n c : ℕ) : semBTagCount (n + 1) c = semBTagCount n c + semBTagCountTerm c n
'AspisRefine.Semantic.semB_tag_count_step' depends on axioms: [propext]
AspisRefine.Semantic.semB_tag_count_bound (n c : ℕ) : semBTagCount n c ≤ 2 * n
'AspisRefine.Semantic.semB_tag_count_bound' depends on axioms: [propext, Quot.sound]
AspisRefine.Semantic.semB_tag_count_increment (counts : Std.Array U16 30#usize) (index : Usize) (hi : ↑index < 30)
  (hc : ↑(arrayAt counts ⟨↑index, ⋯⟩) ≤ 272) :
  have value := (arrayAt counts ⟨↑index, ⋯⟩).wrapping_add 1#u16;
  ∃ out,
    counts.update index value = Result.ok out ∧
      ∀ (j : Fin ↑30#usize), ↑(arrayAt out j) = ↑(arrayAt counts j) + if ↑j = ↑index then 1 else 0
'AspisRefine.Semantic.semB_tag_count_increment' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_count_loop (counts : Std.Array U16 30#usize) (index : Usize)
  (hc : ∀ (j : Fin ↑30#usize), ↑(arrayAt counts j) = semBTagCount ↑index ↑j) :
  ∃ out,
    build_copy_tag_coordinate_offsets_loop0 counts index = Result.ok out ∧
      ∀ (j : Fin ↑30#usize), ↑(arrayAt out j) = semBTagCount (max 136 ↑index) ↑j
'AspisRefine.Semantic.semB_tag_count_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagCountChunk0

```lean
AspisRefine.Semantic.semB_tag_count_chunk0 (j : Fin 5) :
  semBTagCount 136 (↑j + 0) = semBTagOffset ⟨↑j + 0 + 1, ⋯⟩ - semBTagOffset ⟨↑j + 0, ⋯⟩
'AspisRefine.Semantic.semB_tag_count_chunk0' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagCountChunk1

```lean
AspisRefine.Semantic.semB_tag_count_chunk1 (j : Fin 5) :
  semBTagCount 136 (↑j + 5) = semBTagOffset ⟨↑j + 5 + 1, ⋯⟩ - semBTagOffset ⟨↑j + 5, ⋯⟩
'AspisRefine.Semantic.semB_tag_count_chunk1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagCountChunk2

```lean
AspisRefine.Semantic.semB_tag_count_chunk2 (j : Fin 5) :
  semBTagCount 136 (↑j + 10) = semBTagOffset ⟨↑j + 10 + 1, ⋯⟩ - semBTagOffset ⟨↑j + 10, ⋯⟩
'AspisRefine.Semantic.semB_tag_count_chunk2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagCountChunk3

```lean
AspisRefine.Semantic.semB_tag_count_chunk3 (j : Fin 5) :
  semBTagCount 136 (↑j + 15) = semBTagOffset ⟨↑j + 15 + 1, ⋯⟩ - semBTagOffset ⟨↑j + 15, ⋯⟩
'AspisRefine.Semantic.semB_tag_count_chunk3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagCountChunk4

```lean
AspisRefine.Semantic.semB_tag_count_chunk4 (j : Fin 5) :
  semBTagCount 136 (↑j + 20) = semBTagOffset ⟨↑j + 20 + 1, ⋯⟩ - semBTagOffset ⟨↑j + 20, ⋯⟩
'AspisRefine.Semantic.semB_tag_count_chunk4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagCountChunk5

```lean
AspisRefine.Semantic.semB_tag_count_chunk5 (j : Fin 5) :
  semBTagCount 136 (↑j + 25) = semBTagOffset ⟨↑j + 25 + 1, ⋯⟩ - semBTagOffset ⟨↑j + 25, ⋯⟩
'AspisRefine.Semantic.semB_tag_count_chunk5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagCountData

```lean
AspisRefine.Semantic.semB_tag_count_totals (j : Fin 30) :
  semBTagCount 136 ↑j = semBTagOffset ⟨↑j + 1, ⋯⟩ - semBTagOffset ⟨↑j, ⋯⟩
'AspisRefine.Semantic.semB_tag_count_totals' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_offset_upper (j : Fin 31) : semBTagOffset j ≤ 272
'AspisRefine.Semantic.semB_tag_offset_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagDot

```lean
AspisRefine.Semantic.SemBFact_copy_tag_dot (coordinate : Usize) (s : Selectors) (hc : ↑coordinate < 30)
  (cs : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) :
  ∃ out,
    copy_tag_coordinate_dot coordinate s = Result.ok out ∧
      CanonQM31 out ∧ absQM31 out = semBTagDotValue s ⟨↑coordinate, hc⟩
'AspisRefine.Semantic.SemBFact_copy_tag_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagDotLoop

```lean
AspisRefine.Semantic.semB_tag_suffix_split (s : Selectors) (j : Fin 4) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
  semBTagRawSuffix s j a c = semBTagRawSuffix s j a b + semBTagRawSuffix s j b c
'AspisRefine.Semantic.semB_tag_suffix_split' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_dot_loop (selectors : Selectors) (output : Std.Array aspis_core.field.M31 4#usize)
  (index stop : Usize) (hi : ↑index ≤ ↑stop) (he : ↑stop ≤ 272)
  (cs : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt selectors.high j))
  (co : ∀ (j : Fin ↑4#usize), CanonM31 (arrayAt output j)) :
  ∃ out,
    copy_tag_coordinate_dot_loop0 selectors output index stop = Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonM31 (arrayAt out j)) ∧
        ∀ (j : Fin ↑4#usize),
          absM31 (arrayAt out j) = absM31 (arrayAt output j) + ↑(semBTagRawSuffix selectors j ↑index ↑stop)
'AspisRefine.Semantic.semB_tag_dot_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagOffsets

```lean
AspisRefine.Semantic.semB_tag_offsets_loop (counts : Std.Array U16 30#usize) (offsets : Std.Array U16 31#usize)
  (coordinate : Usize) (hc : ↑coordinate ≤ 30)
  (hcounts : ∀ (j : Fin ↑30#usize), ↑(arrayAt counts j) = semBTagOffset ⟨↑j + 1, ⋯⟩ - semBTagOffset ⟨↑j, ⋯⟩)
  (hoff : ∀ (j : Fin ↑31#usize), ↑j ≤ ↑coordinate → ↑(arrayAt offsets j) = semBTagOffset ⟨↑j, ⋯⟩) :
  ∃ out,
    build_copy_tag_coordinate_offsets_loop1 counts offsets coordinate = Result.ok out ∧
      ∀ (j : Fin ↑31#usize), ↑(arrayAt out j) = semBTagOffset ⟨↑j, ⋯⟩
'AspisRefine.Semantic.semB_tag_offsets_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.SemBFact_copy_tag_offsets :
  ∃ out, COPY_TAG_COORDINATE_OFFSETS = Result.ok out ∧ ∀ (j : Fin 31), ↑(arrayAt out j) = semBTagOffset j
'AspisRefine.Semantic.SemBFact_copy_tag_offsets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagRawBounds

```lean
AspisRefine.Semantic.semB_tag_raw_no_wrap (raw : U64) (x tag : aspis_core.field.M31) (n : ℕ) (hn : n < 4)
  (hr : ↑raw ≤ n * 2147483646 ^ 2) (cx : CanonM31 x) (ct : CanonM31 tag) :
  have product := (core.convert.num.FromU64U32.from x).wrapping_mul (core.convert.num.FromU64U32.from tag);
  have out := raw.wrapping_add product;
  ↑product = ↑x * ↑tag ∧ ↑out = ↑raw + ↑x * ↑tag ∧ ↑out ≤ (n + 1) * 2147483646 ^ 2
'AspisRefine.Semantic.semB_tag_raw_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagRawLoop

```lean
AspisRefine.Semantic.semB_tag_raw_loop (selectors : Selectors) (index stop : Usize) (raw : Std.Array U64 4#usize)
  (n : ℕ) (hi : ↑index ≤ ↑stop) (he : ↑stop ≤ 272) (hn : n + (↑stop - ↑index) ≤ 4)
  (cs : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt selectors.high j))
  (hr : ∀ (j : Fin ↑4#usize), ↑(arrayAt raw j) ≤ n * 2147483646 ^ 2) :
  ∃ out,
    copy_tag_coordinate_dot_loop0_loop0 selectors index stop raw = Result.ok (selectors, stop, out) ∧
      (∀ (j : Fin ↑4#usize), ↑(arrayAt out j) = ↑(arrayAt raw j) + semBTagRawSuffix selectors j ↑index ↑stop) ∧
        ∀ (j : Fin ↑4#usize), ↑(arrayAt out j) ≤ (n + (↑stop - ↑index)) * 2147483646 ^ 2
'AspisRefine.Semantic.semB_tag_raw_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagRawStep

```lean
AspisRefine.Semantic.semB_qm_word_canon (x : aspis_core.field.QM31) (cx : CanonQM31 x) (j : Fin 4) :
  CanonM31 (semBQMWord x j)
'AspisRefine.Semantic.semB_qm_word_canon' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tag_raw_step (selectors : Selectors) (stop index : Usize) (raw : Std.Array U64 4#usize)
  (n : ℕ) (hn : n < 4) (hi : ↑index < ↑stop) (he : ↑stop ≤ 272)
  (cs : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt selectors.high j))
  (hr : ∀ (j : Fin ↑4#usize), ↑(arrayAt raw j) ≤ n * 2147483646 ^ 2) :
  let k := ⟨↑index, ⋯⟩;
  let high := core.convert.num.FromUsizeU8.from (arrayAt COPY_TAG_TERMS.1 k);
  have value := arrayAt selectors.high ⟨↑high, ⋯⟩;
  have tag := arrayAt COPY_TAG_TERMS.2 k;
  ∃ out,
    copy_tag_coordinate_dot_loop0_loop0.body selectors stop index raw =
        Result.ok (ControlFlow.cont (index.wrapping_add 1#usize, out)) ∧
      (∀ (j : Fin ↑4#usize), ↑(arrayAt out j) = ↑(arrayAt raw j) + ↑(semBQMWord value j) * ↑tag) ∧
        ∀ (j : Fin ↑4#usize), ↑(arrayAt out j) ≤ (n + 1) * 2147483646 ^ 2
'AspisRefine.Semantic.semB_tag_raw_step' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTagReduce

```lean
AspisRefine.Semantic.semB_tag_reduce_loop (output : Std.Array aspis_core.field.M31 4#usize)
  (raw : Std.Array U64 4#usize) (limb : Usize) (co : ∀ (j : Fin ↑4#usize), CanonM31 (arrayAt output j)) :
  ∃ out,
    copy_tag_coordinate_dot_loop0_loop1 output raw limb = Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonM31 (arrayAt out j)) ∧
        ∀ (j : Fin ↑4#usize),
          absM31 (arrayAt out j) = absM31 (arrayAt output j) + if ↑limb ≤ ↑j then ↑↑(arrayAt raw j) else 0
'AspisRefine.Semantic.semB_tag_reduce_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTensorArrays

```lean
AspisRefine.Semantic.semB_scratch_abs (s : Slice aspis_core.field.QM31) (n : ℕ) (h : n < (↑s).length) :
  semBScratchAbs s n = absQM31 (↑s)[n]
'AspisRefine.Semantic.semB_scratch_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tensor_tags (s : Selectors) (scratch : Slice aspis_core.field.QM31) (start count : Usize)
  (hb : ↑start + ↑count ≤ 30) (cs : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) :
  ∃ out,
    core.array.from_fn 4#usize finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
          (count, scratch, start, s) =
        Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out j)) ∧
        ∀ (j : Fin ↑4#usize),
          absQM31 (arrayAt out j) = if h : ↑j < ↑count then semBTagDotValue s ⟨↑start + ↑j, ⋯⟩ else 0
'AspisRefine.Semantic.semB_tensor_tags' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tensor_weights (scratch : Slice aspis_core.field.QM31) (start count : Usize)
  (hb : ↑start + ↑count ≤ 30) (hs : 103 ≤ (↑scratch).length)
  (cs : ∀ (j : Fin (↑scratch).length), CanonQM31 (↑scratch)[↑j]) :
  ∃ out,
    core.array.from_fn 4#usize finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
          (count, scratch, start) =
        Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out j)) ∧
        ∀ (j : Fin ↑4#usize),
          absQM31 (arrayAt out j) = if ↑j < ↑count then semBScratchAbs scratch (30 + ↑start + ↑j) else 0
'AspisRefine.Semantic.semB_tensor_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Semantic.semB_tensor_lows (s : Selectors) (start count : Usize) (hb : ↑start + ↑count ≤ 30)
  (cs : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt s.low j)) :
  ∃ out,
    core.array.from_fn 4#usize finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
          (count, s, start) =
        Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out j)) ∧
        ∀ (j : Fin ↑4#usize),
          absQM31 (arrayAt out j) =
            if h : ↑j < ↑count then absQM31 (arrayAt s.low (semBGroupKey ⟨↑start + ↑j, ⋯⟩).2) else 0
'AspisRefine.Semantic.semB_tensor_lows' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTensorBuild

```lean
AspisRefine.Semantic.SemBFact_copy_tensor_build (selectors : Selectors) (index : U64)
  (variant : PoolV1PairForestCompiledVariantV1) (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt selectors.high j)) :
  ∃ out,
    (do
          let v ←
            alloc.vec.from_elem aspis_core.field.QM31.Insts.CoreCloneClone aspis_core.field.QM31.ZERO
                COPY_SELECTOR_TENSOR_SCRATCH
          evaluate_with_selectors_loop selectors index variant v 0#usize) =
        Result.ok out ∧
      ∃ (hl : (↑out).length = 103),
        (∀ (j : Fin (↑out).length), CanonQM31 (↑out)[↑j]) ∧
          ∀ (j : Fin 103), absQM31 (↑out)[↑j] = semBTensorSuffix selectors (↑index) (semBCopyVariant variant) 0 ↑j
'AspisRefine.Semantic.SemBFact_copy_tensor_build' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisSemBTensorLoop

```lean
AspisRefine.Semantic.SemBFact_copy_tensor_loop (selectors : Selectors) (index : U64)
  (variant : PoolV1PairForestCompiledVariantV1) (v : alloc.vec.Vec aspis_core.field.QM31) (linkIndex : Usize)
  (hs : 103 ≤ (↑v).length) (cv : ∀ (j : Fin (↑v).length), CanonQM31 (↑v)[↑j])
  (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt selectors.high j)) :
  ∃ out,
    evaluate_with_selectors_loop selectors index variant v linkIndex = Result.ok out ∧
      ∃ (hl : (↑out).length = (↑v).length),
        (∀ (j : Fin (↑out).length), CanonQM31 (↑out)[↑j]) ∧
          ∀ (j : Fin (↑v).length),
            absQM31 (↑out)[↑j] =
              absQM31 (↑v)[↑j] + semBTensorSuffix selectors (↑index) (semBCopyVariant variant) ↑linkIndex ↑j
'AspisRefine.Semantic.SemBFact_copy_tensor_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
```
