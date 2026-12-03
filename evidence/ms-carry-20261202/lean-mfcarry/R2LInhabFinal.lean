import R2LInhabPoseidon

noncomputable section
namespace PTOP.R2L.Inhab
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_trace pair_forest_copy_builder
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local instance] Classical.propDecidable

/-- `pair_forest_copy_builder.raw` is total and is the identity on any 8-word digest. -/
theorem raw_ok (d : Digest) : raw d = ok d := by
  have h8 : (8#usize).val = 8 := rfl
  unfold raw
  have hspec := core.array.from_fn.spec_getElem! 8#usize
    raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (inv := fun _ st => st = d)
    (post := fun j v => v = d[j]!)
    d rfl (by
      intro i st hi hst
      subst st
      rw [h8] at hi
      dsimp only [raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
        raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut]
      rw [I2.idx_ok29 d i (by rw [h8]; exact hi), bind_ok]
      simp only [WP.spec_ok]
      exact ⟨rfl, rfl⟩)
  obtain ⟨out, hout, hget⟩ := I2.spec_to_ok29 hspec
  have heq : out = d := by
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem
    · rw [out.property, d.property]
    · intro k hk1 hk2
      have hk8 : k < 8 := by rw [out.property, h8] at hk1; exact hk1
      have := hget k (by rw [h8]; exact hk8)
      simpa [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] using this
  rw [hout, heq]

private theorem records_loop_ok (platform : I1.PlatformWord64)
    (a : Array Digest 3#usize) (a1 : Array Bool 3#usize) (b : Bool)
    (pvmwv : payment_relation.PoolV1MembershipWitnessV1) (other : Digest)
    (bits : Array U32 24#usize) (sibs : Array (Array U32 8#usize) 24#usize) :
    ∃ bits1 sibs1,
      records_loop { start := 0#u32, «end» := 24#u32 } a a1 b pvmwv other bits sibs =
        ok (bits1, sibs1) := by
  have h3 : (3#usize).val = 3 := rfl
  have h20 : (20#usize).val = 20 := rfl
  have h21 : (21#usize).val = 21 := rfl
  have h24u : (24#usize).val = 24 := rfl
  have h24 : (24#u32).val = 24 := rfl
  unfold records_loop
  obtain ⟨⟨bits1, sibs1⟩, hres, _⟩ := I2.loop_ok_inv30
    (fun st : (core.ops.range.Range U32) × payment_relation.PoolV1MembershipWitnessV1 ×
        (Array U32 24#usize) × (Array (Array U32 8#usize) 24#usize) =>
      records_loop.body a a1 b other st.1 st.2.1 st.2.2.1 st.2.2.2)
    (fun st => 24 - st.1.start.val)
    (fun st => st.1.«end» = 24#u32 ∧ st.1.start.val ≤ 24)
    (fun _ => True)
    ({ start := 0#u32, «end» := 24#u32 }, pvmwv, bits, sibs) ⟨rfl, by simp⟩ (by
      rintro ⟨iter, m, bs, ss⟩ ⟨hend, hle⟩
      dsimp only at hend hle
      unfold records_loop.body
      by_cases hlt_nat : iter.start.val < 24
      · have hlt_v : iter.start.val < iter.«end».val := by rw [hend, h24]; exact hlt_nat
        have hmax : iter.start.val < U32.max := by scalar_tac
        have hnext : ∃ iter1 : core.ops.range.Range U32,
            core.iter.range.IteratorRange.next core.iter.range.StepU32 iter =
              ok (some iter.start, iter1) ∧
            iter1.«end» = 24#u32 ∧ iter1.start.val = iter.start.val + 1 := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdU32.lt, core.clone.impls.CloneU32.clone,
            hlt_v, hmax]
          exact hend
        obtain ⟨iter1, hnext_eq, hend1, hstart1⟩ := hnext
        have hcast : (UScalar.cast .Usize iter.start).val = iter.start.val := by
          simp only [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, platform]
          rw [Nat.mod_eq_of_lt (by omega)]
        by_cases h0 : UScalar.cast .Usize iter.start = 0#usize
        · obtain ⟨bs1, hbs1⟩ := I2.upd_ex29 bs (UScalar.cast .Usize iter.start)
            (core.convert.num.FromU32Bool.from b) (by rw [h24u, hcast]; exact hlt_nat)
          obtain ⟨ss1, hss1⟩ := I2.upd_ex29 ss (UScalar.cast .Usize iter.start)
            other (by rw [h24u, hcast]; exact hlt_nat)
          refine ⟨.cont (iter1, m, bs1, ss1), ?_, ⟨hend1, by rw [hstart1]; omega⟩, by dsimp only; omega⟩
          rw [h0] at hbs1 hss1
          rw [hnext_eq, bind_ok]
          simp [lift, h0, hbs1, raw_ok, hss1]
        · have hl_pos : 1 ≤ iter.start.val := by
            have hne0 : iter.start.val ≠ 0 := by
              intro hz; apply h0; apply UScalar.eq_of_val_eq; rw [hcast]; exact hz
            omega
          by_cases hle20 : UScalar.cast .Usize iter.start ≤ 20#usize
          · have hl_le20 : iter.start.val ≤ 20 := by
              have := (UScalar.le_equiv _ _).mp hle20; rw [hcast, h20] at this; exact this
            have hsub1 : (Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 1#usize).val =
                iter.start.val - 1 := by
              have h1 : (1#usize).val = 1 := rfl
              change ((UScalar.cast .Usize iter.start).bv - (1#usize).bv).toNat = iter.start.val - 1
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, UScalar.bv_toNat, UScalar.bv_toNat, hcast, h1]; omega),
                UScalar.bv_toNat, UScalar.bv_toNat, hcast, h1]
            let bitv : U32 := Std.U32.wrapping_shr m.index (Std.U32.wrapping_sub iter.start 1#u32) &&& 1#u32
            let sibv : Digest := m.siblings[(Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 1#usize).val]!
            obtain ⟨bs1, hbs1⟩ := I2.upd_ex29 bs (UScalar.cast .Usize iter.start) bitv
              (by rw [h24u, hcast]; exact hlt_nat)
            obtain ⟨ss1, hss1⟩ := I2.upd_ex29 ss (UScalar.cast .Usize iter.start) sibv
              (by rw [h24u, hcast]; exact hlt_nat)
            refine ⟨.cont (iter1, m, bs1, ss1), ?_, ⟨hend1, by rw [hstart1]; omega⟩, by dsimp only; omega⟩
            have hidx := I2.idx_ok29 m.siblings (Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 1#usize)
              (by rw [h20, hsub1]; omega)
            have hsz : Usize.size = 2 ^ 64 := by simp [Usize.size, Usize.numBits, platform]
            have hcast_mod : iter.start.val % Usize.size = iter.start.val := Nat.mod_eq_of_lt (by omega)
            rw [hnext_eq, bind_ok]
            simp only [sibv, bitv, hsub1, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hbs1 hss1
            simp only [hsub1, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hidx
            simp [lift, h0, hle20, hl_le20, hidx, raw_ok, hbs1, hss1]
          · have hl_ge21 : 21 ≤ iter.start.val := by
              have : ¬ iter.start.val ≤ 20 := fun h => hle20 ((UScalar.le_equiv _ _).mpr (by rw [hcast, h20]; exact h))
              omega
            have hsub21 : (Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 21#usize).val =
                iter.start.val - 21 := by
              change ((UScalar.cast .Usize iter.start).bv - (21#usize).bv).toNat = iter.start.val - 21
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, UScalar.bv_toNat, UScalar.bv_toNat, hcast, h21]; omega),
                UScalar.bv_toNat, UScalar.bv_toNat, hcast, h21]
            let bitv : U32 := core.convert.num.FromU32Bool.from
              (a1[(Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 21#usize).val]!)
            let sibv : Digest := a[(Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 21#usize).val]!
            obtain ⟨bs1, hbs1⟩ := I2.upd_ex29 bs (UScalar.cast .Usize iter.start) bitv
              (by rw [h24u, hcast]; exact hlt_nat)
            obtain ⟨ss1, hss1⟩ := I2.upd_ex29 ss (UScalar.cast .Usize iter.start) sibv
              (by rw [h24u, hcast]; exact hlt_nat)
            refine ⟨.cont (iter1, m, bs1, ss1), ?_, ⟨hend1, by rw [hstart1]; omega⟩, by dsimp only; omega⟩
            have hidx1 := I2.idx_ok29 a1 (Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 21#usize)
              (by rw [h3, hsub21]; omega)
            have hidx2 := I2.idx_ok29 a (Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 21#usize)
              (by rw [h3, hsub21]; omega)
            rw [hnext_eq, bind_ok]
            have hnotle20 : ¬ iter.start.val ≤ 20 := by omega
            simp only [bitv, sibv, hsub21, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hbs1 hss1
            change bs.update (UScalar.cast UScalarTy.Usize iter.start)
              (core.convert.num.FromU32Bool.from ((a1.val)[iter.start.val - 21]?.getD false)) = ok bs1 at hbs1
            simp only [hsub21, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hidx1 hidx2
            simp [lift, h0, hnotle20, hidx1, hidx2, raw_ok, hbs1, hss1]
      · have hnlt : ¬ iter.start.val < iter.«end».val := by rw [hend, h24]; omega
        have hnext : core.iter.range.IteratorRange.next core.iter.range.StepU32 iter =
            ok (none, iter) := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdU32.lt, hnlt]
        refine ⟨.done (bs, ss), ?_, trivial⟩
        rw [hnext, bind_ok]; simp)
  exact ⟨bits1, sibs1, hres⟩

/-- Step 6: `CopyRecords.new` is unconditionally total on all inputs. -/
theorem copy_records_new_ok (platform : I1.PlatformWord64)
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (recipient : Option payment_relation.PoolV1OutputNoteWitnessV1)
    (change : payment_relation.PoolV1OutputNoteWitnessV1)
    (snapshot : pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (asset : aspis_core.field.M31) :
    ∃ records, CopyRecords.new input out_value recipient change snapshot asset = ok records := by
  have h20 : (20#usize).val = 20 := rfl
  have h21 : (21#usize).val = 21 := rfl
  let other : Digest := if input.pair.selected_second
    then input.pair.pair_leaf.first_commitment
    else input.pair.pair_leaf.second_commitment
  obtain ⟨bits1, sibs1, hloop⟩ := records_loop_ok platform
    input.super_root_siblings input.super_root_directions input.pair.selected_second
    input.pair.membership other
    (Array.repeat 24#usize 0#u32) (Array.repeat 24#usize (Array.repeat 8#usize 0#u32))
  obtain ⟨empty, hempty, _⟩ := pair_empty_roots_ok platform
  have hmap0 : ∃ o, core.option.Option.map
      records.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328
      recipient () = ok o := by
    cases recipient with
    | none => exact ⟨none, rfl⟩
    | some r =>
      refine ⟨some r.owner_key, ?_⟩
      simp [core.option.Option.map,
        records.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328,
        records.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328.call_once,
        raw_ok]
  have hmap1 : ∃ o, core.option.Option.map
      records.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328
      recipient () = ok o := by
    cases recipient with
    | none => exact ⟨none, rfl⟩
    | some r =>
      refine ⟨some r.salt, ?_⟩
      simp [core.option.Option.map,
        records.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328,
        records.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328.call_once,
        raw_ok]
  obtain ⟨o0, ho0⟩ := hmap0
  obtain ⟨o1, ho1⟩ := hmap1
  have hf_spec := core.array.from_fn.spec_getElem! 20#usize
    records.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328
    (inv := fun _ st => st = snapshot) (post := fun _ _ => True) snapshot rfl (by
      intro i st hi hst
      subst st; rw [h20] at hi
      dsimp only [records.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328,
        records.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut]
      rw [I2.idx_ok29 snapshot.frontier i (by rw [h20]; exact hi), bind_ok, raw_ok, bind_ok]
      simp only [WP.spec_ok]; exact ⟨trivial, rfl⟩)
  obtain ⟨a9, ha9, _⟩ := I2.spec_to_ok29 hf_spec
  have he_spec := core.array.from_fn.spec_getElem! 20#usize
    records.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328
    (inv := fun _ st => st = empty) (post := fun _ _ => True) empty rfl (by
      intro i st hi hst
      subst st; rw [h20] at hi
      dsimp only [records.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328,
        records.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut]
      rw [I2.idx_ok29 empty i (by rw [h21]; omega), bind_ok, raw_ok, bind_ok]
      simp only [WP.spec_ok]; exact ⟨trivial, rfl⟩)
  obtain ⟨a10, ha10, _⟩ := I2.spec_to_ok29 he_spec
  unfold CopyRecords.new records
  have hother : (if input.pair.selected_second then ok input.pair.pair_leaf.first_commitment
      else ok input.pair.pair_leaf.second_commitment) = ok other := by
    dsimp only [other]
    cases input.pair.selected_second <;> rfl
  simp [hother, hloop, hempty, raw_ok, ho0, ho1, lift, ha9, ha10]

/-- Explicit inner well-formedness for `compile_forest_from_copies` (Steps 7–16):
copy-record cryptographic bindings, snapshot tree invariants, and canonical Poseidon2 block inputs. -/
structure ForestInnerWF
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (recipient : Option payment_relation.PoolV1OutputNoteWitnessV1)
    (change : payment_relation.PoolV1OutputNoteWitnessV1)
    (pub : ForestPublic) (lane_anchor : Digest)
    (snapshot : pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (records : CopyRecords) (empty : Array Digest 21#usize) : Prop where
  -- Step 7: selected commitment in pair leaf equals computed input note commitment
  input_leaf_eq :
    CopyRecords.input_leaf records =
      ok (if input.pair.selected_second then input.pair.pair_leaf.second_commitment
          else input.pair.pair_leaf.first_commitment)
  -- Step 8: copy-record pair leaf digest equals `pair_leaf.leaf_digest`
  leaf_wf : PairLeafWF input.pair.pair_leaf
  path1_eq : ∀ ld, pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest input.pair.pair_leaf = ok (.Ok ld) →
    CopyRecords.path_digest records 1#usize = ok ld
  -- Step 9: copy-record 20-level Merkle root equals `lane_anchor`
  path21_eq : CopyRecords.path_digest records 21#usize = ok lane_anchor
  -- Step 10: copy-record nullifier equals `pub.nullifier` and `pool_v1_nullifier`
  nullifier_copy_eq : CopyRecords.nullifier records = ok pub.nullifier
  nullifier_fn_eq : format.pool_v1_nullifier input.pair.nullifier_key input.pair.salt = ok pub.nullifier
  -- Step 11: copy-record output commitment(s) match public statement
  change_copy_eq : CopyRecords.change records = ok pub.change_commitment
  change_canon : Compile.DigestTail pub.change_commitment 0
  recipient_copy_eq : ∀ expected, pub.recipient_commitment = some expected →
    CopyRecords.recipient records = ok expected ∧
    Compile.DigestTail expected 0 ∧
    pub.change_commitment[7]! ≠ aspis_core.field.M31.ZERO
  -- Step 13: canonical non-full snapshot tree & matching output pair / append root
  output_pair_ok : ∃ op, CopyRecords.output_pair records = ok op ∧ Compile.DigestTail op 0
  snap_seq_eq : snapshot.sequence = snapshot.next_pair_index
  snap_not_full : snapshot.next_pair_index.val < 1048576
  snap_frontier_canon : Compile.DigestsTail snapshot.frontier 0
  snap_frontier_empty : ∀ l : Nat, l < 20 → (snapshot.next_pair_index.val / 2 ^ l) % 2 = 0 →
    snapshot.frontier[l]! = empty[l]!
  snap_root0 : snapshot.next_pair_index = 0#u64 → snapshot.current_root = empty[20]!
  snap_root_nz : snapshot.next_pair_index ≠ 0#u64 →
    incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root
      { next_leaf_index := snapshot.next_pair_index, root := snapshot.current_root, frontier := snapshot.frontier }
      empty = ok (.Ok snapshot.current_root)
  append_root_eq : ∀ op next receipt,
    CopyRecords.output_pair records = ok op →
    incremental_merkle.append_one_core_v1 snapshot.next_pair_index snapshot.frontier op empty =
      ok (.Ok (next, receipt)) →
    CopyRecords.append_root records = ok next.root
  -- Step 14: canonical super-root siblings & matching 24-level super-root anchor
  super_root_canon : Compile.DigestsTail input.super_root_siblings 0
  path24_eq : CopyRecords.path_digest records 24#usize = ok pub.anchor
  -- Steps 15–16: `parts` succeeds with 57 canonical-input Poseidon2 blocks
  parts_ok : ∃ pt, parts records.w records.p = ok pt ∧ pt.blocks.val.length = 57 ∧
    (∀ b : Usize, b.val < 57 → rust_writer_chain records.w records.p b = ok (pt.blocks.val[b.val]!)) ∧
    (∀ b : Nat, b < 57 →
      (∀ j < 16, ((pt.blocks.val[b]!)[j]!).val < I2.pM25) ∧
      (∀ j < 8, ((pt.blocks.val[b]!)[192 + j]!).val < I2.pM25))

private theorem partialEqShared_m31_ne_self (a : Digest) :
    core.cmp.impls.PartialEqShared.ne
      (Array.Insts.CoreCmpPartialEqArray 8#usize aspis_core.field.M31.Insts.CoreCmpPartialEqM31)
      a a = ok false := by
  unfold core.cmp.impls.PartialEqShared.ne
  exact m31_array_ne_self a

private theorem value_aux_row_start_eq (platform : I1.PlatformWord64) :
    pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 = ok 1008#usize := by
  unfold pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1
  have h63 : (63#usize).val = 63 := rfl
  have h16 : (16#usize).val = 16 := rfl
  have h1008 : (1008#usize).val = 1008 := rfl
  have hmax : (63#usize).val * (16#usize).val ≤ UScalar.max UScalarTy.Usize := by
    simp only [UScalar.max, UScalarTy.numBits, platform, h63, h16]; omega
  obtain ⟨q, hq, hqv⟩ := I2.spec_to_ok29 (UScalar.mul_spec (x := 63#usize) (y := 16#usize) hmax)
  have hqe : q = 1008#usize := by
    apply UScalar.eq_of_val_eq
    rw [hqv, h63, h16, h1008]
  rw [hq, hqe]

private theorem wpb_wrap_add_val (platform : I1.PlatformWord64) (x y : Usize)
    (h : x.val + y.val < 2 ^ 64) :
    (Std.Usize.wrapping_add x y).val = x.val + y.val := by
  change (x.bv + y.bv).toNat = x.val + y.val
  rw [BitVec.toNat_add, UScalar.bv_toNat, UScalar.bv_toNat, platform, Nat.mod_eq_of_lt h]

private theorem wpb_wrap_sub_val (x y : Usize) (h : y.val ≤ x.val) :
    (Std.Usize.wrapping_sub x y).val = x.val - y.val := by
  change (x.bv - y.bv).toNat = x.val - y.val
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, UScalar.bv_toNat, UScalar.bv_toNat]; exact h),
    UScalar.bv_toNat, UScalar.bv_toNat]

private theorem partial_bit_cell_ok (platform : I1.PlatformWord64) (bit : Usize) (hb : bit.val < 30) :
    ∃ r c : Usize,
      fee_conservation.partial_bit_cell 1008#usize bit = ok (r, c) ∧
      r.val < 1024 ∧ c.val < 16 := by
  have h1008 : (1008#usize).val = 1008 := rfl
  have h2 : (2#usize).val = 2 := rfl
  have h3 : (3#usize).val = 3 := rfl
  have h6 : (6#usize).val = 6 := rfl
  have h7 : (7#usize).val = 7 := rfl
  have h10 : (10#usize).val = 10 := rfl
  have h24 : (24#usize).val = 24 := rfl
  unfold fee_conservation.partial_bit_cell
  by_cases hlt10 : bit < 10#usize
  · have hbv : bit.val < 10 := by rw [← h10]; exact (UScalar.lt_equiv _ _).mp hlt10
    simp only [hlt10, ↓reduceIte, lift, bind_ok]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · rw [wpb_wrap_add_val platform _ _ (by rw [h1008, h6]; omega), h1008, h6]; omega
    · rw [wpb_wrap_add_val platform _ _ (by rw [h3]; omega), h3]; omega
  · have hge10 : 10 ≤ bit.val := by
      have : ¬ (bit.val < (10#usize).val) := fun h => hlt10 ((UScalar.lt_equiv _ _).mpr h)
      rw [h10] at this; omega
    simp only [hlt10, ↓reduceIte]
    by_cases hlt24 : bit < 24#usize
    · have hbv : bit.val < 24 := by rw [← h24]; exact (UScalar.lt_equiv _ _).mp hlt24
      simp only [hlt24, ↓reduceIte, lift, bind_ok]
      refine ⟨_, _, rfl, ?_, ?_⟩
      · rw [wpb_wrap_add_val platform _ _ (by rw [h1008, h7]; omega), h1008, h7]; omega
      · have hi1 : (Usize.wrapping_add 2#usize bit).val = 2 + bit.val := by
          rw [wpb_wrap_add_val platform _ _ (by rw [h2]; omega), h2]
        rw [wpb_wrap_sub_val _ _ (by rw [hi1, h10]; omega), hi1, h10]; omega
    · have hge24 : 24 ≤ bit.val := by
        have : ¬ (bit.val < (24#usize).val) := fun h => hlt24 ((UScalar.lt_equiv _ _).mpr h)
        rw [h24] at this; omega
      simp only [hlt24, ↓reduceIte, lift, bind_ok]
      refine ⟨_, _, rfl, ?_, ?_⟩
      · rw [wpb_wrap_add_val platform _ _ (by rw [h1008, h10]; omega), h1008, h10]; omega
      · have hi1 : (Usize.wrapping_add 10#usize bit).val = 10 + bit.val := by
          rw [wpb_wrap_add_val platform _ _ (by rw [h10]; omega), h10]
        rw [wpb_wrap_sub_val _ _ (by rw [hi1, h24]; omega), hi1, h24]; omega

private theorem write_partial_bit_ok (platform : I1.PlatformWord64)
    (columns : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize)
    (hlen : ∀ c : Nat, c < 16 → (columns[c]!).val.length = 1024)
    (bit : Usize) (hb : bit.val < 30) (amt : U32) :
    ∃ columns', fee_conservation.write_partial_bit columns 1008#usize bit amt = ok columns' ∧
      ∀ c : Nat, c < 16 → (columns'[c]!).val.length = 1024 := by
  obtain ⟨r, c, hcell, hr, hc⟩ := partial_bit_cell_ok platform bit hb
  have h16 : (16#usize).val = 16 := rfl
  have hc' : c.val < columns.val.length := by rw [columns.property, h16]; exact hc
  obtain ⟨⟨v, back⟩, hcm, hv_eq, hback⟩ :=
    I2.spec_to_ok29 (Array.index_mut_usize_spec columns c hc')
  have hv_get : columns.val[c.val]'hc' = columns[c.val]! := by
    rw [Array.getElem!_Nat_eq]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hc']
  have hv_len : v.val.length = 1024 := by rw [hv_eq, hv_get]; exact hlen c.val hc
  obtain ⟨⟨_, vback⟩, hrm, _, hvback⟩ :=
    I2.spec_to_ok29 (alloc.vec.Vec.index_mut_usize_spec v r (by change r.val < v.val.length; omega))
  unfold fee_conservation.write_partial_bit
  refine ⟨back (vback ((U32.wrapping_shr amt (UScalar.cast .U32 bit)) &&& 1#u32)), ?_, fun k hk => ?_⟩
  · simp [hcell, lift, hcm, alloc.vec.Vec.index_mut_slice_index, hrm]
  · rw [hback]
    have hvl : (vback ((U32.wrapping_shr amt (UScalar.cast .U32 bit)) &&& 1#u32)).val.length = 1024 := by
      rw [hvback]; simp [hv_len]
    by_cases hkc : k = c.val
    · subst hkc
      have hget : (columns.set c (vback ((U32.wrapping_shr amt (UScalar.cast .U32 bit)) &&& 1#u32)))[c.val]! =
          vback ((U32.wrapping_shr amt (UScalar.cast .U32 bit)) &&& 1#u32) := by
        rw [Array.getElem!_Nat_eq]
        simp [Array.set, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hc']
      rw [hget]; exact hvl
    · have hk' : k < columns.val.length := by rw [columns.property, h16]; exact hk
      have hget : (columns.set c (vback ((U32.wrapping_shr amt (UScalar.cast .U32 bit)) &&& 1#u32)))[k]! =
          columns[k]! := by
        rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq]
        simp [Array.set, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hkc)]
      rw [hget]; exact hlen k hk

private theorem write_partial_bits_loop_ok (platform : I1.PlatformWord64) (amt : U32)
    (columns : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize)
    (hlen : ∀ c : Nat, c < 16 → (columns[c]!).val.length = 1024) :
    ∃ out, fee_conservation.write_partial_bits_loop
      { start := 0#usize, «end» := 30#usize } columns 1008#usize amt = ok out := by
  have h30 : (30#usize).val = 30 := rfl
  unfold fee_conservation.write_partial_bits_loop
  obtain ⟨out, hout, _⟩ := I2.loop_ok_inv30
    (fun st : (core.ops.range.Range Usize) × (Array (alloc.vec.Vec aspis_core.field.M31) 16#usize) =>
      fee_conservation.write_partial_bits_loop.body 1008#usize amt st.1 st.2)
    (fun st => 30 - st.1.start.val)
    (fun st => st.1.«end» = 30#usize ∧ st.1.start.val ≤ 30 ∧
      ∀ c : Nat, c < 16 → (st.2[c]!).val.length = 1024)
    (fun _ => True)
    ({ start := 0#usize, «end» := 30#usize }, columns) ⟨rfl, by simp, hlen⟩ (by
      rintro ⟨iter, cols⟩ ⟨hend, hle, hclen⟩
      dsimp only at hend hle hclen
      unfold fee_conservation.write_partial_bits_loop.body
      by_cases hlt_nat : iter.start.val < 30
      · have hlt_v : iter.start.val < iter.«end».val := by rw [hend, h30]; exact hlt_nat
        have hmax : iter.start.val < UScalar.max .Usize := by
          simp only [UScalar.max, UScalarTy.numBits, platform]; omega
        have hnext : ∃ iter1 : core.ops.range.Range Usize,
            core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
              ok (some iter.start, iter1) ∧
            iter1.«end» = 30#usize ∧ iter1.start.val = iter.start.val + 1 := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdUsize.lt, core.clone.impls.CloneUsize.clone,
            hlt_v, hmax]
          exact hend
        obtain ⟨iter1, hnext_eq, hend1, hstart1⟩ := hnext
        obtain ⟨cols1, hw1, hclen1⟩ := write_partial_bit_ok platform cols hclen iter.start hlt_nat amt
        refine ⟨.cont (iter1, cols1), ?_, ⟨hend1, by rw [hstart1]; omega, hclen1⟩, by dsimp only; rw [hstart1]; omega⟩
        simp [hnext_eq, hw1]
      · have hnotlt : ¬ (iter.start.val < iter.«end».val) := by rw [hend, h30]; exact hlt_nat
        have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
            ok (none, iter) := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
            core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt,
            core.clone.impls.CloneUsize.clone, hnotlt]
        refine ⟨.done cols, ?_, trivial⟩
        simp [hnext])
  exact ⟨out, hout⟩

private theorem write_partial_bits_ok (platform : I1.PlatformWord64)
    (columns : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize)
    (hlen : ∀ c : Nat, c < 16 → (columns[c]!).val.length = 1024) :
    ∃ out, fee_conservation.write_partial_bits columns 1008#usize = ok out := by
  have h16 : (16#usize).val = 16 := rfl
  have h2 : (2#usize).val = 2 := rfl
  have h1008 : (1008#usize).val = 1008 := rfl
  have h6 : (6#usize).val = 6 := rfl
  have h2lt : (2#usize).val < columns.val.length := by rw [columns.property, h16, h2]; omega
  obtain ⟨v, hv, hv_eq⟩ := I2.spec_to_ok29 (Array.index_usize_spec columns 2#usize h2lt)
  have hi : (Usize.wrapping_add 1008#usize 6#usize).val = 1014 := by
    rw [wpb_wrap_add_val platform _ _ (by rw [h1008, h6]; omega), h1008, h6]
  have hv_get : columns.val[(2#usize).val]'h2lt = columns[2]! := by
    rw [Array.getElem!_Nat_eq]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2lt, h2]
  have hv_len : v.val.length = 1024 := by rw [hv_eq, hv_get]; exact hlen 2 (by omega)
  obtain ⟨m, hm, _⟩ := I2.spec_to_ok29
    (alloc.vec.Vec.index_usize_spec v (Usize.wrapping_add 1008#usize 6#usize)
      (by change (Usize.wrapping_add 1008#usize 6#usize).val < v.val.length; rw [hi, hv_len]; omega))
  unfold fee_conservation.write_partial_bits
  rw [hv, bind_ok]
  simp only [lift, bind_ok]
  rw [alloc.vec.Vec.index_slice_index, hm, bind_ok]
  exact write_partial_bits_loop_ok platform m columns hlen

/-- Steps 6–17 combined for withdrawal (`pub.recipient_commitment = none`). -/
theorem compile_forest_from_copies_withdrawal_ok
    (platform : I1.PlatformWord64) (rc : StdRangeContainsUsize) (optBr : StdOptionTryBranchUnit)
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (change : payment_relation.PoolV1OutputNoteWitnessV1)
    (pub : ForestPublic) (lane_anchor : Digest)
    (snapshot : pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (hrec_none : pub.recipient_commitment = none)
    (hinner : ∀ records empty,
      CopyRecords.new input out_value none change snapshot pub.asset = ok records →
      pair_trace.pair_empty_roots = ok empty →
      ForestInnerWF input out_value none change pub lane_anchor snapshot records empty) :
    ∃ compiled,
      compile_forest_from_copies input out_value none change pub lane_anchor snapshot =
        ok (.Ok compiled) := by
  obtain ⟨records, hrecords⟩ :=
    copy_records_new_ok platform input out_value none change snapshot pub.asset
  obtain ⟨empty, hempty, hempty_canon⟩ := pair_empty_roots_ok platform
  have wf := hinner records empty hrecords hempty
  have hsel : pair_tree_profile.PoolV1PairLeafWitnessV1.selected_commitment
      input.pair.pair_leaf input.pair.selected_second =
      ok (if input.pair.selected_second then input.pair.pair_leaf.second_commitment
          else input.pair.pair_leaf.first_commitment) := by
    unfold pair_tree_profile.PoolV1PairLeafWitnessV1.selected_commitment
    cases input.pair.selected_second <;> rfl
  obtain ⟨ld, hld, _⟩ := pair_leaf_digest_ok platform input.pair.pair_leaf wf.leaf_wf
  obtain ⟨w_single, hsingle⟩ := single_output_ok platform pub.change_commitment wf.change_canon
  obtain ⟨op, hop, hop_canon⟩ := wf.output_pair_ok
  obtain ⟨after, hafter⟩ := late_append_ok platform records snapshot op empty hempty hempty_canon
    wf.snap_seq_eq wf.snap_not_full wf.snap_frontier_canon hop_canon
    wf.snap_frontier_empty wf.snap_root0 wf.snap_root_nz
    (fun next receipt happ => wf.append_root_eq op next receipt hop happ)
  have hloop0 := super_root_canon_loop0_ok platform input.super_root_siblings wf.super_root_canon
  obtain ⟨pt, hparts, hblk_len, hchain, hcanon_blk⟩ := wf.parts_ok
  obtain ⟨banks, hbanks, hbanks_len, hbanks_mlen, hbanks_cells⟩ :=
    copy_records_banks_ok_full platform rc records pt hparts hblk_len
  have hposeidon := validate_forest_poseidon_rows_ok platform rc optBr records.w records.p pt banks
    hchain hcanon_blk hbanks_len hbanks_cells
  obtain ⟨pdirs, hpdirs⟩ := directions_loop1_ok platform input.super_root_directions
    input.pair.selected_second input.pair.membership (Array.repeat 24#usize aspis_core.field.M31.ZERO)
  have haux := value_aux_row_start_eq platform
  obtain ⟨stable', hstable'⟩ := write_partial_bits_ok platform banks.stable (fun c hc => (hbanks_len c hc).1)
  obtain ⟨merged', hmerged'⟩ := write_partial_bits_ok platform banks.merged hbanks_mlen
  obtain ⟨vb0, hvb0⟩ := value_bits_ok platform input.pair.value
  obtain ⟨vb1, hvb1⟩ := value_bits_ok platform out_value
  obtain ⟨vb2, hvb2⟩ := value_bits_ok platform change.value
  have hmap_leaf : ∀ {α : Type} (v : α),
      core.result.Result.map_err
        P.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairLeafErrorV1PoolV1PairTraceErrorV1
        (core.result.Result.Ok v)
        (pair_trace.PoolV1PairTraceErrorV1.PairLeaf.constructor) = ok (.Ok v) := fun _ => rfl
  unfold compile_forest_from_copies
  simp only [hrecords, bind_ok, hsel, wf.input_leaf_eq, partialEqShared_m31_ne_self,
    Bool.false_eq_true, ↓reduceIte, wf.path1_eq ld hld, hld, hmap_leaf,
    core.result.Result.Insts.CoreOpsTry.branch, m31_array_ne_self,
    wf.path21_eq, wf.nullifier_copy_eq, wf.nullifier_fn_eq, wf.change_copy_eq,
    hrec_none, hsingle, hop, hafter, hloop0, wf.path24_eq, hbanks, hposeidon,
    hpdirs, haux, hstable', hmerged', hvb0, hvb1, hvb2]
  exact ⟨_, rfl⟩

/-- Steps 6–17 combined for private transfer (`pub.recipient_commitment = some expected`). -/
theorem compile_forest_from_copies_transfer_ok
    (platform : I1.PlatformWord64) (rc : StdRangeContainsUsize) (optBr : StdOptionTryBranchUnit)
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (recipient : payment_relation.PoolV1OutputNoteWitnessV1)
    (change : payment_relation.PoolV1OutputNoteWitnessV1)
    (pub : ForestPublic) (lane_anchor : Digest)
    (snapshot : pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (expected : Digest) (hrec_some : pub.recipient_commitment = some expected)
    (hinner : ∀ records empty,
      CopyRecords.new input out_value (some recipient) change snapshot pub.asset = ok records →
      pair_trace.pair_empty_roots = ok empty →
      ForestInnerWF input out_value (some recipient) change pub lane_anchor snapshot records empty) :
    ∃ compiled,
      compile_forest_from_copies input out_value (some recipient) change pub lane_anchor snapshot =
        ok (.Ok compiled) := by
  obtain ⟨records, hrecords⟩ :=
    copy_records_new_ok platform input out_value (some recipient) change snapshot pub.asset
  obtain ⟨empty, hempty, hempty_canon⟩ := pair_empty_roots_ok platform
  have wf := hinner records empty hrecords hempty
  have hsel : pair_tree_profile.PoolV1PairLeafWitnessV1.selected_commitment
      input.pair.pair_leaf input.pair.selected_second =
      ok (if input.pair.selected_second then input.pair.pair_leaf.second_commitment
          else input.pair.pair_leaf.first_commitment) := by
    unfold pair_tree_profile.PoolV1PairLeafWitnessV1.selected_commitment
    cases input.pair.selected_second <;> rfl
  obtain ⟨ld, hld, _⟩ := pair_leaf_digest_ok platform input.pair.pair_leaf wf.leaf_wf
  obtain ⟨hrec_copy, hexp_canon, hsent_nz⟩ := wf.recipient_copy_eq expected hrec_some
  obtain ⟨w_two, htwo⟩ := two_outputs_ok platform expected pub.change_commitment
    hexp_canon wf.change_canon hsent_nz
  obtain ⟨op, hop, hop_canon⟩ := wf.output_pair_ok
  obtain ⟨after, hafter⟩ := late_append_ok platform records snapshot op empty hempty hempty_canon
    wf.snap_seq_eq wf.snap_not_full wf.snap_frontier_canon hop_canon
    wf.snap_frontier_empty wf.snap_root0 wf.snap_root_nz
    (fun next receipt happ => wf.append_root_eq op next receipt hop happ)
  have hloop2 := super_root_canon_loop2_ok platform input.super_root_siblings wf.super_root_canon
  obtain ⟨pt, hparts, hblk_len, hchain, hcanon_blk⟩ := wf.parts_ok
  obtain ⟨banks, hbanks, hbanks_len, hbanks_mlen, hbanks_cells⟩ :=
    copy_records_banks_ok_full platform rc records pt hparts hblk_len
  have hposeidon := validate_forest_poseidon_rows_ok platform rc optBr records.w records.p pt banks
    hchain hcanon_blk hbanks_len hbanks_cells
  obtain ⟨pdirs, hpdirs⟩ := directions_loop3_ok platform input.super_root_directions
    input.pair.selected_second input.pair.membership (Array.repeat 24#usize aspis_core.field.M31.ZERO)
  have haux := value_aux_row_start_eq platform
  obtain ⟨stable', hstable'⟩ := write_partial_bits_ok platform banks.stable (fun c hc => (hbanks_len c hc).1)
  obtain ⟨merged', hmerged'⟩ := write_partial_bits_ok platform banks.merged hbanks_mlen
  obtain ⟨vb0, hvb0⟩ := value_bits_ok platform input.pair.value
  obtain ⟨vb1, hvb1⟩ := value_bits_ok platform out_value
  obtain ⟨vb2, hvb2⟩ := value_bits_ok platform change.value
  have hmap_leaf : ∀ {α : Type} (v : α),
      core.result.Result.map_err
        P.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairLeafErrorV1PoolV1PairTraceErrorV1
        (core.result.Result.Ok v)
        (pair_trace.PoolV1PairTraceErrorV1.PairLeaf.constructor) = ok (.Ok v) := fun _ => rfl
  unfold compile_forest_from_copies
  simp only [hrecords, bind_ok, hsel, wf.input_leaf_eq, partialEqShared_m31_ne_self,
    Bool.false_eq_true, ↓reduceIte, wf.path1_eq ld hld, hld, hmap_leaf,
    core.result.Result.Insts.CoreOpsTry.branch, m31_array_ne_self,
    wf.path21_eq, wf.nullifier_copy_eq, wf.nullifier_fn_eq, wf.change_copy_eq,
    hrec_some, hrec_copy, htwo, hop, hafter, hloop2, wf.path24_eq, hbanks, hposeidon,
    hpdirs, haux, hstable', hmerged', hvb0, hvb1, hvb2]
  exact ⟨_, rfl⟩

/-- End-to-end non-vacuity for private transfers: under outer + inner WF,
`I3.CompileReturn32 (.PrivateTransfer p) compiled` is inhabited. -/
theorem transfer_compile_returns_of_WF
    (platform : I1.PlatformWord64) (std : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22)
    (iterRows : StdSliceIterRows) (rc : StdRangeContainsUsize) (optBr : StdOptionTryBranchUnit)
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1) (ctx : Context) (s : Snapshot)
    (wf_outer : TransferOuterWF p w ctx s)
    (wf_inner : ∀ lane_anchor records empty,
      Compile.DigestTail lane_anchor 0 →
      CopyRecords.new w.input w.recipient.value (some w.recipient) w.change s p.asset_id = ok records →
      pair_trace.pair_empty_roots = ok empty →
      ForestInnerWF w.input w.recipient.value (some w.recipient) w.change
        (transferForestPublic p) lane_anchor s records empty) :
    ∃ compiled, I3.CompileReturn32 (.PrivateTransfer p) compiled := by
  obtain ⟨lane_anchor, hlane_canon, houter_eq⟩ :=
    transfer_outer_eq_forest platform std andT iterRows p w ctx s wf_outer
  obtain ⟨compiled, hforest⟩ :=
    compile_forest_from_copies_transfer_ok platform rc optBr
      w.input w.recipient.value w.recipient w.change (transferForestPublic p) lane_anchor s
      p.recipient_commitment rfl
      (fun records empty hrec hemp => wf_inner lane_anchor records empty hlane_canon hrec hemp)
  exact ⟨compiled, w, ctx, s, houter_eq.trans hforest⟩

/-- End-to-end non-vacuity for withdrawals: under outer + inner WF,
`I3.CompileReturn32 (.Withdrawal p) compiled` is inhabited. -/
theorem withdrawal_compile_returns_of_WF
    (platform : I1.PlatformWord64) (std : I1.StdOptionEqU32) (andW : I1.StdFeeAndThenWithdrawal22)
    (iterRows : StdSliceIterRows) (rc : StdRangeContainsUsize) (optBr : StdOptionTryBranchUnit)
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1) (ctx : Context) (s : Snapshot)
    (wf_outer : WithdrawalOuterWF p w ctx s)
    (wf_inner : ∀ lane_anchor records empty,
      Compile.DigestTail lane_anchor 0 →
      CopyRecords.new w.input p.amount none w.change s p.asset_id = ok records →
      pair_trace.pair_empty_roots = ok empty →
      ForestInnerWF w.input p.amount none w.change
        (withdrawalForestPublic p) lane_anchor s records empty) :
    ∃ compiled, I3.CompileReturn32 (.Withdrawal p) compiled := by
  obtain ⟨lane_anchor, hlane_canon, houter_eq⟩ :=
    withdrawal_outer_eq_forest platform std andW iterRows p w ctx s wf_outer
  obtain ⟨compiled, hforest⟩ :=
    compile_forest_from_copies_withdrawal_ok platform rc optBr
      w.input p.amount w.change (withdrawalForestPublic p) lane_anchor s rfl
      (fun records empty hrec hemp => wf_inner lane_anchor records empty hlane_canon hrec hemp)
  exact ⟨compiled, w, ctx, s, houter_eq.trans hforest⟩

#print axioms raw_ok
#print axioms copy_records_new_ok
#print axioms compile_forest_from_copies_withdrawal_ok
#print axioms compile_forest_from_copies_transfer_ok
#print axioms transfer_compile_returns_of_WF
#print axioms withdrawal_compile_returns_of_WF
end PTOP.R2L.Inhab
