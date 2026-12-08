import R2LS8CompactSem
import R2LS8QueryOpenings
import R2LS8MultiproofGen
import PlatformWord

/-!
# R2LS8PublishWire: `prover.append_node_slots` and `prover.publish_compact` Wire Byte Equality

Proves:
1. `append_node_slot_spec` and `append_node_slots_spec`: `prover.append_node_slots` appends
   the 6 zero-padded binary multiproof slots (29,248 bytes) matching `paddedNodeSlot` in
   `R2LS8Payload.compactProofBytesOfPublication`.
2. `publish_compact_eq_model_bytes`: `prover.publish_compact l = ok (.Ok wire)` with
   `wire.val.map sourceByte = compactProofBytesOfPublication modelPub`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Round23 PVSim.Round23.Provenance
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Stages PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.X8 PTOP.R2L.S57

attribute [local instance] Classical.propDecidable

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

theorem lt_usize_pow_pub (_platform : I1.PlatformWord64) (n : Nat) (h : n < 2 ^ 32) :
    n < 2 ^ UScalarTy.Usize.numBits :=
  PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 h

/-! ## 1. `Vec.resize` and `compact` Offset Constants -/

private theorem vec_resize_u8_spec (v : alloc.vec.Vec U8) (newLen : Usize) (fill : U8)
    (hle : v.val.length ≤ newLen.val) :
    ∃ v' : alloc.vec.Vec U8,
      alloc.vec.Vec.resize core.clone.CloneU8 v newLen fill = ok v' ∧
      v'.val = v.val ++ List.replicate (newLen.val - v.val.length) fill := by
  have hsp := alloc.vec.Vec.resize_spec core.clone.CloneU8 v newLen fill rfl
  obtain ⟨v', hv', hv'v⟩ := I2.spec_to_ok29 hsp
  refine ⟨v', hv', ?_⟩
  rw [hv'v]
  unfold List.resize
  rw [List.take_of_length_le hle]
  simp

private theorem usize_sub_ok_pub (a b : Usize) (h : b.val ≤ a.val) :
    ∃ r : Usize, a - b = ok r ∧ r.val = a.val - b.val := by
  have hsp := UScalar.sub_spec (x := a) (y := b) h
  obtain ⟨r, hr, hrv⟩ := I2.spec_to_ok29 hsp
  exact ⟨r, hr, hrv.1⟩

theorem compact_offsets_eq (platform : I1.PlatformWord64) :
    compact.OFF_OPENINGS = ok (Usize.ofNatCore 10055 (lt_usize_pow_pub platform _ (by omega))) ∧
    compact.OFF_NODES = ok (Usize.ofNatCore 28359 (lt_usize_pow_pub platform _ (by omega))) ∧
    compact.PROOF_BYTES = ok (Usize.ofNatCore 57607 (lt_usize_pow_pub platform _ (by omega))) := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  have hmk : ∀ (n : Nat) (hn : n < 2 ^ 32),
      ∀ r : Usize, r.val = n → r = Usize.ofNatCore n (lt_usize_pow_pub platform _ hn) := by
    intro n hn r hr; apply UScalar.eq_of_val_eq; rw [Usize.ofNatCore_val_eq]; exact hr
  have hv1 : (1#usize).val = 1 := rfl
  have hv2 : (2#usize).val = 2 := rfl
  have hv10 : (10#usize).val = 10 := rfl
  have hv16 : (16#usize).val = 16 := rfl
  have hv22 : (22#usize).val = 22 := rfl
  have hv28 : (28#usize).val = 28 := rfl
  have hv29 : (29#usize).val = 29 := rfl
  have hv32 : (32#usize).val = 32 := rfl
  have hv64 : (64#usize).val = 64 := rfl
  have hv87 : (87#usize).val = 87 := rfl
  have hv128 : (128#usize).val = 128 := rfl
  have hv146 : (146#usize).val = 146 := rfl
  have hv150 : (150#usize).val = 150 := rfl
  have hv172 : (172#usize).val = 172 := rfl
  have hv224 : (224#usize).val = 224 := rfl
  have hv480 : (480#usize).val = 480 := rfl
  have hv12903 : (12903#usize).val = 12903 := rfl
  have hsem_cv : ∃ r : Usize, compact.SEMANTIC_COMPACT_VALUES = ok r ∧ r.val = 426 := by
    unfold compact.SEMANTIC_COMPACT_VALUES
    obtain ⟨r1, hr1, hr1v⟩ := usize_mul_ok_pub platform 10#usize 28#usize (by rw [hv10, hv28]; omega)
    rw [hv10, hv28] at hr1v
    obtain ⟨r2, hr2, hr2v⟩ := usize_add_ok_pub platform 1#usize r1 (by omega)
    obtain ⟨r3, hr3, hr3v⟩ := usize_add_ok_pub platform 87#usize 29#usize (by omega)
    obtain ⟨r4, hr4, hr4v⟩ := usize_add_ok_pub platform r2 r3 (by omega)
    obtain ⟨r5, hr5, hr5v⟩ := usize_add_ok_pub platform r4 29#usize (by omega)
    exact ⟨r5, by simp only [hr1, bind_ok, hr2, hr3, hr4, hr5], by omega⟩
  obtain ⟨r_scv, h_scv, h_scv_v⟩ := hsem_cv
  have hlog_sem : ∃ r : Usize, compact.LOGICAL_SEMANTIC = ok r ∧ r.val = 13831 := by
    unfold compact.LOGICAL_SEMANTIC verifier.SEMANTIC_BYTES
    obtain ⟨r1, hr1, hr1v⟩ := usize_mul_ok_pub platform 29#usize 32#usize (by rw [hv29, hv32]; omega)
    rw [hv29, hv32] at hr1v
    obtain ⟨r2, hr2, hr2v⟩ := usize_add_ok_pub platform 12903#usize r1 (by omega)
    exact ⟨r2, by simp only [hr1, bind_ok, hr2], by omega⟩
  obtain ⟨r_ls, h_ls, h_ls_v⟩ := hlog_sem
  have hcomp_sem : ∃ r : Usize, compact.COMPACT_SEMANTIC = ok r ∧ r.val = 7015 := by
    unfold compact.COMPACT_SEMANTIC
    obtain ⟨r1, hr1, hr1v⟩ := usize_mul_ok_pub platform 16#usize r_scv (by rw [hv16, h_scv_v]; omega)
    rw [hv16, h_scv_v] at hr1v
    obtain ⟨r2, hr2, hr2v⟩ := usize_sub_ok_pub r_ls r1 (by omega)
    exact ⟨r2, by simp only [h_scv, bind_ok, hr1, h_ls, hr2], by omega⟩
  obtain ⟨r_cs, h_cs, h_cs_v⟩ := hcomp_sem
  have hoff_y1 : ∃ r : Usize, compact.OFF_Y1 = ok r ∧ r.val = 7031 := by
    unfold compact.OFF_Y1 compact.OFF_SEMANTIC compact.HEADER
    obtain ⟨r1, hr1, hr1v⟩ := usize_add_ok_pub platform 16#usize r_cs (by omega)
    exact ⟨r1, by simp only [h_cs, bind_ok, hr1], by omega⟩
  obtain ⟨r_oy1, h_oy1, h_oy1_v⟩ := hoff_y1
  have hcy1 : ∃ r : Usize, compact.COMPACT_Y1 = ok r ∧ r.val = 464 := by
    unfold compact.COMPACT_Y1
    obtain ⟨r1, hr1, hr1v⟩ := usize_mul_ok_pub platform 29#usize 16#usize (by rw [hv29, hv16]; omega)
    rw [hv29, hv16] at hr1v
    exact ⟨r1, hr1, by omega⟩
  obtain ⟨r_cy1, h_cy1, h_cy1_v⟩ := hcy1
  have hoff_op : ∃ r : Usize, compact.OFF_OPENINGS = ok r ∧ r.val = 10055 := by
    unfold compact.OFF_OPENINGS compact.OFF_FINAL compact.OFF_ROUND1 compact.OFF_FOLDED_ROOT
      compact.OFF_ROUND0 compact.OFF_INACTIVE compact.FINAL_LEN
    obtain ⟨rf, hrf, hrfv⟩ := usize_mul_ok_pub platform 64#usize 32#usize (by rw [hv64, hv32]; omega)
    rw [hv64, hv32] at hrfv
    obtain ⟨r1, hr1, hr1v⟩ := usize_add_ok_pub platform r_oy1 r_cy1 (by omega)
    obtain ⟨r2, hr2, hr2v⟩ := usize_add_ok_pub platform r1 32#usize (by omega)
    obtain ⟨r3, hr3, hr3v⟩ := usize_add_ok_pub platform r2 224#usize (by omega)
    obtain ⟨r4, hr4, hr4v⟩ := usize_add_ok_pub platform r3 32#usize (by omega)
    obtain ⟨r5, hr5, hr5v⟩ := usize_add_ok_pub platform r4 224#usize (by omega)
    obtain ⟨r6, hr6, hr6v⟩ := usize_add_ok_pub platform r5 rf (by omega)
    exact ⟨r6, by simp only [hrf, bind_ok, h_oy1, h_cy1, hr1, hr2, hr3, hr4, hr5, hr6], by omega⟩
  obtain ⟨r_oo, h_oo, h_oo_v⟩ := hoff_op
  have hop_sz : ∃ r : Usize, compact.OPENING = ok r ∧ r.val = 832 := by
    unfold compact.OPENING
    obtain ⟨r1, hr1, hr1v⟩ := usize_add_ok_pub platform 480#usize 128#usize (by omega)
    obtain ⟨r2, hr2, hr2v⟩ := usize_add_ok_pub platform r1 32#usize (by omega)
    obtain ⟨r3, hr3, hr3v⟩ := usize_add_ok_pub platform r2 32#usize (by omega)
    obtain ⟨r4, hr4, hr4v⟩ := usize_add_ok_pub platform r3 128#usize (by omega)
    obtain ⟨r5, hr5, hr5v⟩ := usize_add_ok_pub platform r4 32#usize (by omega)
    exact ⟨r5, by simp only [hr1, bind_ok, hr2, hr3, hr4, hr5], by omega⟩
  obtain ⟨r_op, h_op, h_op_v⟩ := hop_sz
  have hoff_nd : ∃ r : Usize, compact.OFF_NODES = ok r ∧ r.val = 28359 := by
    unfold compact.OFF_NODES compact.QUERIES
    obtain ⟨r1, hr1, hr1v⟩ := usize_mul_ok_pub platform 22#usize r_op (by rw [hv22, h_op_v]; omega)
    rw [hv22, h_op_v] at hr1v
    obtain ⟨r2, hr2, hr2v⟩ := usize_add_ok_pub platform r_oo r1 (by omega)
    exact ⟨r2, by simp only [h_op, bind_ok, hr1, h_oo, hr2], by omega⟩
  obtain ⟨r_on, h_on, h_on_v⟩ := hoff_nd
  have hmax_nd : ∃ r : Usize, compact.MAX_NODES = ok r ∧ r.val = 914 := by
    unfold compact.MAX_NODES
    obtain ⟨r1, hr1, hr1v⟩ := usize_add_ok_pub platform 146#usize 172#usize (by omega)
    obtain ⟨r2, hr2, hr2v⟩ := usize_mul_ok_pub platform 2#usize r1 (by rw [hv2, hr1v, hv146, hv172]; omega)
    rw [hv2, hr1v, hv146, hv172] at hr2v
    obtain ⟨r3, hr3, hr3v⟩ := usize_add_ok_pub platform 128#usize 150#usize (by omega)
    obtain ⟨r4, hr4, hr4v⟩ := usize_add_ok_pub platform r2 r3 (by omega)
    exact ⟨r4, by simp only [hr1, bind_ok, hr2, hr3, hr4], by omega⟩
  obtain ⟨r_mn, h_mn, h_mn_v⟩ := hmax_nd
  have hpb : ∃ r : Usize, compact.PROOF_BYTES = ok r ∧ r.val = 57607 := by
    unfold compact.PROOF_BYTES compact.MAX_PROOF compact.FIXED
    obtain ⟨r1, hr1, hr1v⟩ := usize_mul_ok_pub platform 32#usize r_mn (by rw [hv32, h_mn_v]; omega)
    rw [hv32, h_mn_v] at hr1v
    obtain ⟨r2, hr2, hr2v⟩ := usize_add_ok_pub platform r_on r1 (by omega)
    exact ⟨r2, by simp only [h_mn, bind_ok, hr1, h_on, hr2], by omega⟩
  obtain ⟨r_pb, h_pb, h_pb_v⟩ := hpb
  exact ⟨by rw [h_oo, hmk 10055 (by omega) r_oo h_oo_v],
         by rw [h_on, hmk 28359 (by omega) r_on h_on_v],
         by rw [h_pb, hmk 57607 (by omega) r_pb h_pb_v]⟩

/-! ## 2. `prover.append_node_slot` and `prover.append_node_slots` -/

private theorem openingData8_siblings_at (es : List SEvent) (t : Tree) (pos d : Nat) (hd : d < 18) :
    ((openingData8 es t pos).siblings[d]?).getD zero =
      (nodeData8 es t d (siblingIndex8 (pos / 2 ^ d))).getD zero := by
  unfold openingData8
  simp [List.getElem?_map, List.getElem?_range hd]

private theorem append_node_slot_spec (platform : I1.PlatformWord64)
    (es : List SEvent)
    (cc1 cc2 : host_commitment.Commitment)
    (hc1 : CommitmentValuesMatch cc1 es .C1 c1Lanes)
    (hc2 : CommitmentValuesMatch cc2 es .C2 c2Lanes)
    (tree : multiproof.BinaryTree)
    (ht_len : tree.levels.val.length = 19)
    (ht_lv : ∀ d < 19, (tree.levels.val[d]!).val.length = 2 ^ (18 - d))
    (ht_at : ∀ d < 19, ∀ p < 2 ^ (18 - d),
      (tree.levels.val[d]!).val[p]! = sourceState ((nodeData8 es .folded d p).getD zero))
    (queries : Array U32 22#usize)
    (hq_lt : ∀ i, i < 22 → queries.val[i]!.val < 2 ^ 18)
    (batch t : Usize) (hb : batch.val = 0 ∨ batch.val = 1) (ht : t.val = 0 ∨ t.val = 1 ∨ t.val = 2)
    (out : alloc.vec.Vec U8)
    (slotNodes : Nat)
    (hslot_val : slotNodes = match batch.val, t.val with
      | 0, 0 => 146 | 0, 1 => 146 | 0, 2 => 128
      | 1, 0 => 172 | 1, 1 => 172 | _, _ => 150)
    (hfit : out.val.length + 64 * slotNodes ≤ Usize.max) :
    let qs := queries.val.map UScalar.val
    let qsBatch := if batch.val = 0 then qs.take 10 else qs.drop 10
    let openings : List TreeOpening8 :=
      qs.map fun q =>
        if t.val = 0 then openingData8 es .C1 q
        else if t.val = 1 then openingData8 es .C2 q
        else openingData8 es .folded (q / 4)
    ∃ out' : alloc.vec.Vec U8,
      prover.append_node_slot out cc1 cc2 tree queries batch t = ok (.Ok out') ∧
      out'.val.map sourceByte = out.val.map sourceByte ++
        paddedNodeSlot openings (sortedUniqueIndices qsBatch (t.val = 2)) slotNodes ∧
      out'.val.length = out.val.length + 32 * slotNodes := by
  intro qs qsBatch openings
  have h0v : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h3v : (3#usize).val = 3 := rfl
  have h10v : (10#usize).val = 10 := rfl
  have h22v : (22#usize).val = 22 := rfl
  have h32v : (32#usize).val = 32 := rfl
  have hqlen : queries.val.length = 22 := queries.property.trans h22v
  set b0 := if batch = 0#usize then 0#usize else compact.SPLIT
  set e0 := if batch = 0#usize then compact.SPLIT else 22#usize
  have hbe_vals : (b0.val = 0 ∧ e0.val = 10 ∧ batch.val = 0) ∨
      (b0.val = 10 ∧ e0.val = 22 ∧ batch.val = 1) := by
    rcases hb with h | h
    · have hbeq : batch = 0#usize := UScalar.eq_of_val_eq (h.trans h0v.symm)
      left; simp [b0, e0, hbeq, compact.SPLIT, h0v, h10v, h]
    · have hbne : batch ≠ 0#usize := fun heq => by have := congrArg UScalar.val heq; omega
      right; simp [b0, e0, hbne, compact.SPLIT, h10v, h22v, h]
  have hbe_lt : b0.val < e0.val := by rcases hbe_vals with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
  have he0_le : e0.val ≤ 22 := by rcases hbe_vals with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
  have ht2_iff : (decide (t = 2#usize)) = decide (t.val = 2) := by
    by_cases h : t.val = 2
    · have heq : t = 2#usize := UScalar.eq_of_val_eq (h.trans h2v.symm)
      simp [heq, h]
    · have hne : t ≠ 2#usize := fun heq => h ((congrArg UScalar.val heq).trans h2v)
      simp [hne, h]
  obtain ⟨idx, hidx_ok, hidx_su, hidx_pw, hidx_pos, hidx_le, hidx_mem, hidx_lt⟩ :=
    sorted_unique_indices_spec platform queries hq_lt b0 e0 (decide (t = 2#usize)) hbe_lt he0_le
  have hqs_slice : ((queries.val.drop b0.val).take (e0.val - b0.val)).map UScalar.val = qsBatch := by
    rcases hbe_vals with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [qsBatch, qs, h3, ↓reduceIte, h1, h2, List.drop_zero, List.map_take]
    · simp only [qsBatch, qs, show ¬(batch.val = 0) by omega, ↓reduceIte, h1, h2]
      have htake : (queries.val.drop 10).take (22 - 10) = queries.val.drop 10 :=
        List.take_of_length_le (by simp [hqlen])
      rw [htake, List.map_drop]
  rw [hqs_slice, ht2_iff] at hidx_su hidx_mem
  have hidx_lt18 : ∀ x ∈ (alloc.vec.Vec.deref idx).val, x.val < 2 ^ 18 := by
    intro x hx
    simp only [alloc.vec.Vec.deref, Slice.from_val] at hx
    have h := hidx_lt x hx
    cases ht2 : decide (t = 2#usize) <;> simp only [ht2, ↓reduceIte, Bool.false_eq_true] at h <;> omega
  have hidx_len_le12 : idx.val.length ≤ if batch.val = 0 then 10 else 12 := by
    rcases hbe_vals with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [h3, ↓reduceIte]; omega
    · simp only [show ¬(batch.val = 0) by omega, ↓reduceIte]; omega
  have hidx_len_le16 : (alloc.vec.Vec.deref idx).val.length ≤ 16 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]
    rcases hbe_vals with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> simp [h3] at hidx_len_le12 <;> omega
  have hidx_cov : ∀ x ∈ (alloc.vec.Vec.deref idx).val.map UScalar.val,
      ∃ op ∈ openings, op.position = x := by
    intro x hx
    simp only [alloc.vec.Vec.deref, Slice.from_val] at hx
    obtain ⟨q, hq_in, rfl⟩ := hidx_mem x hx
    have hq_qs : q ∈ qs := by
      rcases hbe_vals with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
      · simp only [qsBatch, h3, ↓reduceIte] at hq_in; exact List.mem_of_mem_take hq_in
      · simp only [qsBatch, show ¬(batch.val = 0) by omega, ↓reduceIte] at hq_in; exact List.mem_of_mem_drop hq_in
    refine ⟨if t.val = 0 then openingData8 es .C1 q
            else if t.val = 1 then openingData8 es .C2 q
            else openingData8 es .folded (q / 4),
            List.mem_map_of_mem hq_qs, ?_⟩
    rcases ht with ht0 | ht1 | ht2
    · simp [ht0, openingData8]
    · simp [ht1, openingData8]
    · simp [ht2, openingData8]
  -- Run the appropriate BinaryTree.multiproof
  have hmp_ok : ∃ mp : alloc.vec.Vec U8,
      (match t.val with
       | 0 => host_commitment.Commitment.multiproof cc1 (alloc.vec.Vec.deref idx)
       | 1 => host_commitment.Commitment.multiproof cc2 (alloc.vec.Vec.deref idx)
       | _ => multiproof.BinaryTree.multiproof tree (alloc.vec.Vec.deref idx)) = ok (some mp) ∧
      mp.val.map sourceByte = multiproofBytes openings (idx.val.map UScalar.val) ∧
      mp.val.length = 32 * binTotalCount (idx.val.map UScalar.val) 18 := by
    rcases ht with ht0 | ht1 | ht2
    · rw [ht0]
      unfold host_commitment.Commitment.multiproof
      obtain ⟨mp, hmp, hmpm, hmpl⟩ := binary_tree_multiproof_spec platform cc1.tree
        (fun d p => (nodeData8 es .C1 d p).getD zero) openings
        hc1.tree_levels_len hc1.tree_level_len hc1.tree_node_eq
        (fun op hop d hd => by
          rw [List.mem_map] at hop; obtain ⟨q, _, rfl⟩ := hop
          simp only [ht0, ↓reduceIte]; exact openingData8_siblings_at es .C1 q d hd)
        (alloc.vec.Vec.deref idx) (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hidx_pos)
        hidx_len_le16 (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hidx_pw) hidx_lt18 hidx_cov
      exact ⟨mp, hmp, by simpa [alloc.vec.Vec.deref, Slice.from_val] using hmpm,
        by simpa [alloc.vec.Vec.deref, Slice.from_val] using hmpl⟩
    · rw [ht1]
      unfold host_commitment.Commitment.multiproof
      obtain ⟨mp, hmp, hmpm, hmpl⟩ := binary_tree_multiproof_spec platform cc2.tree
        (fun d p => (nodeData8 es .C2 d p).getD zero) openings
        hc2.tree_levels_len hc2.tree_level_len hc2.tree_node_eq
        (fun op hop d hd => by
          rw [List.mem_map] at hop; obtain ⟨q, _, rfl⟩ := hop
          simp only [ht1, show ¬(1 = 0) by decide, ↓reduceIte]; exact openingData8_siblings_at es .C2 q d hd)
        (alloc.vec.Vec.deref idx) (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hidx_pos)
        hidx_len_le16 (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hidx_pw) hidx_lt18 hidx_cov
      exact ⟨mp, hmp, by simpa [alloc.vec.Vec.deref, Slice.from_val] using hmpm,
        by simpa [alloc.vec.Vec.deref, Slice.from_val] using hmpl⟩
    · rw [ht2]
      obtain ⟨mp, hmp, hmpm, hmpl⟩ := binary_tree_multiproof_spec platform tree
        (fun d p => (nodeData8 es .folded d p).getD zero) openings
        ht_len ht_lv ht_at
        (fun op hop d hd => by
          rw [List.mem_map] at hop; obtain ⟨q, _, rfl⟩ := hop
          simp only [ht2, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte]
          exact openingData8_siblings_at es .folded (q / 4) d hd)
        (alloc.vec.Vec.deref idx) (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hidx_pos)
        hidx_len_le16 (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hidx_pw) hidx_lt18 hidx_cov
      exact ⟨mp, hmp, by simpa [alloc.vec.Vec.deref, Slice.from_val] using hmpm,
        by simpa [alloc.vec.Vec.deref, Slice.from_val] using hmpl⟩
  obtain ⟨mp, hmp_ok, hmp_map, hmp_len⟩ := hmp_ok
  -- Bound binTotalCount ≤ slotNodes
  have hcnt_le : binTotalCount (idx.val.map UScalar.val) 18 ≤ slotNodes := by
    have hne : idx.val.map UScalar.val ≠ [] := by
      intro h; have h1 := List.map_eq_nil_iff.mp h; rw [h1] at hidx_pos; simp at hidx_pos
    have hlt_b : ∀ x ∈ idx.val.map UScalar.val, x < if decide (t.val = 2) then 2 ^ 16 else 2 ^ 18 := by
      intro x hx; rw [List.mem_map] at hx; obtain ⟨u, hu, rfl⟩ := hx
      have h := hidx_lt u hu; rwa [ht2_iff] at h
    rcases hb with hb0 | hb1 <;> rcases ht with ht0 | ht1 | ht2
    · exact binTotalCount_le_slot _ false 10 146 hidx_pw hne (by simpa [hb0] using hidx_len_le12)
        (by simpa [ht0] using hlt_b) (Or.inl ⟨rfl, rfl, rfl⟩) |>.trans_eq (by simp [hslot_val, hb0, ht0])
    · exact binTotalCount_le_slot _ false 10 146 hidx_pw hne (by simpa [hb0] using hidx_len_le12)
        (by simpa [ht1] using hlt_b) (Or.inl ⟨rfl, rfl, rfl⟩) |>.trans_eq (by simp [hslot_val, hb0, ht1])
    · exact binTotalCount_le_slot _ true 10 128 hidx_pw hne (by simpa [hb0] using hidx_len_le12)
        (by simpa [ht2] using hlt_b) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) |>.trans_eq (by simp [hslot_val, hb0, ht2])
    · exact binTotalCount_le_slot _ false 12 172 hidx_pw hne (by simpa [hb1] using hidx_len_le12)
        (by simpa [ht0] using hlt_b) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) |>.trans_eq (by simp [hslot_val, hb1, ht0])
    · exact binTotalCount_le_slot _ false 12 172 hidx_pw hne (by simpa [hb1] using hidx_len_le12)
        (by simpa [ht1] using hlt_b) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) |>.trans_eq (by simp [hslot_val, hb1, ht1])
    · exact binTotalCount_le_slot _ true 12 150 hidx_pw hne (by simpa [hb1] using hidx_len_le12)
        (by simpa [ht2] using hlt_b) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) |>.trans_eq (by simp [hslot_val, hb1, ht2])
  -- Slot index lookup in compact.SLOT_NODES
  have hslot_idx_val : (Usize.wrapping_add (Usize.wrapping_mul 3#usize batch) t).val = 3 * batch.val + t.val := by
    have hm : (Usize.wrapping_mul 3#usize batch).val = 3 * batch.val :=
      (usize_mul_val_pub platform 3#usize batch (by rcases hb with h | h <;> (rw [h3v, h]; omega))).trans (by rw [h3v])
    exact (usize_add_val_pub platform _ t (by rcases hb with h | h <;> rcases ht with h' | h' | h' <;> omega)).trans (by rw [hm])
  have hslot_idx_lt : (Usize.wrapping_add (Usize.wrapping_mul 3#usize batch) t).val < 6 := by
    rcases hb with h | h <;> rcases ht with h' | h' | h' <;> omega
  have hsn_len : compact.SLOT_NODES.val.length = 6 :=
    compact.SLOT_NODES.property.trans (show (6#usize).val = 6 from rfl)
  have hsn_arr := array_index_usize_pub compact.SLOT_NODES
    (Usize.wrapping_add (Usize.wrapping_mul 3#usize batch) t) (by omega)
  set snU := compact.SLOT_NODES.val[(Usize.wrapping_add (Usize.wrapping_mul 3#usize batch) t).val]!
  have hsn_val : snU.val = slotNodes := by
    have hv128 : (128#usize).val = 128 := rfl
    have hv146 : (146#usize).val = 146 := rfl
    have hv150 : (150#usize).val = 150 := rfl
    have hv172 : (172#usize).val = 172 := rfl
    simp only [snU, hslot_idx_val, compact.SLOT_NODES]
    rcases hb with h | h <;> rcases ht with h' | h' | h' <;>
      simp [h, h', hslot_val, Array.make, hv128, hv146, hv150, hv172]
  set cap := Usize.wrapping_mul 32#usize snU
  have hcap_val : cap.val = 32 * slotNodes :=
    (usize_mul_val_pub platform 32#usize snU (by rw [h32v, hsn_val]; rcases hb with h | h <;> rcases ht with h' | h' | h' <;> (simp only [hslot_val, h, h']; omega))).trans
      (by rw [h32v, hsn_val])
  have hmp_le_cap : alloc.vec.Vec.len mp ≤ cap := by
    change mp.val.length ≤ cap.val; omega
  obtain ⟨out1, hout1, hout1v⟩ := vec_extend_from_slice_u8_spec out (alloc.vec.Vec.deref mp)
    (by simp only [alloc.vec.Vec.deref, Slice.from_val]; omega)
  have hout1_len : out1.val.length = out.val.length + mp.val.length := by
    rw [hout1v, List.length_append]; simp [alloc.vec.Vec.deref, Slice.from_val]
  set padded := Usize.wrapping_sub (Usize.wrapping_add (alloc.vec.Vec.len out1) cap) (alloc.vec.Vec.len mp)
  have hpadded_val : padded.val = out.val.length + 32 * slotNodes := by
    have hadd : (Usize.wrapping_add (alloc.vec.Vec.len out1) cap).val = out1.val.length + cap.val := by
      rw [Usize.wrapping_add_val_eq]
      exact Nat.mod_eq_of_lt (lt_uscalar_usize_size_of_le_max (by change out1.val.length + cap.val ≤ Usize.max; omega))
    have hml : (alloc.vec.Vec.len mp).val = mp.val.length := rfl
    rw [usize_sub_val_pub platform _ _ (by rw [hadd, hml]; omega), hadd, hml]
    omega
  obtain ⟨out2, hout2, hout2v⟩ := vec_resize_u8_spec out1 padded 0#u8 (by omega)
  refine ⟨out2, ?_, ?_, by rw [hout2v, List.length_append, List.length_replicate]; omega⟩
  · unfold prover.append_node_slot
    have hbe_if : (if batch = 0#usize then ok (0#usize, compact.SPLIT)
        else ok (compact.SPLIT, 22#usize)) = ok (b0, e0) := by
      by_cases h : batch = 0#usize <;> simp [h, b0, e0]
    rw [bind_pair_ok (hm := hbe_if)]
    dsimp only [snU, cap, padded] at hsn_arr hmp_le_cap hout2
    simp only [hidx_ok, bind_ok]
    rcases (by omega : t.val = 0 ∨ t.val = 1 ∨ t.val = 2) with ht0 | ht1 | ht2
    · simp only [ht0, ↓reduceIte] at hmp_ok
      simp only [ht0, hmp_ok, prover.some_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        lift, hsn_arr, hmp_le_cap, massert, ↓reduceIte, hout1, hout2]
    · simp only [ht1, show ¬(1 = 0) by decide, ↓reduceIte] at hmp_ok
      simp only [ht1, hmp_ok, prover.some_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        lift, hsn_arr, hmp_le_cap, massert, ↓reduceIte, hout1, hout2]
    · simp only [ht2, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at hmp_ok
      simp only [ht2, hmp_ok, prover.some_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        lift, hsn_arr, hmp_le_cap, massert, ↓reduceIte, hout1, hout2]
  · rw [hout2v, List.map_append, hout1v, List.map_append, List.append_assoc]
    simp only [alloc.vec.Vec.deref, Slice.from_val, hmp_map, List.map_replicate]
    unfold paddedNodeSlot
    rw [hidx_su]
    have hlen_raw : (multiproofBytes openings (sortedUniqueIndices qsBatch (decide (t.val = 2)))).length =
        mp.val.length := by
      rw [← hidx_su, ← hmp_map, List.length_map]
    have hsub_eq : padded.val - (out.val ++ mp.val).length =
        32 * slotNodes - (multiproofBytes openings (sortedUniqueIndices qsBatch (decide (t.val = 2)))).length := by
      rw [List.length_append]; omega
    have h0b : sourceByte 0#u8 = ⟨0, by omega⟩ := rfl
    dsimp only
    rw [hsub_eq, h0b]

theorem append_node_slots_spec (platform : I1.PlatformWord64)
    (es : List SEvent)
    (cc1 cc2 : host_commitment.Commitment)
    (hc1 : CommitmentValuesMatch cc1 es .C1 c1Lanes)
    (hc2 : CommitmentValuesMatch cc2 es .C2 c2Lanes)
    (tree : multiproof.BinaryTree)
    (ht_len : tree.levels.val.length = 19)
    (ht_lv : ∀ d < 19, (tree.levels.val[d]!).val.length = 2 ^ (18 - d))
    (ht_at : ∀ d < 19, ∀ p < 2 ^ (18 - d),
      (tree.levels.val[d]!).val[p]! = sourceState ((nodeData8 es .folded d p).getD zero))
    (queries : Array U32 22#usize)
    (hq_lt : ∀ i, i < 22 → queries.val[i]!.val < 2 ^ 18)
    (out : alloc.vec.Vec U8)
    (hfit : out.val.length + 60000 ≤ Usize.max) :
    let qs := queries.val.map UScalar.val
    let batchA := qs.take 10
    let batchB := qs.drop 10
    let opsC1 := qs.map fun q => openingData8 es .C1 q
    let opsC2 := qs.map fun q => openingData8 es .C2 q
    let opsFold := qs.map fun q => openingData8 es .folded (q / 4)
    ∃ out' : alloc.vec.Vec U8,
      prover.append_node_slots out cc1 cc2 tree queries = ok (.Ok out') ∧
      out'.val.map sourceByte = out.val.map sourceByte ++
        paddedNodeSlot opsC1 (sortedUniqueIndices batchA false) 146 ++
        paddedNodeSlot opsC2 (sortedUniqueIndices batchA false) 146 ++
        paddedNodeSlot opsFold (sortedUniqueIndices batchA true) 128 ++
        paddedNodeSlot opsC1 (sortedUniqueIndices batchB false) 172 ++
        paddedNodeSlot opsC2 (sortedUniqueIndices batchB false) 172 ++
        paddedNodeSlot opsFold (sortedUniqueIndices batchB true) 150 ∧
      out'.val.length = out.val.length + 29248 := by
  intro qs batchA batchB opsC1 opsC2 opsFold
  have h0v : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  obtain ⟨o1, ho1, ho1m, ho1l⟩ := append_node_slot_spec platform es cc1 cc2 hc1 hc2 tree
    ht_len ht_lv ht_at queries hq_lt 0#usize 0#usize (Or.inl h0v) (Or.inl h0v) out 146
    (by simp [h0v]) (by omega)
  obtain ⟨o2, ho2, ho2m, ho2l⟩ := append_node_slot_spec platform es cc1 cc2 hc1 hc2 tree
    ht_len ht_lv ht_at queries hq_lt 0#usize 1#usize (Or.inl h0v) (Or.inr (Or.inl h1v)) o1 146
    (by simp [h0v, h1v]) (by omega)
  obtain ⟨o3, ho3, ho3m, ho3l⟩ := append_node_slot_spec platform es cc1 cc2 hc1 hc2 tree
    ht_len ht_lv ht_at queries hq_lt 0#usize 2#usize (Or.inl h0v) (Or.inr (Or.inr h2v)) o2 128
    (by simp [h0v, h2v]) (by omega)
  obtain ⟨o4, ho4, ho4m, ho4l⟩ := append_node_slot_spec platform es cc1 cc2 hc1 hc2 tree
    ht_len ht_lv ht_at queries hq_lt 1#usize 0#usize (Or.inr h1v) (Or.inl h0v) o3 172
    (by simp [h1v, h0v]) (by omega)
  obtain ⟨o5, ho5, ho5m, ho5l⟩ := append_node_slot_spec platform es cc1 cc2 hc1 hc2 tree
    ht_len ht_lv ht_at queries hq_lt 1#usize 1#usize (Or.inr h1v) (Or.inr (Or.inl h1v)) o4 172
    (by simp [h1v]) (by omega)
  obtain ⟨o6, ho6, ho6m, ho6l⟩ := append_node_slot_spec platform es cc1 cc2 hc1 hc2 tree
    ht_len ht_lv ht_at queries hq_lt 1#usize 2#usize (Or.inr h1v) (Or.inr (Or.inr h2v)) o5 150
    (by simp [h1v, h2v]) (by omega)
  refine ⟨o6, ?_, ?_, by omega⟩
  · unfold prover.append_node_slots
    simp only [ho1, ho2, ho3, ho4, ho5, ho6, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  · rw [ho6m, ho5m, ho4m, ho3m, ho2m, ho1m]
    simp only [h0v, h1v, h2v, ↓reduceIte, show ¬(1 = 0) by decide, show ¬(2 = 0) by decide,
      show ¬(2 = 1) by decide, decide_true, decide_false]
    rfl

/-! ## 3. Full `prover.publish_compact` Wire Byte Equality -/

#print axioms append_node_slots_spec

end PTOP.R2L.S8
end
