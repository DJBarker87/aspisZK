import R2LS8NodeSlots
import PlatformWord

noncomputable section
namespace PTOP.R2L.S8
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_core.state_only_private_merkle
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Stages PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.X8 PTOP.R2L.S57

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩


/-- Complete wire-byte equality for `prover.publish_compact`:
given the Stage 7→8 interface, Stage 8 payload/tree equalities, and real-payment invariants
(`SemanticRowsHighZero`, `ColumnsLowOnly`, `CommitmentWordsLenOk`), `prover.publish_compact`
returns `ok (.Ok wire)` whose bytes equal `compactProofBytesOfPublication modelPub`. -/
theorem publish_compact_eq_model_bytes (platform : I1.PlatformWord64)
    (es : List SEvent)
    (c1Root c2Root foldedRoot : State)
    (priorRecs : List PublishedRecord8)
    (hhigh : SemanticRowsHighZero priorRecs)
    (l : prover.LogicalProof)
    (hl_var : l.variant = .S2)
    (hl_sem : l.semantic.val.map sourceByte = rebuildSemanticBytes c1Root c2Root priorRecs)
    (p27 p28 p29 p30 p31 : Bytes)
    (hl_y1 : l.y1.val.map sourceByte = p27)
    (hl_y1_len : l.y1.val.length = 29 * 32)
    (hl_y1_hi : ∀ i, i < 29 → ∀ k, 16 ≤ k → k < 32 → (l.y1.val[32 * i + k]!).val = 0)
    (hl_inact : ∃ a, aspis_core.field.wide_exact.WideExact.to_le_bytes l.inactive = ok a ∧
      a.val.map sourceByte = p28)
    (hl_c0 : l.c0bytes.val.map sourceByte = p29)
    (hl_c0_len : l.c0bytes.val.length = 224)
    (hl_root : l.root = sourceState foldedRoot)
    (hl_c1b : l.c1bytes.val.map sourceByte = p30.drop 32)
    (hl_c1b_len : l.c1bytes.val.length = 224)
    (hp30_eq : p30 = bytes foldedRoot ++ p30.drop 32)
    (hl_fb : l.fbytes.val.map sourceByte = p31)
    (hl_fb_len : l.fbytes.val.length = 2048)
    (cc1 cc2 : host_commitment.Commitment)
    (hl_c1 : l.c1 = some cc1) (hl_c2 : l.c2 = some cc2)
    (hc1 : CommitmentValuesMatch cc1 es .C1 c1Lanes)
    (hc2 : CommitmentValuesMatch cc2 es .C2 c2Lanes)
    (hc1_ok : CommitmentWordsLenOk cc1) (hc2_ok : CommitmentWordsLenOk cc2)
    (hq_lt : ∀ i, i < 22 → l.queries.val[i]!.val < 2 ^ 18)
    (hfw_len : l.folded_word.val.length = 2 ^ 18)
    (hfw_canon : ∀ idx, idx < 2 ^ 18 → CanonWide l.folded_word.val[idx]!)
    (hfw_payload : ∀ v, v < 2 ^ 16 →
      (PTOP.ComposeArithmetic23P.encodeE23 (fun j : Fin 4 =>
        FieldInstanceVb.ext54.symm (absWide l.folded_word.val[4 * v + j.val]!))).1 =
      ((leafData8 es .folded v).map OpenedLeaf8.payload).getD [])
    (hfs_len : 2 ^ 16 ≤ l.folded_salts.val.length)
    (hfs_eq : ∀ v, v < 2 ^ 16 →
      l.folded_salts.val[v]! = sourceState (((leafData8 es .folded v).map OpenedLeaf8.salt).getD zero))
    (ht_len : l.tree.levels.val.length = 19)
    (ht_lv : ∀ d < 19, (l.tree.levels.val[d]!).val.length = 2 ^ (18 - d))
    (ht_at : ∀ d < 19, ∀ p < 2 ^ (18 - d),
      (l.tree.levels.val[d]!).val[p]! = sourceState ((nodeData8 es .folded d p).getD zero))
    (modelPub : Publication)
    (hpub_roots : modelPub.roots = (c1Root, c2Root, foldedRoot))
    (hpub_recs : ∀ r, r < 27 → recordPayload modelPub.records r = recordPayload priorRecs r)
    (hpub_r27 : recordPayload modelPub.records 27 = p27)
    (hpub_r28 : recordPayload modelPub.records 28 = p28)
    (hpub_r29 : recordPayload modelPub.records 29 = p29)
    (hpub_r30 : recordPayload modelPub.records 30 = p30)
    (hpub_r31 : recordPayload modelPub.records 31 = p31)
    (hpub_qs : modelPub.queries = l.queries.val.map UScalar.val)
    (hpub_ops : modelPub.openings = (l.queries.val.map UScalar.val).map fun q =>
      ⟨q, openingData8 es .C1 q, openingData8 es .C2 q, openingData8 es .folded (q / 4)⟩) :
    ∃ wire : alloc.vec.Vec U8,
      prover.publish_compact l = ok (.Ok wire) ∧
      wire.val.map sourceByte = compactProofBytesOfPublication modelPub := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  obtain ⟨hoff_op, hoff_nd, hproof_b⟩ := compact_offsets_eq platform
  set cap0 := Usize.ofNatCore 57607 (lt_usize_pow_pub platform _ (by omega))
  set out0 := alloc.vec.Vec.with_capacity U8 cap0
  have hout0_val : out0.val = [] := rfl
  have hmagic_len : (Array.to_slice compact.MAGIC).val.length = 8 := by
    simpa [Array.to_slice] using compact.MAGIC.property.trans (show (8#usize).val = 8 from rfl)
  obtain ⟨out1, hout1, hout1v⟩ := vec_extend_from_slice_u8_spec out0 (Array.to_slice compact.MAGIC)
    (by rw [hout0_val, List.length_nil, hmagic_len]; omega)
  have hout1_len : out1.val.length = 8 := by rw [hout1v, hout0_val, List.nil_append, hmagic_len]
  have htag : transport.Variant.tag l.variant = ok 2#u8 := by
    rw [hl_var]; rfl
  set varArr := Array.make 8#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]
  have hvar_len : (Array.to_slice varArr).val.length = 8 := by
    simpa [Array.to_slice] using varArr.property.trans (show (8#usize).val = 8 from rfl)
  obtain ⟨out2, hout2, hout2v⟩ := vec_extend_from_slice_u8_spec out1 (Array.to_slice varArr) (by omega)
  have hout2_len : out2.val.length = 16 := by rw [hout2v, List.length_append, hout1_len, hvar_len]
  obtain ⟨out3, hout3, hout3m, hout3l⟩ := compact_semantic_spec platform c1Root c2Root priorRecs
    hhigh l.semantic out2 hl_sem (by omega)
  obtain ⟨out4, hout4, hout4m, hout4l⟩ := compact_values_spec platform l.y1 out3
    (by omega)
    (fun i hi k hk1 hk2 => UScalar.eq_of_val_eq (by
      have hi29 : i < 29 := by omega
      exact (hl_y1_hi i hi29 k hk1 hk2).trans (by rfl)))
    (by rw [hl_y1_len]; omega)
  have hout4l' : out4.val.length = out3.val.length + 464 := by rw [hout4l, hl_y1_len]
  obtain ⟨aInact, haInact, haInact_map⟩ := hl_inact
  have haInact_len : (Array.to_slice aInact).val.length = 32 := by
    simpa [Array.to_slice] using aInact.property.trans (show (32#usize).val = 32 from rfl)
  obtain ⟨out5, hout5, hout5v⟩ := vec_extend_from_slice_u8_spec out4 (Array.to_slice aInact) (by omega)
  have hout5_len : out5.val.length = 7527 := by rw [hout5v, List.length_append, hout4l', hout3l, hout2_len, haInact_len]
  obtain ⟨out6, hout6, hout6v⟩ := vec_extend_from_slice_u8_spec out5 l.c0bytes (by omega)
  have hout6_len : out6.val.length = 7751 := by rw [hout6v, List.length_append, hout5_len, hl_c0_len]
  have hroot_len : (Array.to_slice l.root).val.length = 32 := by
    simpa [Array.to_slice] using l.root.property.trans (show (32#usize).val = 32 from rfl)
  obtain ⟨out7, hout7, hout7v⟩ := vec_extend_from_slice_u8_spec out6 (Array.to_slice l.root) (by omega)
  have hout7_len : out7.val.length = 7783 := by rw [hout7v, List.length_append, hout6_len, hroot_len]
  obtain ⟨out8, hout8, hout8v⟩ := vec_extend_from_slice_u8_spec out7 l.c1bytes (by omega)
  have hout8_len : out8.val.length = 8007 := by rw [hout8v, List.length_append, hout7_len, hl_c1b_len]
  obtain ⟨out9, hout9, hout9v⟩ := vec_extend_from_slice_u8_spec out8 l.fbytes (by omega)
  have hout9_len : out9.val.length = 10055 := by rw [hout9v, List.length_append, hout8_len, hl_fb_len]
  have hassert1 : alloc.vec.Vec.len out9 = Usize.ofNatCore 10055 (lt_usize_pow_pub platform _ (by omega)) := by
    apply UScalar.eq_of_val_eq; rw [Usize.ofNatCore_val_eq]; exact hout9_len
  have hqlen_l : l.queries.val.length = 22 :=
    l.queries.property.trans (show (22#usize).val = 22 from rfl)
  have hget_irrel : ∀ {α : Type} [i1 : Inhabited α] [i2 : Inhabited α] (xs : List α) (n : Nat),
      n < xs.length → @List.get!Internal α i1 xs n = @List.get!Internal α i2 xs n := by
    intro α i1 i2 xs
    induction xs with
    | nil => intro n hn; simp at hn
    | cons a t ih =>
      intro n hn
      cases n with
      | zero => rfl
      | succ k => exact ih k (by simpa using hn)
  obtain ⟨out10, hout10, hout10m, hout10l⟩ := append_query_openings_spec platform es cc1 cc2
    hc1 hc2 hc1_ok hc2_ok l.queries
    (fun i hi => by
      have h := hq_lt i hi
      have h' := hget_irrel (i1 := instInhabitedM31_r2LS8QueryOpenings)
        (i2 := I3SumProducts.instInhabitedRustM31_i3SumProductsFullCorrespondence)
        l.queries.val i (by omega)
      change (@List.get!Internal U32 instInhabitedM31_r2LS8QueryOpenings l.queries.val i).val < 2 ^ 18
      rw [h']
      exact h)
    l.folded_word hfw_len hfw_canon hfw_payload
    l.folded_salts hfs_len hfs_eq out9 (by omega)
  have hassert2 : alloc.vec.Vec.len out10 = Usize.ofNatCore 28359 (lt_usize_pow_pub platform _ (by omega)) := by
    apply UScalar.eq_of_val_eq; rw [Usize.ofNatCore_val_eq]
    change out10.val.length = 28359; omega
  obtain ⟨out11, hout11, hout11m, hout11l⟩ := append_node_slots_spec platform es cc1 cc2
    hc1 hc2 l.tree ht_len ht_lv ht_at l.queries hq_lt out10 (by omega)
  have hassert3 : alloc.vec.Vec.len out11 = cap0 := by
    apply UScalar.eq_of_val_eq; rw [Usize.ofNatCore_val_eq]
    change out11.val.length = 57607; omega
  refine ⟨out11, ?_, ?_⟩
  · unfold prover.publish_compact
    dsimp only [out0, varArr] at hout1 hout2
    simp only [hproof_b, bind_ok, lift, hout1, htag, hout2]
    rw [bind_pair_ok (hm := hout3)]
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [bind_pair_ok (hm := hout4)]
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      haInact, lift, hout5, hout6, hout7, hout8, hout9, hoff_op, hassert1, massert, ↓reduceIte,
      hl_c1, hl_c2, hout10, hoff_nd, hassert2, hout11, hassert3]
  · -- Byte-for-byte equality against `compactProofBytesOfPublication modelPub`
    have hmagic_bytes : (Array.to_slice compact.MAGIC).val.map sourceByte = compactMagicBytes := by
      unfold compact.MAGIC compactMagicBytes; decide
    have hvar_bytes : (Array.to_slice varArr).val.map sourceByte = compactVariantBytes := by
      unfold varArr compactVariantBytes; decide
    have hroot_bytes : (Array.to_slice l.root).val.map sourceByte = bytes foldedRoot := by
      rw [hl_root]; simpa [Array.to_slice] using sourceState_bytes foldedRoot
    have hsem_eq : compactSemanticBytes c1Root c2Root priorRecs =
        compactSemanticBytes modelPub.roots.1 modelPub.roots.2.1 modelPub.records := by
      rw [hpub_roots]
      unfold compactSemanticBytes
      congr 1
      apply List.flatMap_congr
      intro r hr
      have hr27 : r < 27 := List.mem_range.mp hr
      have hsp : semanticPayloadOf c2Root priorRecs r = semanticPayloadOf c2Root modelPub.records r := by
        unfold semanticPayloadOf
        by_cases h2 : r = 2
        · subst h2; rfl
        · simp [h2, hpub_recs r hr27]
      rw [hsp]
    have hval_eq : compactValuesBytes (l.y1.val.map sourceByte) = compactValuesBytes p27 := by
      rw [hl_y1]
    have hops_c1 : modelPub.openings.map QueryOpening8.c1 =
        (l.queries.val.map UScalar.val).map fun q => openingData8 es .C1 q := by
      rw [hpub_ops, List.map_map]; rfl
    have hops_c2 : modelPub.openings.map QueryOpening8.c2 =
        (l.queries.val.map UScalar.val).map fun q => openingData8 es .C2 q := by
      rw [hpub_ops, List.map_map]; rfl
    have hops_f : modelPub.openings.map QueryOpening8.folded =
        (l.queries.val.map UScalar.val).map fun q => openingData8 es .folded (q / 4) := by
      rw [hpub_ops, List.map_map]; rfl
    have haInact_s : (Array.to_slice aInact).val.map sourceByte = p28 := by
      simpa [Array.to_slice] using haInact_map
    rw [hout11m, hout10m, hout9v, hout8v, hout7v, hout6v, hout5v,
        List.map_append, List.map_append, List.map_append, List.map_append, List.map_append,
        hout4m, hout3m, hout2v, hout1v, hout0_val, List.nil_append, List.map_append,
        hmagic_bytes, hvar_bytes, hsem_eq, hval_eq, haInact_s, hl_c0, hroot_bytes, hl_c1b, hl_fb]
    unfold compactProofBytesOfPublication
    rw [hpub_r27, hpub_r28, hpub_r29, hpub_r30, hpub_r31, hpub_qs,
        hops_c1, hops_c2, hops_f, hpub_ops]
    conv_rhs => rw [hp30_eq]
    simp only [List.append_assoc]

#print axioms publish_compact_eq_model_bytes

end PTOP.R2L.S8
end
