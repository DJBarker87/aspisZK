import R2LFacts1Records
import R2LFacts2Queries
import R2LFacts3Fibre
import R2LFacts4Folded

noncomputable section
namespace PTOP.R2L.Facts
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_core.state_only_private_merkle
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Exits PTOP.R2L.Stages
set_option autoImplicit false
set_option maxHeartbeats 800000

/-! ## Stage 5, 6, and 8 whole-stage equality theorems FREE of the four named facts -/

private local instance : Inhabited Pair5 :=
  ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0⟩⟩

private local instance : Inhabited host_commitment.Word :=
  ⟨.Base (alloc.vec.Vec.new _)⟩

private local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

private abbrev Block32S := Array U8 32#usize

/-! ### Stage 5 (C1 tree + semantic start) free of `FibrePayloadMatchesModel` -/

/-- Whole Stage 5 equality (`stage5_c1_tree_whole_eq`) restated WITHOUT `FibrePayloadMatchesModel`:
discharged from `fibre_payload_matches_model_c1` for canonical compiled C1 columns (26 base + 1 QM31). -/
theorem stage5_c1_tree_whole_eq_free (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (lanes : Slice Usize) (words : Slice host_commitment.Word)
    (hlenLanes : lanes.val.length = 27) (hwlen : 27 ≤ words.val.length)
    (hbase_lane : ∀ j, j < 26 → lanes.val[j]!.val < 26)
    (hsec_lane : 26 ≤ lanes.val[26]!.val)
    (hbase_word : ∀ j, j < 26 → ∃ v : alloc.vec.Vec aspis_core.field.M31,
      words.val[j]! = .Base v ∧ 2 ^ 20 ≤ v.val.length)
    (hsec_word : ∃ v : alloc.vec.Vec aspis_core.field.QM31,
      words.val[26]! = .Secure v ∧ 2 ^ 20 ≤ v.val.length)
    (salts : host_commitment.PrivateSalts) (d : PModel.Input)
    (hmodel : ∀ u, u < 2 ^ 18 → fibreModelBytes words lanes u = d.payload u)
    (hsalt : PrivateSaltsMatchesModel salts d)
    (initLeaves : alloc.vec.Vec (Array U8 32#usize)) (hinitLen : initLeaves.val.length = 2 ^ 18)
    (pubBytes : Slice U8) (lenU32 : U32)
    (htry : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Slice.len pubBytes) =
      ok (.Ok lenU32))
    (hpub : pubBytes.val.map sourceByte = x.pubBytes)
    (hlen : lenU32.val = x.pubBytes.length) :
    let dm := alloc.vec.Vec.deref_mut initLeaves
    ∃ (root : State) (semStart : State),
      root = PModel.foldRow x H d 18 0 ∧
      semStart = lastState3 (PModel.run x H d 18) ∧
      (eval H (saltedLeavesProgram 113#u8 lanes words salts dm.1 fun leafSlice =>
        binaryTreeNewProgram (dm.2 leafSlice) fun treeOpt =>
          match treeOpt with
          | none => .done (ok ())
          | some tree =>
            semanticTranscriptNewProgram H pubBytes (tree.levels.val[18]!).val[0]! fun _ =>
              .done (ok ()))).1 =
        (eval H (treeCode x d 18)).1 :=
  stage5_c1_tree_whole_eq platform H x lanes words salts d
    (fibre_payload_matches_model_c1 platform lanes words hlenLanes hwlen hbase_lane hsec_lane
      hbase_word hsec_word d hmodel)
    hsalt initLeaves hinitLen pubBytes lenU32 htry hpub hlen

/-! ### Stage 6 (rows 0..1, C2 tree, rows 2..14) free of `FibrePayloadMatchesModel` & `SemanticRecordsMatchModel` -/

/-- Whole Stage 6 equality (`stage6_whole_eq`) restated WITHOUT `FibrePayloadMatchesModel` or
`SemanticRecordsMatchModel`: discharged from `fibre_payload_matches_model_c2`,
`semantic_records_match_model_0_2`, and `semantic_records_match_model_2_13`. -/
theorem stage6_whole_eq_free (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (semStart : State) (maskSum : Semantic.Q)
    (maskWe : aspis_core.field.wide_exact.WideExact)
    (hm0 : maskWe.c0.c0.a.val = (maskSum 0).val) (hm1 : maskWe.c0.c0.b.val = (maskSum 1).val)
    (hm2 : maskWe.c0.c1.a.val = (maskSum 2).val) (hm3 : maskWe.c0.c1.b.val = (maskSum 3).val)
    (hmc1 : maskWe.c1 = aspis_core.field.QM31.ZERO)
    (maskBytes : Array U8 32#usize)
    (hmaskBytes : aspis_core.field.wide_exact.WideExact.to_le_bytes maskWe = ok maskBytes)
    (empty : Slice U8) (hempty : empty.val = [])
    (framed : Nat → Slice U8)
    (lanes2 : Slice Usize) (words2 : Slice host_commitment.Word)
    (hlenLanes2 : lanes2.val.length = 2) (hwlen2 : 2 ≤ words2.val.length)
    (hsec_lane2 : ∀ j, j < 2 → 26 ≤ lanes2.val[j]!.val)
    (hsec_word2 : ∀ j, j < 2 → ∃ v : alloc.vec.Vec aspis_core.field.QM31,
      words2.val[j]! = .Secure v ∧ 2 ^ 20 ≤ v.val.length)
    (salts2 : host_commitment.PrivateSalts) (d2 : PModel.Input)
    (hmodel2 : ∀ u, u < 2 ^ 18 → fibreModelBytes words2 lanes2 u = d2.payload u)
    (hsalt2 : PrivateSaltsMatchesModel salts2 d2)
    (initLeaves2 : alloc.vec.Vec (Array U8 32#usize)) (hinitLen2 : initLeaves2.val.length = 2 ^ 18)
    (hrec01 : ∀ r, r < 2 → ∃ out : alloc.vec.Vec U8,
      r1_wire.record (u8OfNat r) empty = ok (.Ok out) ∧ framed r = alloc.vec.Vec.deref out)
    (hrec2 : ∃ out : alloc.vec.Vec U8,
      r1_wire.record 2#u8 (sourceState (Semantic.root x H d2 18)).to_slice = ok (.Ok out) ∧
      framed 2 = alloc.vec.Vec.deref out)
    (hrec313 : ∀ r, 3 ≤ r → r ≤ 13 → ∃ out : alloc.vec.Vec U8,
      r1_wire.record (u8OfNat r) empty = ok (.Ok out) ∧ framed r = alloc.vec.Vec.deref out)
    (hrec14 : ∃ out : alloc.vec.Vec U8,
      r1_wire.record 14#u8 maskBytes.to_slice = ok (.Ok out) ∧
      framed 14 = alloc.vec.Vec.deref out) :
    let dm2 := alloc.vec.Vec.deref_mut initLeaves2
    let z0 := Semantic.step x H semStart 0 0 []
    let z1 := Semantic.step x H z0.state 1 0 []
    let c2Root := Semantic.root x H d2 18
    (eval H (semanticRowsChainProgram framed 2
      { state := sourceState semStart, hash := H, next_row := 0#u8 } 0#u8 fun tr2 =>
        saltedLeavesProgram 241#u8 lanes2 words2 salts2 dm2.1 fun leafSlice =>
          binaryTreeNewProgram (dm2.2 leafSlice) fun treeOpt =>
            match treeOpt with
            | none => .done (ok ())
            | some _ =>
              semanticRowsChainProgram framed 13 tr2 2#u8 fun _ => .done (ok ()))).1 =
      (eval H (stepCode3 x semStart 0 0 [])).1 ++
      (eval H (stepCode3 x z0.state 1 0 [])).1 ++
      (eval H (c2Code3 x d2 18)).1 ++
      (eval H (rowsCode3 x (Semantic.payloads c2Root maskSum) 2 13 z1.state)).1 :=
  stage6_whole_eq platform H x semStart maskSum framed lanes2 words2 salts2 d2
    (fibre_payload_matches_model_c2 platform lanes2 words2 hlenLanes2 hwlen2 hsec_lane2 hsec_word2
      d2 hmodel2)
    hsalt2 initLeaves2 hinitLen2
    (semantic_records_match_model_0_2 platform framed empty hempty hrec01)
    (semantic_records_match_model_2_13 platform framed (Semantic.root x H d2 18) maskSum maskWe
      hm0 hm1 hm2 hm3 hmc1 maskBytes hmaskBytes empty hempty hrec2 hrec313 hrec14)

/-! ### Stage 8 (non-sumcheck) free of `FoldedLeafBytesMatchModel` & `QueriesPostStepMatchesModel` -/

private theorem array8_index_mut_0_ok_f (a : Array Block32S 8#usize) :
    ∃ p : Block32S × (Block32S → Array Block32S 8#usize),
      Array.index_mut_usize a 0#usize = ok p ∧
      ∀ v, (p.2 v).val = a.val.set 0 v := by
  obtain ⟨im, h1, _, hback⟩ :=
    I2.spec_to_ok29 (Array.index_mut_usize_spec a 0#usize (by simp [Array.length]))
  refine ⟨im, h1, fun v => ?_⟩
  rw [hback]; simp

private theorem array8_update_ok_f (a : Array Block32S 8#usize) (i : Usize)
    (v : Block32S) (hi : i.val < 8) :
    ∃ a' : Array Block32S 8#usize, Array.update a i v = ok a' ∧ a'.val = a.val.set i.val v := by
  obtain ⟨a', ha', hval⟩ := I2.spec_to_ok29 (Array.update_spec a i v (by simpa [Array.length] using hi))
  exact ⟨a', ha', by simp [hval]⟩

private theorem array8_index_ok_f (a : Array Block32S 8#usize) (i : Usize)
    (hi : i.val < 8) :
    Array.index_usize a i = ok a.val[i.val]! := by
  obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Array.index_usize_spec a i (by simpa [Array.length] using hi))
  rw [hx, hval, getElem!_pos a.val i.val (by rw [a.property]; exact hi)]

/-- Strengthened row-31 query scanner theorem: returns `blocks15` and `blocks16` WITH their
exact 8-entry correspondence to `(queryAnswers5 H s (payload.val.map sourceByte)).pairs`,
so `queries_post_step_matches_model` discharges `QueriesPostStepMatchesModel` directly. -/
theorem stage8_row31_queries_17_reads_with_pairs_eq {A : Type} (_platform : I1.PlatformWord64)
    (H : Hash) (s : State) (payload : Slice U8) (hlen : payload.val.length < 2 ^ 32)
    (next : (core.result.Result (Array U32 22#usize) verifier.Error) × transcript.Transcript Hash →
      Program Bytes State (Result A)) :
    let p := payload.val.map sourceByte
    let q := queryAnswers5 H s p
    ∃ (blocks15 : Array Block32S 8#usize) (blocks16 : Array Block32S 8#usize),
      (∀ j, j < 8 → blocks15.val[j]! = sourceState q.pairs[j]!.squeezed) ∧
      (∀ j, j < 8 → blocks16.val[j]! = sourceState q.pairs[j]!.advanced) ∧
      (eval H (transcriptQueriesProgram { state := sourceState s, hash := H } 31#u8 payload next)).1 =
        (eval H (queryCode5 s p)).1 ++
          (eval H (resultProgram
            (queriesPostStep { state := sourceState q.absorbed, hash := H }
              blocks15 blocks16) next)).1 := by
  have hcast : (UScalar.cast .U32 (Slice.len payload)).val = payload.val.length := by
    simpa [Slice.len] using PlatformWord.cast_usize_to_u32_val (Slice.len payload) (by simpa [Slice.len] using hlen)
  have hrow : sourceByte (U8.wrapping_add 160#u8 31#u8) = ⟨(0xa0 + 31) % 256, by omega⟩ := rfl
  have habsorb : digestAddress (transcriptAbsorbParts (sourceState s) 31#u8 payload) =
      (OpeningFrame5.absorb s 31 (payload.val.map sourceByte)).address := by
    rw [transcript_absorb_model_address, u32_le_bytes, hcast, hrow]
    simp only [AspisV8R19.DuplexFrames.absorb, OpeningFrame5.address, List.length_map,
      List.append_assoc]
  have hsq : ∀ a : State, duplexSqueezeAddr (sourceState a) = (OpeningFrame5.squeeze a).address := by
    intro a; simp only [duplexSqueezeAddr, sourceState_bytes]; rfl
  have hadv : ∀ a : State, duplexAdvanceAddr (sourceState a) = (OpeningFrame5.advance a).address := by
    intro a; simp only [duplexAdvanceAddr, sourceState_bytes]; rfl
  let p := payload.val.map sourceByte
  let u0 := H (OpeningFrame5.absorb s 31 p).address
  let sq0 := H (OpeningFrame5.squeeze u0).address
  let u1 := H (OpeningFrame5.advance u0).address
  let sq1 := H (OpeningFrame5.squeeze u1).address
  let u2 := H (OpeningFrame5.advance u1).address
  let sq2 := H (OpeningFrame5.squeeze u2).address
  let u3 := H (OpeningFrame5.advance u2).address
  let sq3 := H (OpeningFrame5.squeeze u3).address
  let u4 := H (OpeningFrame5.advance u3).address
  let sq4 := H (OpeningFrame5.squeeze u4).address
  let u5 := H (OpeningFrame5.advance u4).address
  let sq5 := H (OpeningFrame5.squeeze u5).address
  let u6 := H (OpeningFrame5.advance u5).address
  let sq6 := H (OpeningFrame5.squeeze u6).address
  let u7 := H (OpeningFrame5.advance u6).address
  let sq7 := H (OpeningFrame5.squeeze u7).address
  let u8 := H (OpeningFrame5.advance u7).address
  let blocks0 := Array.repeat 8#usize (Array.repeat 32#usize 0#u8)
  have h1 : (1#usize).val = 1 := rfl
  have h2 : (2#usize).val = 2 := rfl
  have h3 : (3#usize).val = 3 := rfl
  have h4 : (4#usize).val = 4 := rfl
  have h5 : (5#usize).val = 5 := rfl
  have h6 : (6#usize).val = 6 := rfl
  have h7 : (7#usize).val = 7 := rfl
  obtain ⟨im, him, him_back⟩ := array8_index_mut_0_ok_f blocks0
  let blocks1 := im.2 (sourceState u1)
  have hb1v : blocks1.val = blocks0.val.set 0 (sourceState u1) := him_back (sourceState u1)
  let blocks2 := im.2 (sourceState sq0)
  have hb2v : blocks2.val = blocks0.val.set 0 (sourceState sq0) := him_back (sourceState sq0)
  obtain ⟨blocks3, hu3, hb3v⟩ := array8_update_ok_f blocks2 1#usize (sourceState sq1) (by omega)
  obtain ⟨blocks4, hu4, hb4v⟩ := array8_update_ok_f blocks1 1#usize (sourceState u2) (by omega)
  obtain ⟨blocks5, hu5, hb5v⟩ := array8_update_ok_f blocks3 2#usize (sourceState sq2) (by omega)
  obtain ⟨blocks6, hu6, hb6v⟩ := array8_update_ok_f blocks4 2#usize (sourceState u3) (by omega)
  obtain ⟨blocks7, hu7, hb7v⟩ := array8_update_ok_f blocks5 3#usize (sourceState sq3) (by omega)
  obtain ⟨blocks8, hu8, hb8v⟩ := array8_update_ok_f blocks6 3#usize (sourceState u4) (by omega)
  obtain ⟨blocks9, hu9, hb9v⟩ := array8_update_ok_f blocks7 4#usize (sourceState sq4) (by omega)
  obtain ⟨blocks10, hu10, hb10v⟩ := array8_update_ok_f blocks8 4#usize (sourceState u5) (by omega)
  obtain ⟨blocks11, hu11, hb11v⟩ := array8_update_ok_f blocks9 5#usize (sourceState sq5) (by omega)
  obtain ⟨blocks12, hu12, hb12v⟩ := array8_update_ok_f blocks10 5#usize (sourceState u6) (by omega)
  obtain ⟨blocks13, hu13, hb13v⟩ := array8_update_ok_f blocks11 6#usize (sourceState sq6) (by omega)
  obtain ⟨blocks14, hu14, hb14v⟩ := array8_update_ok_f blocks12 6#usize (sourceState u7) (by omega)
  obtain ⟨blocks15, hu15, hb15v⟩ := array8_update_ok_f blocks13 7#usize (sourceState sq7) (by omega)
  obtain ⟨blocks16, hu16, hb16v⟩ := array8_update_ok_f blocks14 7#usize (sourceState u8) (by omega)
  have hb0_val : blocks0.val = List.replicate 8 (Array.repeat 32#usize 0#u8) := by
    have h8v : (8#usize).val = 8 := rfl
    simp [blocks0, Array.repeat_val, h8v]
  have hb15_list : blocks15.val =
      [sourceState sq0, sourceState sq1, sourceState sq2, sourceState sq3,
       sourceState sq4, sourceState sq5, sourceState sq6, sourceState sq7] := by
    rw [hb15v, hb13v, hb11v, hb9v, hb7v, hb5v, hb3v, hb2v, hb0_val,
      h1, h2, h3, h4, h5, h6, h7]
    rfl
  have hb16_list : blocks16.val =
      [sourceState u1, sourceState u2, sourceState u3, sourceState u4,
       sourceState u5, sourceState u6, sourceState u7, sourceState u8] := by
    rw [hb16v, hb14v, hb12v, hb10v, hb8v, hb6v, hb4v, hb1v, hb0_val,
      h1, h2, h3, h4, h5, h6, h7]
    rfl
  refine ⟨blocks15, blocks16, ?_, ?_, ?_⟩
  · intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rw [hb15_list]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rfl
  · intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rw [hb16_list]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rfl
  · have hb1_0 : blocks1.val[0]! = sourceState u1 := by rw [hb1v, hb0_val]; rfl
    have hb4_1 : blocks4.val[1]! = sourceState u2 := by rw [hb4v, hb1v, hb0_val, h1]; rfl
    have hb6_2 : blocks6.val[2]! = sourceState u3 := by rw [hb6v, hb4v, hb1v, hb0_val, h1, h2]; rfl
    have hb8_3 : blocks8.val[3]! = sourceState u4 := by rw [hb8v, hb6v, hb4v, hb1v, hb0_val, h1, h2, h3]; rfl
    have hb10_4 : blocks10.val[4]! = sourceState u5 := by rw [hb10v, hb8v, hb6v, hb4v, hb1v, hb0_val, h1, h2, h3, h4]; rfl
    have hb12_5 : blocks12.val[5]! = sourceState u6 := by rw [hb12v, hb10v, hb8v, hb6v, hb4v, hb1v, hb0_val, h1, h2, h3, h4, h5]; rfl
    have hb14_6 : blocks14.val[6]! = sourceState u7 := by rw [hb14v, hb12v, hb10v, hb8v, hb6v, hb4v, hb1v, hb0_val, h1, h2, h3, h4, h5, h6]; rfl
    have hi0 : Array.index_usize blocks1 0#usize = ok (sourceState u1) := by
      rw [array8_index_ok_f blocks1 0#usize (by simp), show (0#usize).val = 0 from rfl, hb1_0]
    have hi1 : Array.index_usize blocks4 1#usize = ok (sourceState u2) := by
      rw [array8_index_ok_f blocks4 1#usize (by omega), h1, hb4_1]
    have hi2 : Array.index_usize blocks6 2#usize = ok (sourceState u3) := by
      rw [array8_index_ok_f blocks6 2#usize (by omega), h2, hb6_2]
    have hi3 : Array.index_usize blocks8 3#usize = ok (sourceState u4) := by
      rw [array8_index_ok_f blocks8 3#usize (by omega), h3, hb8_3]
    have hi4 : Array.index_usize blocks10 4#usize = ok (sourceState u5) := by
      rw [array8_index_ok_f blocks10 4#usize (by omega), h4, hb10_4]
    have hi5 : Array.index_usize blocks12 5#usize = ok (sourceState u6) := by
      rw [array8_index_ok_f blocks12 5#usize (by omega), h5, hb12_5]
    have hi6 : Array.index_usize blocks14 6#usize = ok (sourceState u7) := by
      rw [array8_index_ok_f blocks14 6#usize (by omega), h6, hb14_6]
    unfold transcriptQueriesProgram queriesBodyProgram
    dsimp only [blocks0, blocks1, blocks2, u0, sq0, u1, sq1, u2, sq2, u3, sq3, u4, sq4, u5, sq5, u6, sq6, u7, sq7, u8, p] at *
    simp only [eval, habsorb, hsq, hadv]
    rw [him, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hi0, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu3, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu4, result_program_ok, hi1, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu5, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu6, result_program_ok, hi2, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu7, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu8, result_program_ok, hi3, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu9, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu10, result_program_ok, hi4, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu11, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu12, result_program_ok, hi5, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu13, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu14, result_program_ok, hi6, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu15, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu16, result_program_ok]
    rw [queryCode5_eval]
    simp only [queryAnswers5, QueryReceipt5.reads, pairsAnswers5, Pair5.reads,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append]

private theorem salts_loop_const_cont_eq_f {A : Type} (_platform : I1.PlatformWord64) (H : Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (ctx : Context)
    (tag : U8) (seed : State)
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hnonce : reserved.mask_nonce = sourceState ctx.nonce)
    (hval : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()))
    (hseed : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok (Array.to_slice (sourceState seed)))
    (tail : Program Bytes State (Result A)) :
    ∀ (n : Nat) (index : Usize) (salts : alloc.vec.Vec (Array U8 32#usize)),
      index.val + n ≤ 2 ^ 18 →
      salts.val.length + n ≤ 2 ^ 18 →
      (eval H (derivePrivateSaltsLoopProgram reserved
        (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
        tag n index (.Ok salts) (fun _ => tail))).1 =
        (eval H (saltsCode ctx seed (sourceByte tag) (List.range' index.val n))).1 ++
          (eval H tail).1 := by
  intro n
  induction n with
  | zero => intro _ _ _ _; simp [derivePrivateSaltsLoopProgram, saltsCode, eval]
  | succ m ih =>
    intro index salts hidx hlen
    unfold derivePrivateSaltsLoopProgram derivePrivateSaltStepProgram
    rw [stage4_leaf_salt_queries_eq H reserved ctx tag (UScalar.cast .U32 index) seed hbind hnonce hval hseed]
    have hcast : (UScalar.cast .U32 index).val = index.val := by
      simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by change index.val < 2 ^ 32; omega)
    have hlt : salts.val.length < Usize.max := by
      have := PlatformWord.usize_max_ge
      omega
    obtain ⟨salts1, hpush, hval1⟩ :=
      I2.spec_to_ok29 (alloc.vec.Vec.push_spec salts
        (sourceState (answer H (saltFrame H ctx seed (sourceByte tag) (UScalar.cast .U32 index).val))) hlt)
    have hstep : (Std.Usize.wrapping_add index 1#usize).val = index.val + 1 :=
      PlatformWord.usize_wrapping_add_one index (by omega)
    simp only [core.result.Result.map_err, result_program_ok, hpush]
    rw [ih (Std.Usize.wrapping_add index 1#usize) salts1 (by omega) (by rw [hval1]; simp; omega)]
    rw [hstep, hcast, saltsCode_eval, saltsCode_eval]
    simp [List.range'_succ, reads, List.append_assoc]

/-- Whole Stage 8 (non-sumcheck) equality (`stage8_non_sumcheck_whole_eq`) restated WITHOUT
`FoldedLeafBytesMatchModel` or `QueriesPostStepMatchesModel`: discharged from
`folded_leaf_bytes_match_model` and `queries_post_step_matches_model` + `ArrayMapQueryWords8`. -/
theorem stage8_non_sumcheck_whole_eq_free (platform : I1.PlatformWord64)
    (hmap : ArrayMapQueryWords8) (H : Hash) (x : Public)
    (semState : State)
    (reserved : ReservedStateOnlyAttemptSecrets) (ctx : Context) (saltSeed : State)
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hnonce : reserved.mask_nonce = sourceState ctx.nonce)
    (hval : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()))
    (hseed : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok (Array.to_slice (sourceState saltSeed)))
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (hwlen : 2 ^ 18 ≤ word.val.length)
    (modelWord : Vector5 (2 ^ 18))
    (hlimbs : ∀ (j : Nat) (hj : j < 2 ^ 18) (k : Fin 8),
      (wideExactLimb word.val[j]! k).val = (modelWord ⟨j, hj⟩ k).val)
    (salts : host_commitment.PrivateSalts) (d : PModel.Input)
    (hd : ∀ u, u < 2 ^ 18 → d.payload u =
      if hu : u < 2 ^ 16 then
        (List.finRange 4).flatMap (fun s =>
          (List.finRange 8).flatMap (fun k => le (modelWord ⟨4 * u + s.val, by omega⟩ k).val 4))
      else List.replicate 128 0)
    (hsalt : PrivateSaltsMatchesModel salts d)
    (p27 p28 p29 p30 p31 : Slice U8)
    (hp27 : p27.val.length < 2 ^ 32) (hp28 : p28.val.length < 2 ^ 32)
    (hp29 : p29.val.length < 2 ^ 32) (hp30 : p30.val.length < 2 ^ 32)
    (hp31 : p31.val.length < 2 ^ 32) :
    let startAddr := (OpeningFrame5.start 2 semState).address
    let s0 := H startAddr
    let g := blockAnswers5 H s0 27 (p27.val.map sourceByte)
    let k := blockAnswers5 H g.advanced 28 (p28.val.map sourceByte)
    let b0 := blockAnswers5 H k.advanced 29 (p29.val.map sourceByte)
    let b1 := blockAnswers5 H b0.advanced 30 (p30.val.map sourceByte)
    let q := queryAnswers5 H b1.advanced (p31.val.map sourceByte)
    let rhoReads := match q.outcome with
      | .exhausted _ => []
      | .accepted _ sel => (eval H (blockCode5 sel 32 [])).1
    (eval H (transcriptNewProgram H (sourceState semState) .S2 fun tr0 =>
      transcriptBlockProgram tr0 27#u8 p27 fun r27 =>
      transcriptBlockProgram r27.2 28#u8 p28 fun r28 =>
      transcriptBlockProgram r28.2 29#u8 p29 fun r29 =>
      derivePrivateSaltsLoopProgram reserved
        (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
        114#u8 (2 ^ 18) 0#usize (.Ok (alloc.vec.Vec.new (Array U8 32#usize))) fun _ =>
      foldedLeavesProgram word salts fun leaves =>
      binaryTreeNewProgram leaves fun treeOpt =>
        match treeOpt with
        | none => .done (ok ())
        | some _ =>
          transcriptBlockProgram r29.2 30#u8 p30 fun r30 =>
          transcriptQueriesProgram r30.2 31#u8 p31 fun r31 =>
            match r31.1 with
            | .Err _ => .done (ok ())
            | .Ok _ =>
              transcriptScalarKProgram r31.2 32#u8 (Array.to_slice (Std.Array.empty U8)) fun _ =>
                .done (ok ()))).1 =
      [(startAddr, s0)] ++
      (eval H (blockCode5 s0 27 (p27.val.map sourceByte))).1 ++
      (eval H (blockCode5 g.advanced 28 (p28.val.map sourceByte))).1 ++
      (eval H (blockCode5 k.advanced 29 (p29.val.map sourceByte))).1 ++
      (eval H (saltsCode ctx saltSeed 0x72 (List.range (2 ^ 18)))).1 ++
      (eval H (foldedTreeCode6 x d 18)).1 ++
      (eval H (blockCode5 b0.advanced 30 (p30.val.map sourceByte))).1 ++
      (eval H (queryCode5 b1.advanced (p31.val.map sourceByte))).1 ++
      rhoReads := by
  dsimp only
  have h27 : (27#u8).val = 27 := rfl
  have h28 : (28#u8).val = 28 := rfl
  have h29 : (29#u8).val = 29 := rfl
  have h30 : (30#u8).val = 30 := rfl
  have htag72 : sourceByte 114#u8 = 0x72 := rfl
  have h0u : (0#usize).val = 0 := rfl
  have hpay : FoldedLeafBytesMatchModel word d :=
    folded_leaf_bytes_match_model platform word hwlen modelWord hlimbs d hd
  rw [stage8_transcript_new_queries_eq H semState]
  rw [stage8_transcript_block_queries_eq platform H _ 27#u8 p27 hp27]
  rw [stage8_transcript_block_queries_eq platform H _ 28#u8 p28 hp28]
  rw [stage8_transcript_block_queries_eq platform H _ 29#u8 p29 hp29]
  rw [salts_loop_const_cont_eq_f platform H reserved ctx 114#u8 saltSeed hbind hnonce hval hseed
    _ (2 ^ 18) 0#usize (alloc.vec.Vec.new (Array U8 32#usize)) (by rw [h0u]; omega) (by simp)]
  obtain ⟨tree, _, _, htree⟩ := stage8_folded_tree_whole_eq platform H x word salts d hpay hsalt
    (fun treeOpt =>
      match treeOpt with
      | none => .done (ok ())
      | some _ =>
        transcriptBlockProgram
          { state := sourceState (blockAnswers5 H
              (blockAnswers5 H (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address)
                (27#u8).val (p27.val.map sourceByte)).advanced
                (28#u8).val (p28.val.map sourceByte)).advanced
              (29#u8).val (p29.val.map sourceByte)).advanced, hash := H }
          30#u8 p30 fun r30 =>
        transcriptQueriesProgram r30.2 31#u8 p31 fun r31 =>
          match r31.1 with
          | .Err _ => .done (ok ())
          | .Ok _ =>
            transcriptScalarKProgram r31.2 32#u8 (Array.to_slice (Std.Array.empty U8)) fun _ =>
              .done (ok ()))
  rw [htree]
  rw [stage8_transcript_block_queries_eq platform H _ 30#u8 p30 hp30]
  obtain ⟨blocks15, blocks16, h15, h16, h31⟩ :=
    stage8_row31_queries_17_reads_with_pairs_eq platform H _ p31 hp31
      (fun r31 =>
        match r31.1 with
        | .Err _ => .done (ok ())
        | .Ok _ =>
          transcriptScalarKProgram r31.2 32#u8 (Array.to_slice (Std.Array.empty U8)) fun _ =>
            .done (ok ()))
  rw [h31]
  have hpost := queries_post_step_matches_model platform hmap H _ (p31.val.map sourceByte)
    blocks15 blocks16 h15 h16
  obtain ⟨res, trOut, hstep, hout⟩ := hpost
  rw [hstep, result_program_ok]
  rw [h27, h28, h29, h30] at hout
  rw [h27, h28, h29, h30, htag72, h0u]
  rw [show List.range' 0 (2 ^ 18) = List.range (2 ^ 18) by rw [List.range_eq_range']]
  cases hq : (queryAnswers5 H
      (blockAnswers5 H (blockAnswers5 H (blockAnswers5 H
        (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address)
          27 (p27.val.map sourceByte)).advanced
        28 (p28.val.map sourceByte)).advanced
        29 (p29.val.map sourceByte)).advanced
        30 (p30.val.map sourceByte)).advanced
      (p31.val.map sourceByte)).outcome with
  | exhausted _ =>
    rw [hq] at hout
    obtain ⟨e, rfl⟩ := hout
    simp [eval, List.append_assoc]
  | accepted _ sel =>
    rw [hq] at hout
    obtain ⟨⟨qs, rfl⟩, rfl⟩ := hout
    rw [stage8_row32_queries_eq platform H sel]
    simp [eval, List.append_assoc]

#print axioms stage5_c1_tree_whole_eq_free
#print axioms stage6_whole_eq_free
#print axioms stage8_non_sumcheck_whole_eq_free
end PTOP.R2L.Facts
end
