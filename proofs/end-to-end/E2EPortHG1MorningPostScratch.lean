import E2EPortHG1MorningVerifierEarly
import AspisParserPrepareComposition

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ReplyBit

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Parser AspisRefine.Stage2
open AspisR1.OraclePortCompactDraft

abbrev PrepareWeights := Array aspis_core.field.wide_exact.WideExact 29#usize
abbrev PrepareResult := Result (core.result.Result verifier.Prepared verifier.Error × PrepareWeights)

/-- A returned scratch allocation followed by source header and scan admission
reaches the same concrete View for every continuation. No inner Prefix.parse or
cryptographic acceptance is needed. -/
theorem postScratch_view (proof : Slice U8) (admit : PackedCallerAdmitted proof)
    (scratch : alloc.vec.Vec U8)
    (allocated : aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8 = .ok (.Ok scratch)) :
    ∃ view : verifier.View, view.semantic.val.length = 13831 ∧
      ∀ (g : PrepareWeights) (next : verifier.View → PrepareResult),
        preparePackedBufferRun proof g scratch next = next view := by
  obtain ⟨shape, scan⟩ := admit
  have length := packed_header_length proof shape
  obtain ⟨so, yo, back, splitRun, semanticLength, y1Length, _, _, joinRun⟩ :=
    packed_buffer_join scratch (filled_scratch_length scratch allocated)
  obtain ⟨semanticRead, y1Read⟩ := packed_reads proof (by omega)
  obtain ⟨semantic, expandSemantic, semanticWidth, _⟩ :=
    expand_semantic_result (byteSlice proof 16 7015) so (byteSlice_length _ _ _ (by omega))
      semanticLength
  obtain ⟨y1, expandY1, _⟩ :=
    expand_values_result (byteSlice proof 7031 464) yo 29
      (byteSlice_length _ _ _ (by omega)) y1Length
  obtain ⟨_, y1Width⟩ := packed_expansion_output_lengths proof _ _ so yo semantic y1
    length semanticRead y1Read semanticLength y1Length expandSemantic expandY1
  obtain ⟨view, viewRun, viewSemantic, _⟩ := wide_view_result proof semantic y1 length
    ((canonical_scan_iff codecFact_M31_accepts codecFact_QM31_accepts_prefix
      codecFact_WideExact_accepts_exact proof length).mp scan)
  have indexRun := joinRun semantic y1 semanticWidth y1Width
  refine ⟨view, viewSemantic ▸ semanticWidth, ?_⟩
  intro g next
  unfold packedSemanticRead at semanticRead
  unfold packedY1Read at y1Read
  simp only [offset_y1, offset_inactive, bind_ok] at semanticRead y1Read
  unfold preparePackedBufferRun
  simp only [lift, bind_ok, uncurry, alloc.vec.Vec.deref_mut] at splitRun indexRun ⊢
  rw [splitRun]
  simp only [bind_ok, uncurry]
  rw [offset_y1]
  simp only [bind_ok]
  rw [semanticRead]
  simp only [bind_ok]
  rw [expandSemantic]
  simp only [bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [offset_inactive]
  simp only [bind_ok]
  rw [y1Read]
  simp only [bind_ok]
  rw [expandY1]
  simp only [bind_ok, uncurry]
  rw [indexRun.1]
  simp only [bind_ok]
  rw [indexRun.2]
  simp only [bind_ok]
  rw [viewRun]
  simp only [bind_ok]

/-- On the admitted path the actual preparation source has no intervening
abort between the returned allocation and the View continuation. -/
theorem prepare_packed_postScratch (proof : Slice U8) (admit : PackedCallerAdmitted proof)
    (scratch : alloc.vec.Vec U8)
    (allocated : aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8 = .ok (.Ok scratch)) :
    ∃ view : verifier.View, view.semantic.val.length = 13831 ∧
      ∀ (H : Oracle) (pub : Join.Public) (hook : verifier.candidate.one_tx.Hook) (g : PrepareWeights),
        verifier.candidate.one_tx.prepare_packed (dig H) pub proof () hook g =
          preparePackedView (dig H) pub () hook g view := by
  obtain ⟨view, length, cut⟩ := postScratch_view proof admit scratch allocated
  refine ⟨view, length, ?_⟩
  intro H pub hook g
  rw [prepare_packed_stages, allocated]
  simpa only [bind_ok] using cut g (preparePackedView (dig H) pub () hook g)

#print axioms postScratch_view
#print axioms prepare_packed_postScratch
end AspisE2E.PortH.G1.ReplyBit
