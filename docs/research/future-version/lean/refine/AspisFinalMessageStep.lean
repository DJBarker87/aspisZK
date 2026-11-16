import AspisFinalPublicDots
import AspisFinalMessageRead
import AspisFinalMessageAlgebra

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing
open aspis_r1_cost_probe.verifier.candidate.one_tx

/-- One actual final-message iteration. Capacity, strict decode and scalar
canonicality are all discharged before the source push is used. -/
theorem final_message_step (bytes : Slice U8) (eq : FinalEqTable)
    (it : core.ops.range.Range Usize) (d : EbyKDot) (v : AspisWideTower.WideExact)
    (he : it.end = 64#usize) (hj : it.start.val < 64)
    (bd : finalEDotBound d) (count : d.count.val = it.start.val)
    (ceq : ∀ k : Fin 64, CanonQM31 (finalEqAt eq k.val))
    (hv : AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell bytes it.start.val)) = some v) :
    ∃ it' d', final_message_at_loop.body bytes eq it d =
        Result.ok (ControlFlow.cont (it',d')) ∧
      it'.start.val = it.start.val+1 ∧ it'.end = 64#usize ∧
      finalEDotBound d' ∧ d'.count.val = it'.start.val ∧
      finalAbsEDot d' = finalAbsEDot d + v *
        algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (finalEqAt eq it.start.val)) := by
  obtain ⟨it',hi,hs,he'⟩ := Final.range_next_some it (by simpa [he] using hj)
  obtain ⟨z,hz,cz,ez⟩ := final_message_field_canonical bytes it.start hj
    (final_message_decode_bound bytes it.start.val v hv) v hv
  obtain ⟨d',hd,cd,bd',ed⟩ := final_eby_push_refines d z (finalEqAt eq it.start.val)
    bd (by omega) cz (ceq ⟨_,hj⟩)
  have hq : Array.index_usize eq it.start = Result.ok (finalEqAt eq it.start.val) := by
    simp [Array.index_usize,finalEqAt,List.getD,hj]
  refine ⟨it',d',?_,hs,he'.trans he,bd',by omega,?_⟩
  · simp [final_message_at_loop.body,hi,hz,hq,hd]
  · rw [ed,ez]

#print axioms final_message_step
end AspisRefine
