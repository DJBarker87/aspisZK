import E2EHarvestRichSharedBegin
import E2EHarvestRichCoefficients
import E2EHarvestRichStrictFrames
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep


open AspisE2E.PortH.G1.ReplyBit AspisRefine.SemanticTranscript
open AspisE2E.PortH.G1.Labelled


open AspisRefine.Semantic

/-- A failed boundary is an ordinary wire rejection. No outer stop is
possible on the admitted coefficient, sampler or evaluation path. -/
theorem shared_round (H K : Oracle) (p : r1_wire.Prefix) (valid : StrictFrames p)
    (start : State) (both : recordAgreement H K p start)
    (t : T) (a : Array aspis_core.field.QM31 10#usize) (r : aspis_core.field.QM31)
    (i : Usize) (small : i.val < 10) (order : alignedAt H p start (15+i.val) t) :
    (∃ err, r1_semantic.semantic_round (dig H) p t a r i = .ok (.Err err) ∧
      r1_semantic.semantic_round (dig K) p t a r i = .ok (.Err err)) ∨
    (∃ value alpha out, r1_semantic.semantic_round (dig H) p t a r i =
      .ok (.Ok (value,alpha,out)) ∧ r1_semantic.semantic_round (dig K) p t a r i = .ok (.Ok (value,alpha,out)) ∧
      alignedAt H p start (16+i.val) out) := by
  let row := U8.wrapping_add 15#u8 (UScalar.cast .U8 i)
  have rowEq : row.val = 15+i.val := semantic_round_row i small
  have same : t.next_row = row := by apply UScalar.val_eq_imp; exact order.1.trans rowEq.symm
  obtain ⟨coeffs,decode,canon⟩ := coefficients_return p valid row (by omega) (by omega)
  obtain ⟨boundary,hb,_⟩ := semantic_boundary_refines coeffs
  unfold r1_semantic.semantic_round
  simp only [lift,bind_tc_eq,bind_ok]
  rw [validated_record_in_bounds p row (by omega)]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,decode,hb,Parser.qm31_ne_result]
  by_cases bad : decide (boundary ≠ r) = true
  · simp only [bad,ite_true]
    exact .inl ⟨_,rfl,rfl⟩
  obtain ⟨q,out,sampled,twin,step⟩ := shared_transition H K p start both t row
    (by rw [rowEq]; exact order) (by omega)
  rw [show row.val+1 = 16+i.val by omega] at step
  have cq := (semantic_success_value H t out _ q sampled).1
  obtain ⟨updated,write,atSlot⟩ := state_array_update a i q (by scalar_tac)
  have slot : CanonQM31 (arrayAt updated ⟨i.val,small⟩) := by
    rw [atSlot]
    simpa using cq
  obtain ⟨value,read,_⟩ := semantic_value_refines coeffs updated i small canon slot
  simp only [bad,ite_false,sampled,twin,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_eq,write,read]
  exact .inr ⟨value,updated,out,rfl,rfl,step⟩

#print axioms shared_round
end AspisRefine.Messages
