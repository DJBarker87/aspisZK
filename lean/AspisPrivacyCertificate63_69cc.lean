import AspisPrivacyCertificate63_69cb

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeObligations26P
open PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic27P PTOP.ComposeReadback50P
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Scalar encoding core. The ADDED antecedent is a width divisibility fact. -/
theorem fixed_payload_aligned69 {n : Nat} (p : {b : Bytes // b.length = n})
    (width_added : n % 4 = 0) : p.val.length % 4 = 0 := by
  rw [p.property]
  exact width_added

/-- Actual arithmetic receipts at a publishing stage have aligned payloads.
The sole ADDED fact is the reached Stage27 record. -/
theorem stage_rows_aligned69 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : Publication) (stage_added : Stage27 H s d pub) :
    ∀ z ∈ (body27 H s d).2.priorResult.rows, z.payload.length % 4 = 0 := by
  obtain ⟨path_added,_,circle_added⟩ := body_sumcheck26 H s d
    stage_added.ready stage_added.sem stage_added.sc stage_added.circ
    stage_added.accepted stage_added.semantic stage_added.body_cut stage_added.sumcheck stage_added.circle
  intro z member_added
  simp only [Result4.rows,stage_added.sumcheck,stage_added.circle,Option.map_some,
    Option.getD_some,List.mem_append] at member_added
  rcases member_added with sumcheck_added | member_added
  · rw [(sumcheck_row_shapes35 _ _ _ _ _ _ _ _ _ path_added z sumcheck_added).2.2.2]
  · rw [circle_added] at member_added
    rcases circle_row_shapes35 _ _ _ _ _ z member_added with ⟨_,width_added⟩ | ⟨_,width_added⟩ <;>
      rw [width_added]

#print axioms fixed_payload_aligned69
#print axioms stage_rows_aligned69
end PTOP.AspisPrivacyCertificate62
