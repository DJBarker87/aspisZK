import AspisPrivacyCertificate63_69cd

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeObligations26P
open PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic27P PTOP.ComposeReadback50P
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Every record of a native publishing stage has aligned payload bytes.
All assembly and component suppliers are discharged. ADDED facts are stage
membership and its original variant only. -/
theorem stage_records_aligned69 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : Publication) (stage_added : Stage27 H s d pub) (variant_added : d.variant = 2) :
    ∀ r ∈ pub.records, r.payload.length % 4 = 0 := by
  obtain ⟨first_added,second_added,query_added⟩ := stage_opening_aligned69 H s d pub stage_added variant_added
  have prefix_added := six_row14_bytes26 H s d stage_added.ready stage_added.sem
    stage_added.accepted stage_added.semantic
  rw [stage_added.publication]
  exact assembled_payload_aligned69 _ _ _ _ prefix_added
    (by rw [semantic_wide_width35]) (stage_rows_aligned69 H s d pub stage_added)
    first_added second_added query_added

/-- Every actual publishing call has aligned record payloads. The ADDED
fact is the observed native publication branch; stage and variant supplied. -/
theorem native_records_aligned69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (k : Nat) (pub : Publication)
    (published_added : (eval (PTOP.ComposeSeparation36sP.nativeLabelHash36s H)
      (PTOP.ComposeFactor33P.guarded33 s store)).2.outcome = .published k pub) :
    ∀ r ∈ pub.records, r.payload.length % 4 = 0 := by
  obtain ⟨precheck_added,target,_,⟨stage_added⟩⟩ := native_published_stage63 s store H k pub published_added
  exact stage_records_aligned69 H _ _ pub stage_added
    (of_decide_eq_true (Bool.and_eq_true_iff.mp precheck_added).1)

/-- Reconstructed semantic payload alignment follows from literal record
alignment, including the separately reconstructed root and empty rows. -/
theorem semantic_payload_aligned69 (g : GamePublication)
    (records_added : ∀ r ∈ g.pub.records, r.payload.length % 4 = 0) (row : Nat) :
    (semanticPayload10 g row).2.length % 4 = 0 := by
  unfold semanticPayload10
  split_ifs <;> dsimp only
  all_goals first | exact lookup_payload_aligned69 g records_added row | simp [bytes_length]

#print axioms stage_records_aligned69
#print axioms native_records_aligned69
#print axioms semantic_payload_aligned69
end PTOP.AspisPrivacyCertificate62
