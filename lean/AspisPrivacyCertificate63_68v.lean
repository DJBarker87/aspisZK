import AspisPrivacyCertificate63_68u

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Every native statement-labelled address is the shared statement. -/
theorem native_statement_address68 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (a : (Occurrence33 × Bytes) × State)
    (read_added : a ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1)
    (statement_added : (callSite36s a.1.1).2 = .statement) : a.1.2 = s.publicInput.pubBytes := by
  have block_added : a.1.1.2.1 = .statement := statement_block68 _ _ statement_added
  obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store a read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · rcases labelled_prelude_paths36s H _ (attemptData7 (backbone21 s).data a.1.1.1 target)
        s.publicInput a prelude_added with ⟨_,addr_added⟩ | ⟨sec,_,role_added,_⟩ | ⟨q,material_added⟩
    · exact addr_added
    · have impossible_added : Block33.precommit = .statement :=
        (congrArg (fun r : Occurrence33 => r.2.1) role_added).symm.trans block_added
      cases impossible_added
    · obtain ⟨i,bound_added,_⟩ := labelled_material_slot36s H _ _ _ _ _ _ a material_added
      simp only [block_added,materialBlockReads36s,materialBlockReadsAt36s,materialBlockShape36s] at bound_added
      change i < 0 at bound_added
      omega
  · have blocks_added := labelled_after_block36s H s _ target a after_added
    simp only [block_added,reduceCtorEq,or_self] at blocks_added

#print axioms native_statement_address68
end PTOP.AspisPrivacyCertificate62
