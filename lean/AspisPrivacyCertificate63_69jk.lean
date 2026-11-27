import AspisPrivacyCertificate63_69ji
import AspisPrivacyCertificate63_69jj
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Exact original prefix semantic operand label at every actual native read. -/
theorem native_semantic_operand_site69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (safe_added : ¬sourceBad35 s store cut tape sigma)
    (p : SemanticRail36s (sourceHash35 s store cut tape sigma) s store (sourceWhole35 s store cut tape sigma))
    (row : Nat) (bound_added : row < p.cap) (prefix_added : row < 15) (phase : Fin 3)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (address_added : e.1.2 = railOperandAddress69 (sourceHash35 s store cut tape sigma)
      (semanticRoot36s p)
      (semanticRail35 p.messages) row phase) :
    callSite36s e.1.1 = semanticOperandSite69 p.attempt row phase := by
  rw [rail_operand_phase69] at address_added
  by_cases phase_added : phase.val = 0
  · rw [if_pos phase_added] at address_added
    cases row_added : row with
    | zero =>
      simp only [row_added] at address_added
      simpa only [semanticOperandSite69,phase_added,ite_true,row_added] using
        native_semantic_start_read_site69 s store cut tape sigma guard_added precheck_added c2width_added
          safe_added p e read_added address_added
    | succ n =>
      simp only [row_added] at address_added
      simpa only [semanticOperandSite69,phase_added,ite_true,row_added] using
        native_semantic_row_read_site69 s store cut tape sigma guard_added precheck_added c2width_added
          safe_added p n (by omega) (by omega) ⟨2,by omega⟩ e read_added address_added
  · rw [if_neg phase_added] at address_added
    simpa only [semanticOperandSite69,phase_added,ite_false] using
      native_semantic_row_read_site69 s store cut tape sigma guard_added precheck_added c2width_added
        safe_added p row bound_added prefix_added ⟨0,by omega⟩ e read_added address_added

/-- Every designated semantic predecessor site is nonbinding. -/
theorem semantic_operand_site_nonbinding69 (attempt row : Nat) (phase : Fin 3) :
    (semanticOperandSite69 attempt row phase).2 ≠ .poolBinding := by
  simp only [semanticOperandSite69]
  split_ifs <;> cases row <;> exact Site33.noConfusion

#print axioms native_semantic_operand_site69
#print axioms semantic_operand_site_nonbinding69
end PTOP.AspisPrivacyCertificate62
