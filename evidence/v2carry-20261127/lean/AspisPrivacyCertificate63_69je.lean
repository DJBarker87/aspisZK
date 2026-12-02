import AspisPrivacyCertificate63_69jc
import AspisPrivacyCertificate63_69jd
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
/-- Exact original opening operand label at every actual native read. -/
theorem native_opening_operand_site69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (safe_added : ¬sourceBad35 s store cut tape sigma)
    (p : OpeningRowPoint36s (sourceHash35 s store cut tape sigma) s store (sourceWhole35 s store cut tape sigma))
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (address_added : e.1.2 = railOperandAddress69 (sourceHash35 s store cut tape sigma)
      (OpeningFrame5.start s.variant p.rail.source.semanticState).address
      (openingRail35 p.rail.messages) p.row p.phase) :
    callSite36s e.1.1 = openingOperandSite69 p.rail.source.attempt p.row p.phase := by
  obtain ⟨q,qa,qs,cases_added⟩ := opening_operand_point69 p
  have point_added : e.1.2 = openingSlotAddress36s q := address_added.trans qa.symm
  rcases cases_added with rfl | ⟨r,rfl⟩
  · exact (native_opening_start_read_site69 s store cut tape sigma guard_added precheck_added c2width_added
      safe_added p.rail.source e read_added point_added).trans qs
  · exact (native_opening_row_read_site69 s store cut tape sigma guard_added precheck_added c2width_added
      safe_added r e read_added point_added).trans qs

/-- Every designated forest predecessor site is nonbinding. -/
theorem opening_operand_site_nonbinding69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : OpeningRowPoint36s H s store domain) :
    (openingOperandSite69 p.rail.source.attempt p.row p.phase).2 ≠ .poolBinding := by
  simp only [openingOperandSite69]
  split_ifs <;> cases p.row <;> exact Site33.noConfusion

#print axioms native_opening_operand_site69
#print axioms opening_operand_site_nonbinding69
end PTOP.AspisPrivacyCertificate62
