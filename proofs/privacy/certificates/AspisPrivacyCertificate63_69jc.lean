import AspisPrivacyCertificate63_69ja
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
/-- The original opening rail operand is exactly its start or a bounded
row point, carrying the predecessor site determined by the consumer. -/
theorem opening_operand_point69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : OpeningRowPoint36s H s store domain) :
    ∃ q : OpeningSlotPoint36s H s store domain,
      openingSlotAddress36s q = railOperandAddress69 H
        (OpeningFrame5.start s.variant p.rail.source.semanticState).address
        (openingRail35 p.rail.messages) p.row p.phase ∧
      openingSlotSite36s q = openingOperandSite69 p.rail.source.attempt p.row p.phase ∧
      (q = .start p.rail.source ∨ ∃ r, q = .tail (.row r)) := by
  rw [rail_operand_phase69]
  by_cases absorb_added : p.phase.val = 0
  · rw [if_pos absorb_added]
    cases row_added : p.row with
    | zero =>
      exact ⟨.start p.rail.source,rfl,by simp only [openingSlotSite36s,openingOperandSite69,
        absorb_added,ite_true,row_added],Or.inl rfl⟩
    | succ n =>
      let q : OpeningRowPoint36s H s store domain := ⟨p.rail,n,by have := p.bound; omega,⟨2,by omega⟩⟩
      refine ⟨.tail (.row q),rfl,?_,Or.inr ⟨q,rfl⟩⟩
      simp only [openingSlotSite36s,openingTailSite36s,openingRowSite36s,openingOperandSite69,
        absorb_added,ite_true,row_added,q]
  · rw [if_neg absorb_added]
    let q : OpeningRowPoint36s H s store domain := ⟨p.rail,p.row,p.bound,⟨0,by omega⟩⟩
    refine ⟨.tail (.row q),rfl,?_,Or.inr ⟨q,rfl⟩⟩
    simp only [openingSlotSite36s,openingTailSite36s,openingRowSite36s,openingOperandSite69,
      absorb_added,ite_false,q]
#print axioms opening_operand_point69
end PTOP.AspisPrivacyCertificate62
