import AspisPrivacyCertificate63_69hg
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Actual material membership attaches to the complete native history
at every original source entry. No offset or comparison premise is added. -/
theorem native_material_member69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (precheck_added : publicPrecheck21 s0 = true)
    (entry_added : SourceEntry36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (material33 entry_added.attempt
        (sourceEntryData36s _ _ _ entry_added).encoder (sourceEntryData36s _ _ _ entry_added).witness
        (entryContext35 _ (sourceEntryData36s _ _ _ entry_added) s0.publicInput entry_added.entry)
        entry_added.entry.sec entry_added.entry.nextStore)).1) :
    e ∈ nativeHistory68 s0 store x u := by
  obtain ⟨before,header,after,segment_added,_,_⟩ := native_reached_material_segment69 s0 store x u
    entry_added.attempt entry_added.target precheck_added entry_added.reached entry_added.entry
  rw [segment_added]
  exact List.mem_append_left _ (List.mem_append_right _ read_added)
#print axioms native_material_member69
end PTOP.AspisPrivacyCertificate62
