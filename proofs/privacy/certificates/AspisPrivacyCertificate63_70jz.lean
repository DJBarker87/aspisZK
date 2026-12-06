import AspisPrivacyCertificate63_70jl
import AspisPrivacyCertificate63_70jj
import AspisPrivacyCertificate63_70jx

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed
open PTOP.ComposeWidths35P
open PTOP.ComposeFactor38P
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- The designated operand normal form for an arbitrary original
three-phase source row. The row constructor is symbolic; no recurrence is
unfolded. This supplies the common pure core for the next native step. -/
theorem raw_phase_operand70 (P : Nat) (width_added : P % 4 = 0) (H : Hash)
    (kind : Kind35) (address : Bytes) (shape_added : Shape35 P kind address)
    (offset_added : winOff56 P kind = some 0) (phase : Fin 3) (w : State)
    (window_added : w ∈ windows56 P (rawPhase36s H address phase)) :
    (phase.val = 0 ∧ w = stateAt56 address 0) ∨ (phase.val ≠ 0 ∧ w = H address) := by
  have shape := raw_phase_shape36s P H address kind shape_added phase
  rw [windows_of_kind56 P _ _ width_added shape,winOff_rawPhase56 P kind offset_added phase] at window_added
  simp only [Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton] at window_added
  by_cases zero : phase.val = 0
  · exact Or.inl ⟨zero,by simpa only [rawPhase36s,if_pos zero] using window_added⟩
  · right
    refine ⟨zero,?_⟩
    rw [rawPhase36s,if_neg zero] at window_added
    by_cases two : phase.val = 2
    · simpa only [phaseInput35,two,decide_true,ite_true,advance_state_read56] using window_added
    · simpa only [phaseInput35,two,decide_false,Bool.false_eq_true,ite_false,squeeze_state_read56] using window_added

#print axioms raw_phase_operand70
end PTOP.AspisPrivacyCertificate62
