import AspisPrivacyCertificate63_69ih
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
/-- Canonical designated source address of an original three-phase rail.
This pure index function changes no execution, domain or inventory. -/
def railOperandAddress69 (H : Hash) (root : Bytes) (absorb : Nat → State → Bytes)
    (i : Nat) (phase : Fin 3) : Bytes :=
  if phase.val = 0 then
    match i with
    | 0 => root
    | n+1 => advanceInput (H (absorb n (railBefore35 H root absorb n)))
  else absorb i (railBefore35 H root absorb i)

/-- Exact original source address AND domain for every rail operand,
including both nonabsorb phases and row zero. -/
theorem rail_operand_address69 (H : Hash) (domain : Set Bytes) (root : Bytes)
    (absorb : Nat → State → Bytes) (cap : Nat)
    (domain_added : RailDomain35 H domain root absorb cap)
    (state_added : ∀ i st, stateAt56 (absorb i st) 0 = st)
    (i : Nat) (bound_added : i < cap) (phase : Fin 3) :
    railOperandAddress69 H root absorb i phase ∈ domain ∧
      stateAt56 (rawPhase36s H (absorb i (railBefore35 H root absorb i)) phase) 0 =
        H (railOperandAddress69 H root absorb i phase) := by
  by_cases absorb_added : phase.val = 0
  · simp only [railOperandAddress69,rawPhase36s,if_pos absorb_added,state_added]
    cases i with
    | zero => exact ⟨domain_added.1,rfl⟩
    | succ n => exact ⟨(domain_added.2 n (by omega)).2,rfl⟩
  · simp only [railOperandAddress69,rawPhase36s,if_neg absorb_added]
    refine ⟨(domain_added.2 i bound_added).1,?_⟩
    by_cases advance_added : phase.val = 2
    · simp only [advance_added,decide_true,phaseInput35,ite_true]
      exact advance_state_read56 _
    · simp only [advance_added,decide_false,phaseInput35]
      exact squeeze_state_read56 _
#print axioms rail_operand_address69
end PTOP.AspisPrivacyCertificate62
