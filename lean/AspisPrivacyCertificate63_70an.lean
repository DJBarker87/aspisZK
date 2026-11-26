import AspisPrivacyCertificate63_70am

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The literal predecessor of each rail phase: root or previous advance
for an absorb, and the current absorb for either squeeze or advance. -/
def railOperandAddress70 (H : Hash) (root : Bytes) (absorb : Nat → State → Bytes)
    (row : Nat) (phase : Fin 3) : Bytes :=
  if phase.val = 0 then
    match row with
    | 0 => root
    | n+1 => advanceInput (H (absorb n (railBefore35 H root absorb n)))
  else absorb row (railBefore35 H root absorb row)

/-- Exact symbolic rail dependency, preserving the original source address
rather than an existential answer witness. ADDED domain/state-read facts are
the ordinary generic rail contract; no collision or output premise occurs. -/
theorem rail_operand70 (H : Hash) (domain : Set Bytes) (root : Bytes)
    (absorb : Nat → State → Bytes) (cap : Nat)
    (domain_added : RailDomain35 H domain root absorb cap)
    (state_added : ∀ row state, stateAt56 (absorb row state) 0 = state)
    (row : Nat) (bound_added : row < cap) (phase : Fin 3) :
    railOperandAddress70 H root absorb row phase ∈ domain ∧
      stateAt56 (rawPhase36s H (absorb row (railBefore35 H root absorb row)) phase) 0 =
        H (railOperandAddress70 H root absorb row phase) := by
  by_cases zero_added : phase.val = 0
  · cases row with
    | zero =>
      constructor
      · simpa only [railOperandAddress70,if_pos zero_added] using domain_added.1
      · simp only [railOperandAddress70,rawPhase36s,if_pos zero_added,state_added,railBefore35]
    | succ n =>
      constructor
      · simpa only [railOperandAddress70,if_pos zero_added] using (domain_added.2 n (by omega)).2
      · simp only [railOperandAddress70,rawPhase36s,if_pos zero_added,state_added,railBefore35]
  · constructor
    · simpa only [railOperandAddress70,if_neg zero_added] using (domain_added.2 row bound_added).1
    · simp only [railOperandAddress70,rawPhase36s,if_neg zero_added]
      by_cases two_added : phase.val = 2
      · simp only [phaseInput35,two_added,decide_true,ite_true]
        exact advance_state_read56 _
      · simp only [phaseInput35,two_added,decide_false,Bool.false_eq_true,ite_false]
        exact squeeze_state_read56 _

#print axioms rail_operand70
end PTOP.AspisPrivacyCertificate62
