import AspisRR325Semantics

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round325
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round320
attribute [local instance] Classical.propDecidable

/-- The retained terminal-only residual, with every observer-sensitive event parameterised. -/
def acceptedResidual (node : NodeAddress) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (iv : State) (Q : Nat) (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (z : Round56.Observation) : Prop :=
  reused node T coins z ∧ ¬ Semantics.TerminalArm node D d z ∧
    ¬ Semantics.Collision iv Q z ∧ ¬ Round67.DuplicateHonestLeaf z ∧
    ¬ Semantics.Outside2 node D z ∧ ¬ Semantics.Reuse node D z

def TerminalMissingTarget (node : NodeAddress) (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (d : Decision) (eps : ℚ) : Prop :=
  Round154.mass T (Semantics.TerminalArm node D d) ≤ eps

theorem acceptedResidual_old (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins) (z : Round56.Observation) :
    acceptedResidual Fixed.nodeAddress D AspisR33.dV_aspisR33 iv Q T coins z ↔
      Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins z := by
  obtain ⟨_,hr,ho,_,ht⟩ := Semantics.events_old D z
  simp only [acceptedResidual,Round165.TerminalOnly.Round117.acceptedResidual,
    reused_old,Semantics.Collision,Semantics.view,Round56.Collision,Round154.reused,hr,ho,ht]

theorem TerminalMissingTarget_old (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (eps : ℚ) :
    TerminalMissingTarget Fixed.nodeAddress T D AspisR33.dV_aspisR33 eps ↔
      Round165.TerminalOnly.TerminalMissingTarget T D eps := by
  have he : Semantics.TerminalArm Fixed.nodeAddress D AspisR33.dV_aspisR33 = Round164.TerminalArm D := by
    funext z
    exact propext (Semantics.events_old D z).2.2.2.2
  simp only [TerminalMissingTarget,Round165.TerminalOnly.TerminalMissingTarget,he]

/-- Pure event composition. The raw reuse alternative is displayed and is not discarded. -/
theorem reused_inclusion_with_reuse (node : NodeAddress) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (iv : State) (Q : Nat) (T : Trace SRun (Outcome × Bool))
    (coins : HonestIdeal.Coins) (z : Round56.Observation) (hit : reused node T coins z) :
    acceptedResidual node D d iv Q T coins z ∨ Semantics.TerminalArm node D d z ∨
      Semantics.Collision iv Q z ∨ Round67.DuplicateHonestLeaf z ∨
      Semantics.Outside2 node D z ∨ Semantics.Reuse node D z := by
  unfold acceptedResidual
  tauto

/-- All named residual masses stay explicit under the actual trace law. -/
theorem reused_mass_with_reuse (node : NodeAddress) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (iv : State) (Q : Nat) (T : Trace SRun (Outcome × Bool))
    (coins : HonestIdeal.Coins) :
    Round154.mass T (reused node T coins) ≤
      Round154.mass T (acceptedResidual node D d iv Q T coins) +
      Round154.mass T (Semantics.TerminalArm node D d) +
      Round154.mass T (Semantics.Collision iv Q) + Round154.mass T Round67.DuplicateHonestLeaf +
      Round154.mass T (Semantics.Outside2 node D) + Round154.mass T (Semantics.Reuse node D) := by
  unfold Round154.mass
  rw [← lazyMean_add,← lazyMean_add,← lazyMean_add,← lazyMean_add,← lazyMean_add]
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [Round104.materialize_eval]
  by_cases h : reused node T coins (run H T) <;>
    by_cases m : Semantics.TerminalArm node D d (run H T) <;>
    by_cases c : Semantics.Collision iv Q (run H T) <;>
    by_cases dup : Round67.DuplicateHonestLeaf (run H T) <;>
    by_cases o : Semantics.Outside2 node D (run H T) <;>
    by_cases r : Semantics.Reuse node D (run H T) <;>
    simp_all [acceptedResidual] <;> norm_num

#print axioms acceptedResidual_old
#print axioms TerminalMissingTarget_old
#print axioms reused_inclusion_with_reuse
#print axioms reused_mass_with_reuse
end AspisRR.Round325
end
