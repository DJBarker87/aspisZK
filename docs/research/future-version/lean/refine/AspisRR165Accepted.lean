import AspisRR162End
import AspisRR164Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round165
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open AspisOneTx OraclePortAllSelectedRecoveryC6
attribute [local instance] Classical.propDecidable


open Round154


/-- Acceptance is an event intersection on the unchanged observation. -/
def AcceptedMissing (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) : Prop :=
  z.2.1.2 = true ∧ Round64.MissingLabelSHA2 D z

def AcceptedMissingTarget (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (eps : ℚ) : Prop :=
  mass T (AcceptedMissing D) ≤ eps

def AverageAcceptedMissingTarget {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (T : Tape → Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (eps : ℚ) : Prop :=
  averageMass T (fun _ => AcceptedMissing D) ≤ eps

/-- The terminal arm already records acceptance; only the stored arm changes. -/
theorem accepted_missing_arms (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) :
    AcceptedMissing D z ↔
      (z.2.1.2 = true ∧ Round56.MissingLabelSHA D z) ∨ Round164.TerminalArm D z := by
  constructor
  · rintro ⟨a,m | t⟩
    · exact Or.inl ⟨a,m⟩
    · exact Or.inr t
  · rintro (⟨a,m⟩ | t)
    · exact ⟨a,Or.inl m⟩
    · obtain ⟨p,q,kind,k,v,id,tree,candidate,built,preimage⟩ := t
      exact ⟨preimage.1,Or.inr ⟨p,q,kind,k,v,id,tree,candidate,built,preimage⟩⟩

/-- Exact residual with the corrected missing event. All other exclusions,
including the original raw Reuse exclusion, retain their definitions. -/
def acceptedResidual (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (z : Round56.Observation) : Prop :=
  reused T coins z ∧ ¬ AcceptedMissing D z ∧ ¬ Round56.Collision iv Q z ∧
    ¬ Round67.DuplicateHonestLeaf z ∧ ¬ Round80.Outside2 D z ∧ ¬ Round56.Reuse D z

/-- ReusedAccept supplies acceptance, so the residual itself is unchanged. -/
theorem residual_eq (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins) :
    acceptedResidual D iv Q T coins = Round117.acceptedResidual D iv Q T coins := by
  funext z
  apply propext
  constructor
  · rintro ⟨a,m,c,d,o,r⟩
    exact ⟨a,(fun h => m ⟨a.1,h⟩),c,d,o,r⟩
  · rintro ⟨a,m,c,d,o,r⟩
    exact ⟨a,(fun h => m h.2),c,d,o,r⟩

/-- Pointwise consumer inclusion, before probability integration. No
submission or issued-query condition is imposed on the adversary. -/
theorem reused_inclusion (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (z : Round56.Observation) (a : reused T coins z) :
    Round117.acceptedResidual D iv Q T coins z ∨ AcceptedMissing D z ∨
      Round56.Collision iv Q z ∨ Round67.DuplicateHonestLeaf z ∨
      Round80.Outside2 D z ∨ Round162.AcceptedReuse D z := by
  by_cases m : Round64.MissingLabelSHA2 D z
  · exact Or.inr (Or.inl ⟨a.1,m⟩)
  by_cases c : Round56.Collision iv Q z
  · exact Or.inr (Or.inr (Or.inl c))
  by_cases d : Round67.DuplicateHonestLeaf z
  · exact Or.inr (Or.inr (Or.inr (Or.inl d)))
  by_cases o : Round80.Outside2 D z
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl o))))
  by_cases r : Round56.Reuse D z
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a.1,r⟩))))
  exact Or.inl ⟨a,m,c,d,o,r⟩

/-- The terminal arm still has its actual verifier-origin window. -/
theorem terminal_included (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (arm : Round164.TerminalArm D z) :
    AcceptedMissing D z ∧ ∃ id, Round133.HiddenLabelQuery (Round133.terminalReads D z)
      (fun _ => Round133.honestFor z id) (fun _ => Round132.shownFor z.2.2.2 id) := by
  exact ⟨(accepted_missing_arms D z).mpr (Or.inr arm),
    Round133.semantic_preimage_included D z arm⟩

#print axioms accepted_missing_arms
#print axioms residual_eq
#print axioms reused_inclusion
#print axioms terminal_included
end AspisRR.Round165
end
