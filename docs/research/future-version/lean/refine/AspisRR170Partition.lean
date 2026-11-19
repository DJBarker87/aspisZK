import AspisRR170Collision
import AspisRR165TerminalEnd

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round170
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open Round154
attribute [local instance] Classical.propDecidable

/-- Collision has priority over terminal recovery. -/
def chargedTerminal (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (z : Round56.Observation) : Prop :=
  Round164.TerminalArm D z ∧ ¬ Round56.Collision iv Q z

/-- Outside recovery is charged only after the other two charges are excluded. -/
def chargedOutside (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (z : Round56.Observation) : Prop :=
  Round80.Outside2 D z ∧ ¬ Round56.Collision iv Q z ∧ ¬ Round164.TerminalArm D z

theorem charges_disjoint (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (z : Round56.Observation) :
    ¬ (Round56.Collision iv Q z ∧ chargedTerminal D iv Q z) ∧
    ¬ (Round56.Collision iv Q z ∧ chargedOutside D iv Q z) ∧
    ¬ (chargedTerminal D iv Q z ∧ chargedOutside D iv Q z) := by
  exact ⟨fun h => h.2.2 h.1,fun h => h.2.2.1 h.1,fun h => h.2.2.2 h.1.1⟩

/-- Exact event coverage and unique charge, on the consumer's own observation.
Duplicates disappear from the sum because they are already in Collision. -/
theorem events_charged_once (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q N : Nat)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (source : Round160.FreshSaltInventory T N address coord) (H : Bytes → State)
    (budget : firstReads emptyTable (eval H (erase T)).1 ≤ Q) :
    let z := run H T
    ((Round56.Collision iv Q z ∨ Round67.DuplicateHonestLeaf z ∨
      Round164.TerminalArm D z ∨ Round80.Outside2 D z) ↔
      (Round56.Collision iv Q z ∨ chargedTerminal D iv Q z ∨ chargedOutside D iv Q z)) ∧
    (if Round56.Collision iv Q z ∨ Round67.DuplicateHonestLeaf z ∨
      Round164.TerminalArm D z ∨ Round80.Outside2 D z then (1:ℚ) else 0) =
      (if Round56.Collision iv Q z then 1 else 0) +
      (if chargedTerminal D iv Q z then 1 else 0) +
      (if chargedOutside D iv Q z then 1 else 0) := by
  intro z
  have contained := duplicate_included_collision T iv Q N address coord source H budget
  change Round67.DuplicateHonestLeaf z → Round56.Collision iv Q z at contained
  by_cases col : Round56.Collision iv Q z <;>
    by_cases dup : Round67.DuplicateHonestLeaf z <;>
    by_cases term : Round164.TerminalArm D z <;>
    by_cases outside : Round80.Outside2 D z <;>
    simp_all [chargedTerminal,chargedOutside]

/-- Integration of the exact disjoint partition; this is equality, not a
union bound with an additional duplicate or honest-alias allowance. -/
theorem mass_charged_once (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q N : Nat)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (source : Round160.FreshSaltInventory T N address coord)
    (budget : ∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) :
    mass T (fun z => Round56.Collision iv Q z ∨ Round67.DuplicateHonestLeaf z ∨
      Round164.TerminalArm D z ∨ Round80.Outside2 D z) =
      mass T (Round56.Collision iv Q) + mass T (chargedTerminal D iv Q) +
      mass T (chargedOutside D iv Q) := by
  unfold mass
  rw [← lazyMean_add,← lazyMean_add]
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  rw [Round104.materialize_eval]
  have checked := (events_charged_once T D iv Q N address coord source H (budget H)).2
  by_cases hit : Round56.Collision iv Q (run H T) ∨ Round67.DuplicateHonestLeaf (run H T) ∨
      Round164.TerminalArm D (run H T) ∨ Round80.Outside2 D (run H T)
  · simpa only [if_pos hit] using checked
  · simpa only [if_neg hit] using checked

#print axioms charges_disjoint
#print axioms events_charged_once
#print axioms mass_charged_once
end AspisRR.Round170
end
