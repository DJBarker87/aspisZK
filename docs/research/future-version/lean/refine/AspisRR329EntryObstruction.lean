-- OBSTRUCTION: a real entry does not determine the free T observer.
import AspisRR329EarliestScanner

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round329
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round323 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326

open AspisRR.Round327

/-- A budget-zero campaign with one arbitrary submitted input. -/
def loneSubmit (inp : Input) : CampNK 0 1 := .submit (.done inp) (fun _ => .stop)

theorem loneSubmit_budget (node : NodeAddress) (inp : Input)
    (D : LiteralByteProtocol.Decoder) (decision : Decision) :
    AdvBudgetNK node (loneSubmit inp) D decision 0 := by
  intro tape injective H
  simp only [loneSubmit,Round318.askReadsAt,eval,List.length_nil,Nat.zero_add,Nat.le_refl]

/-- The obstruction is at a real canonical genNK submission boundary with
its actual verdict and verifier log. The free observer T can still contribute
roots absent from that entry. No accepting or collision-free event is asserted. -/
theorem first_submission_observer_obstruction (node : NodeAddress)
    (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (H : Bytes → State) (inp : Input) (x : Public) (root : State) (o : Outcome) :
    let verdict := eval H (HitMass.verifier D decision inp)
    let z := submissionObservation [] [] verdict.1 inp verdict.2
    let v := rootCall node x root
    let T : Trace SRun (Outcome × Bool) := .visit x v.history v.call (.done (o,true))
    blocks node tape (loneSubmit inp) D decision H = [.sub [] inp verdict.2 verdict.1] ∧
    AdvBudgetNK node (loneSubmit inp) D decision 0 ∧
    Round321.own node T (Semantics.view z) = [root] ∧ entryRoots node z = [] ∧
    Round321.own node T (Semantics.view z) ≠ entryRoots node z := by
  refine ⟨rfl,loneSubmit_budget node inp D decision,?_,rfl,?_⟩ <;>
    simp [Round321.own,Round37.produced,entryRoots,rootCall,submissionObservation,
      KBlk.vis,run,Round321.drawn,Round321.drawData,Round321.receivedRoots,
      Round320.replay,SRun.erase,SEvent.erase,Provenance.empty]

#print axioms loneSubmit_budget
#print axioms first_submission_observer_obstruction
end AspisRR.Round329
end
