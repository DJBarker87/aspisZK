-- OBSTRUCTION: arbitrary T does not select the entry root union.
import AspisRR328Scanner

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

/-- Actual roots of the calls recorded at this observation. -/
def entryRoots (node : NodeAddress) (z : Round56.Observation) : List State :=
  z.2.2.2.flatMap (fun v => (Round321.drawn node v.publicInput v.history v.call).roots)

/-- The stable observer replays T on the supplied prefix oracle. This is the
exact unconditional statement; those replayed calls need not be z's calls. -/
theorem stable_roots_replayed (node : NodeAddress)
    (T : Trace SRun (Outcome × Bool)) (z : Round56.Observation) :
    Round321.own node T (Semantics.view z) =
      entryRoots node (run (Semantics.oracle z) T) := rfl

/-- At its own full boundary the stable observer has the intended meaning. -/
theorem stable_roots_at (node : NodeAddress)
    (T : Trace SRun (Outcome × Bool)) (H : Bytes → State) :
    Round321.own node T (eval H (erase T)) = entryRoots node (run H T) :=
  Round37.produced_at T (Round321.drawn node) H

/-- One explicit source query, with its received root computed by the same
node-parametric interpreter. This is an observer diagnostic, not genNK code. -/
def rootCall (node : NodeAddress) (x : Public) (root : State) : Invocation SRun :=
  let r : SRun := ⟨[],[.ordinary (.query (.challenge root) root false false (root,[]))],none⟩
  ⟨x,Provenance.empty.history,Round320.replay node x Provenance.empty.history r,[]⟩

/-- An arbitrary T cannot identify the selected entry's prior-root union.
The two directions fail: a no-call T omits a preceding call, and a one-call T
adds a call absent from the selected observation. No cryptographic event is
claimed by this data-level counterexample. -/
theorem stable_entry_roots_obstruction (node : NodeAddress) (x : Public)
    (root : State) (inp : Input) (o : Outcome) :
    let v := rootCall node x root
    let z := submissionObservation [.call [] v.call.log v] [] [] inp true
    let empty := submissionObservation [] [] [] inp true
    let T : Trace SRun (Outcome × Bool) := .visit x v.history v.call (.done (o,true))
    (Round321.own node (.done (o,true)) (Semantics.view z) = [] ∧
      entryRoots node z = [root]) ∧
    (Round321.own node T (Semantics.view empty) = [root] ∧
      entryRoots node empty = []) ∧
    Round321.own node (.done (o,true)) (Semantics.view z) ≠ entryRoots node z ∧
    Round321.own node T (Semantics.view empty) ≠ entryRoots node empty := by
  simp [Round321.own,Round37.produced,entryRoots,rootCall,submissionObservation,
    KBlk.vis,run,Round321.drawn,Round321.drawData,Round321.receivedRoots,
    Round320.replay,SRun.erase,SEvent.erase,Provenance.empty]

/-- Root reuse for an entry can be stated directly using its actual call list.
This adds a definition without changing the stable residual. -/
def entryReused (node : NodeAddress) (coins : HonestIdeal.Coins)
    (z : Round56.Observation) : Prop :=
  RootSplit.ReusedAccept (fun _ => entryRoots node z) (Semantics.view z) coins

/-- Exact candidate-root union, with no assumption about T or its replay. -/
theorem entry_root_union (node : NodeAddress) (z : Round56.Observation) :
    RootSplit.Reused (fun _ => entryRoots node z) (Semantics.view z) ↔
      Round324.reused (Round321.drawn node) z.2.2.2 z.2.1.1.forgery := by
  simp only [RootSplit.Reused,Round324.reused,entryRoots,List.mem_flatMap]
  rfl

/-- The stable event's corrected meaning names the replayed trace explicitly. -/
theorem stable_reused_replayed (node : NodeAddress)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (z : Round56.Observation) :
    Round325.reused node T coins z ↔
      z.2.1.2 = true ∧ NewStatement (Semantics.view z) ∧
        Round324.reused (Round321.drawn node) (run (Semantics.oracle z) T).2.2.2
          z.2.1.1.forgery := by
  simp only [Round325.reused,RootSplit.ReusedAccept,RootSplit.Reused,
    Round324.reused,Round321.own,Round37.produced,List.mem_flatMap]
  rfl

#print axioms stable_roots_replayed
#print axioms stable_roots_at
#print axioms stable_entry_roots_obstruction
#print axioms entry_root_union
#print axioms stable_reused_replayed
end AspisRR.Round329
end
