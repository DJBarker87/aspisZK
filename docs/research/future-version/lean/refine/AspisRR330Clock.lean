import AspisRR329EarliestScanner

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round330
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

/-- The recorded suffix of a completed call is part of the actual full log. -/
theorem after_le {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (v : Invocation SRun) (member : v ∈ (run H T).2.2.2) :
    v.after.length ≤ (run H T).1.length := by
  induction T with
  | done o => cases member
  | ask origin a next ih =>
    have lower := ih (H a) member
    change v.after.length ≤ (run H (next (H a))).1.length + 1
    omega
  | visit x h c next ih =>
    rcases List.mem_cons.mp member with eq | tail
    · subst v; exact Nat.le_refl _
    · exact ih tail

/-- The initial completed calls persist at every later query cut. -/
theorem initial_calls_at_cut {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun))
    (f : Round72.QueryCut) (cut : f ∈ Round72.cuts H T log calls) :
    ∀ v ∈ calls, v ∈ f.beforeCalls := by
  induction T generalizing log calls with
  | done o => cases cut
  | ask origin a next ih =>
    rcases List.mem_cons.mp cut with eq | tail
    · subst f; exact fun _ m => m
    · exact ih (H a) _ calls tail
  | visit x h c next ih =>
    intro v member
    exact ih log _ cut v (List.mem_append_left _ member)

/-- Completed-call availability follows from the actual suffix lengths.
All origins, cached reads and zero-read markers are retained. -/
theorem completed_at_cut {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun))
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H T log calls)[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H T).2.2.2)
    (completed : (run H T).1.length ≤ i + v.after.length) :
    v ∈ f.beforeCalls := by
  induction T generalizing log calls i with
  | done o => simp [Round72.cuts] at cut
  | ask origin a next ih =>
    cases i with
    | zero =>
      have lower := after_le H (next (H a)) v member
      change (run H (next (H a))).1.length + 1 ≤ 0 + v.after.length at completed
      omega
    | succ i =>
      apply ih (H a) _ calls i cut member
      change (run H (next (H a))).1.length + 1 ≤ i+1+v.after.length at completed
      omega
  | visit x h c next ih =>
    rcases List.mem_cons.mp member with eq | tail
    · subst v
      exact initial_calls_at_cut H next log _ f (List.mem_of_getElem? cut) _
        (List.mem_append_right _ (List.mem_singleton_self _))
    · exact ih log _ i cut tail completed

/-- Case (a): an owning call completed by the actual cut is already available.
There is no observer trace parameter or supplied availability identification. -/
theorem genNK_completed_owner (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (genNK node tape C D decision) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D decision)).2.2.2)
    (completed : v.history.log.length + v.call.log.length ≤ i)
    (root : State) (owns : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots) :
    v ∈ f.beforeCalls ∧
      root ∈ f.beforeCalls.flatMap (fun w => (Round321.drawn node w.publicInput w.history w.call).roots) := by
  have decomposition := genNK_visit_decomposition node tape C D decision H v member
  have length := congrArg List.length decomposition
  simp only [List.length_append] at length
  have prior := completed_at_cut H (genNK node tape C D decision) [] [] i f cut
    v member (by omega)
  exact ⟨prior,List.mem_flatMap.mpr ⟨v,prior,owns⟩⟩

#print axioms after_le
#print axioms initial_calls_at_cut
#print axioms completed_at_cut
#print axioms genNK_completed_owner
end AspisRR.Round330
end
