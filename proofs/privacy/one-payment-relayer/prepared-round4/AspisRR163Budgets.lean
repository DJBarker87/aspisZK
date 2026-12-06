import AspisRR163Inventory
import AspisRR163BudgetArithmeticS7
import AspisRR163BudgetTraceS7Core
import AspisRR163Owner

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] campaign sample inputs readAll callCode Round89.cellCount

abbrev Q : Nat := 2*Round89.cellCount 18+1264+2*L
abbrev Q_S : Nat := 2*(L+1)

theorem numerical_Q : Q = 1574126 := by
  unfold Q
  rw [Round155.count18]
  rfl

#check numerical_Q

theorem sampleLog_length (H : Bytes → State) (a : Nat) : (sampleLog H a).length = L+1 := by
  simpa only [sample_eval,sampleLog] using sample_length H a

#check sampleLog_length

theorem budget (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    firstReads emptyTable (eval H (erase (campaign input D))).1 ≤ Q := by
  have cap0 := (call_provider.2 0 Round155.fixedPublic (firstHistory H) H).2.2
  have cap1 := (call_provider.2 0 Round155.fixedPublic (nextHistory H) H).2.2
  rw [complete_agrees H _ (histories_agree H).1] at cap0
  rw [complete_agrees H _ (histories_agree H).2] at cap1
  have verifier := AspisR33.verifier_issued D (outcome input (secondTrack H).2.1 (H probe)).forgery.stored H
    (outcome input (secondTrack H).2.1 (H probe)).forgery.statement (outcome input (secondTrack H).2.1 (H probe)).forgery.proof
  change (eval H (terminal input D H)).1.length ≤ 1111 at verifier
  exact Round163BudgetTraceS7Core.budget_of_trace H (campaign input D)
    (sampleLog H 0) (firstTrack H).1 (sampleLog H 1) (secondTrack H).1
    (eval H (terminal input D H)).1 (probe,H probe) (Round89.cellCount 18) L
    (actual input D H).1 (sampleLog_length H 0) (sampleLog_length H 1)
    (by simpa only [firstTrack,track_eval] using cap0)
    (by simpa only [secondTrack,track_eval] using cap1) verifier

#check budget

theorem samplerTotal (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H (campaign input D) = Q_S := by
  simpa only [campaign,VisitTrace.experiment,adv,
    Round163CampaignS7Core.twoCallTrace,Round163CampaignS7Core.adv,
    Round154.Toy.finish_eq,Q_S] using
    Round163BudgetTraceS7Core.sampler_of_two_calls sample callCode
      (fun input => AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)
      initial probe (Round155.fallback Round155.fixedPublic) input H Round155.fixedPublic
      (sampleLog H) (sampled H) (sampled_eval H) L (sampleLog_length H)

#check samplerTotal

theorem actual_structured (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (v : Invocation SRun) (mem : v ∈ (run H (campaign input D)).2.2.2) :
    Round68.RunSavesStructured v.call.privateRun := by
  rw [(actual input D H).2.2] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · have old := call_classified.1.1.2 0 Round155.fixedPublic (firstHistory H) H
    rw [complete_agrees H _ (histories_agree H).1] at old
    simpa only [firstTrack,track_eval] using old
  · have old := call_classified.1.1.2 0 Round155.fixedPublic (nextHistory H) H
    rw [complete_agrees H _ (histories_agree H).2] at old
    simpa only [secondTrack,track_eval] using old

#check actual_structured

theorem ownerBound (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (j : Nat)
    (f : Round72.QueryCut) (s : Round105.Selection)
    (hit : (Round72.cuts H (campaign input D) [] [])[j]? = some f)
    (_selected : Round110.selector (Round105.prefixOfCut f) = some s) :
    Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ 1 := by
  exact trace_owner_bound H (campaign input D) (honest input D H).2
    (actual_structured input D H) f (List.mem_of_getElem? hit) s.owner.2.1

#check ownerBound

/-- The new hash budget is attained on every oracle, including cache hits. -/
theorem hashBudget (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    1 ≤ (eval H (erase (campaign input D))).2.1.hashCalls ∧
    (eval H (erase (campaign input D))).2.1.hashCalls ≤ 1 := by
  rw [hash_calls]
  exact ⟨le_refl _,le_refl _⟩

#print axioms numerical_Q
#print axioms sampleLog_length
#print axioms budget
#print axioms samplerTotal
#print axioms actual_structured
#print axioms ownerBound
#print axioms hashBudget
end AspisRR.Round163
end
