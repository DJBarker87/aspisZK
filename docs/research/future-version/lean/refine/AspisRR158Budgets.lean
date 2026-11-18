import AspisRR158Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round158
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

abbrev histories_agree := Round157.histories_agree

theorem budget (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    firstReads emptyTable (eval H (erase (campaign input D))).1 ≤ 2*Round89.cellCount 18+1264 := by
  have cap0 := (Round157.call_provider.2 0 Round155.fixedPublic (firstHistory H) H).2.2
  have cap1 := (Round157.call_provider.2 0 Round155.fixedPublic (nextHistory H) H).2.2
  rw [complete_agrees H _ (histories_agree H).1] at cap0
  rw [complete_agrees H _ (histories_agree H).2] at cap1
  have verifier := AspisR33.verifier_issued D (outcome input (secondTrack H).2.1 (H probe)).forgery.stored H
    (outcome input (secondTrack H).2.1 (H probe)).forgery.statement (outcome input (secondTrack H).2.1 (H probe)).forgery.proof
  change (eval H (terminal input D H)).1.length ≤ 1111 at verifier
  apply (VerifierCallBudget.firstReads_le_length _ _).trans
  rw [← run_projection,(actual input D H).1]
  simp only [firstTrack,secondTrack,Round157.firstTrack,Round157.secondTrack,track_eval,List.length_append,List.length_cons]
  simp only [firstHistory,nextHistory] at cap0 cap1
  omega

theorem samplerTotal (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H (campaign input D) = 2 := by
  rw [shape]
  unfold Round75.samplerReads
  simp only [Round72.cuts,List.filter_cons,decide_true,ite_true,List.length_cons]
  rw [Round155.sampler_count]
  simp only [show VisitTrace.Origin.simulator ≠ .sampler from by decide,ite_false,zero_add,
    Round72.cuts,List.filter_cons,decide_true,ite_true,List.length_cons]
  rw [Round155.sampler_count]
  simp only [show VisitTrace.Origin.simulator ≠ .sampler from by decide,ite_false,zero_add,
    Round72.cuts,List.filter_cons,show VisitTrace.Origin.adversary ≠ .sampler from by decide,
    decide_false,Bool.false_eq_true,ite_false,Round155.finish_sampler,List.length_nil,
    Nat.zero_add,Nat.reduceAdd]

theorem ownerBound (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (j : Nat)
    (f : Round72.QueryCut) (s : Round105.Selection)
    (hit : (Round72.cuts H (campaign input D) [] [])[j]? = some f)
    (_selected : Round110.selector (Round105.prefixOfCut f) = some s) :
    Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ 1 := by
  obtain ⟨tail,split⟩ := (Round72.cut_prefix H (campaign input D) [] [] f (List.mem_of_getElem? hit)).2
  have whole : (run H (campaign input D)).2.2.2 = f.beforeCalls ++ tail := by simpa using split
  have structuredVisits : Round69.StructuredVisits H (campaign input D) := by
    apply Round69.structured_seq H _ _ (Round69.structured_game H
      (Round155.sample Round155.fixedPublic) callCode Round157.call_classified.1.1.2
      Round155.tape Round155.tape (adv input) 0 [] [] 0 ⟨emptyTable,[],[]⟩
      (by intro a v h; cases h))
    apply Round69.structured_lift; trivial
  apply Round156.k_le_one _ (Round156.instance_prefix _ tail (by rw [← whole]; exact (honest input D H).2))
  intro v mem
  apply Round69.structured_member H (campaign input D) structuredVisits v
  rw [whole]
  exact List.mem_append_left _ mem

/-- The new hash budget is attained on every oracle, including cache hits. -/
theorem hashBudget (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    1 ≤ (eval H (erase (campaign input D))).2.1.hashCalls ∧
    (eval H (erase (campaign input D))).2.1.hashCalls ≤ 1 := by
  rw [hash_calls]
  exact ⟨le_refl _,le_refl _⟩

#print axioms budget
#print axioms samplerTotal
#print axioms ownerBound
#print axioms hashBudget
end AspisRR.Round158
end
