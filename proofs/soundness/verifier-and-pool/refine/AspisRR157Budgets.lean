import AspisRR157Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

theorem histories_agree (H : Bytes → State) :
    TableAgrees H (firstHistory H).table ∧ TableAgrees H (nextHistory H).table := by
  have first : TableAgrees H (firstHistory H).table := Round155.sampled_agrees H
  have tracked := track_agrees H (callCode 0 Round155.fixedPublic (firstHistory H)) (firstHistory H) first
  exact ⟨first,agrees_put H _ tracked []⟩

theorem budget (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    firstReads emptyTable (eval H (erase (campaign D))).1 ≤ 2*Round89.cellCount 18+1264 := by
  have cap0 := (call_provider.2 0 Round155.fixedPublic (firstHistory H) H).2.2
  have cap1 := (call_provider.2 0 Round155.fixedPublic (nextHistory H) H).2.2
  rw [complete_agrees H _ (histories_agree H).1] at cap0
  rw [complete_agrees H _ (histories_agree H).2] at cap1
  have verifier := AspisR33.verifier_issued D (outcome (secondTrack H).2.1).forgery.stored H
    (outcome (secondTrack H).2.1).forgery.statement (outcome (secondTrack H).2.1).forgery.proof
  change (eval H (terminal D H)).1.length ≤ 1111 at verifier
  apply (VerifierCallBudget.firstReads_le_length _ _).trans
  rw [← run_projection,(actual D H).1]
  simp only [firstTrack,secondTrack,track_eval,List.length_append,List.length_cons]
  omega

theorem samplerTotal (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H (campaign D) = 2 := by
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

theorem ownerBound (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (j : Nat)
    (f : Round72.QueryCut) (s : Round105.Selection)
    (hit : (Round72.cuts H (campaign D) [] [])[j]? = some f)
    (_selected : Round110.selector (Round105.prefixOfCut f) = some s) :
    Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ 1 := by
  obtain ⟨tail,split⟩ := (Round72.cut_prefix H (campaign D) [] [] f (List.mem_of_getElem? hit)).2
  have whole : (run H (campaign D)).2.2.2 = f.beforeCalls ++ tail := by simpa using split
  have structuredVisits : Round69.StructuredVisits H (campaign D) := by
    apply Round69.structured_seq H _ _ (Round69.structured_game H
      (Round155.sample Round155.fixedPublic) callCode call_classified.1.1.2
      Round155.tape Round155.tape adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
      (by intro a v h; cases h))
    apply Round69.structured_lift; trivial
  apply Round156.k_le_one _ (Round156.instance_prefix _ tail (by rw [← whole]; exact (honest D H).2))
  intro v mem
  apply Round69.structured_member H (campaign D) structuredVisits v
  rw [whole]
  exact List.mem_append_left _ mem

/-- The new hash budget is attained on every oracle, including cache hits. -/
theorem hashBudget (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    1 ≤ (eval H (erase (campaign D))).2.1.hashCalls ∧
    (eval H (erase (campaign D))).2.1.hashCalls ≤ 1 := by
  rw [hash_calls]
  exact ⟨le_refl _,le_refl _⟩

#print axioms histories_agree
#print axioms budget
#print axioms samplerTotal
#print axioms ownerBound
#print axioms hashBudget
end AspisRR.Round157
end
