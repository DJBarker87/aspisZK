import AspisRRParsedClassifierAttachment
import AspisRR23Targets

set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisRR.ReadScope
variable {Tape : Type}
open FS FS2 R0C.V3 AspisR1 OraclePortStoredExperimentC4
open AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
namespace ParsedAttachment
attribute [local instance] Classical.propDecidable
abbrev parsedRoots := AspisRR.ParsedClassifierAttachment.parsedRoots
abbrev transcriptSite := AspisRR.ParsedClassifierAttachment.transcriptSite
/-- No parallel address/decode selection: filter the canonical KS sites by
their actual decoder completion, retaining the canonical chronological index. -/
def finalObserver (input : Input)
    (whole : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (h : History) (after : List (Bytes × State)) : (FinalObserver Tape) := fun call =>
  ⟨input.statement.pubBytes, parsedRoots input.stored,
    (((scan AspisRows40.FinalStarts.decFinal 0 h.table (call.log ++ after)).filter
      (fun s => s.index < call.log.length ∧ transcriptSite input.statement whole s)).map Site.index).toFinset⟩

theorem selected_iff (input : Input)
    (whole : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (h : History) (after : List (Bytes × State)) (call : (JointCall Tape)) (i : Nat) :
    i ∈ (finalObserver input whole h after call).selected ↔
      ∃ s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table (call.log ++ after),
        s.index < call.log.length ∧ transcriptSite input.statement whole s ∧ s.index = i := by
  simp only [finalObserver, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨s,⟨member,within,site⟩,index⟩
    exact ⟨s,member,within,site,index⟩
  · rintro ⟨s,member,within,site,index⟩
    exact ⟨s,⟨member,within,site⟩,index⟩


theorem attached_site_selected (input : Input)
    (whole : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (h : History) (after : List (Bytes × State)) (call : (JointCall Tape)) (s : Site Bytes State)
    (member : s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table (call.log ++ after))
    (within : s.index < call.log.length)
    (hit : siteHit AspisRows40.FinalStarts.decFinal
      (attached (AspisAcceptance.bad AspisOneTx.decodePairS) input.statement whole) s) :
    s.index ∈ (finalObserver input whole h after call).selected := by
  apply (selected_iff input whole h after call s.index).mpr
  rcases hit with ⟨own,pend,g,p,m,c,decoded,follow,_,onFinal⟩
  exact ⟨s,member,within,⟨own,pend,g,p,m,c,decoded,follow,onFinal⟩,rfl⟩


#print axioms selected_iff
#print axioms attached_site_selected
end ParsedAttachment
end AspisRR.Repaired
end
