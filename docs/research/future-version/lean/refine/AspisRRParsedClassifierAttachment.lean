import AspisRRFinalTranscriptClassifier
import AspisRRRootSplit

/-! OLD model parser/classifier attachment. The input is the final forgery,
not an S reply. Roots are read from parseSummed and selection is a filter of
the library scan by its own bfollow completion on the exact final transcript.
This supplies no source-path instance or mixed programmed-oracle law. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.ParsedClassifierAttachment
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.Fixed AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisOneTx.parseSummed OraclePortBatchDraft.committedRoot

def parsedRoots (stored : Bytes) : List State :=
  match AspisOneTx.parseSummed stored with
  | none => []
  | some p => (List.range 3).map (OraclePortBatchDraft.committedRoot p)

theorem mem_parsedRoots (stored : Bytes) (root : State) :
    root ∈ parsedRoots stored ↔ ∃ p, AspisOneTx.parseSummed stored = some p ∧
      ∃ k < 3, OraclePortBatchDraft.committedRoot p k = root := by
  unfold parsedRoots
  cases hp : AspisOneTx.parseSummed stored with
  | none =>
    constructor
    · intro member
      exact False.elim (List.not_mem_nil member)
    · rintro ⟨p,parsed,_⟩
      cases parsed
  | some p =>
    constructor
    · intro member
      obtain ⟨k,bound,equal⟩ := List.mem_map.mp member
      exact ⟨p,rfl,k,List.mem_range.mp bound,equal⟩
    · rintro ⟨p',parsed,k,bound,equal⟩
      have same : p = p' := Option.some.inj parsed
      subst p'
      exact List.mem_map.mpr ⟨k,List.mem_range.mpr bound,equal⟩


/-- Successful model decision pins the parser and all three roots, including
alignment of the semantic prefix and the six certificate records. -/
theorem accepted_parser (stored : Bytes) (tr : RawCutTranscriptRun.ErasedPrefix)
    (m : RawCutTranscriptRun.ErasedMessage) (H : Bytes → State)
    (accept : (eval H (AspisOneTx.dV_aspis stored tr m)).2 = true) :
    ∃ p, AspisOneTx.parseSummed stored = some p ∧ p.wire = stored ∧
      AspisR1.OraclePortCompactDraft.Aligned p (AspisOneTx.take33 tr) ∧
      AspisOneTx.AlignedCert p tr ∧
      parsedRoots stored = (List.range 3).map (OraclePortBatchDraft.committedRoot p) := by
  obtain ⟨_,_,p,q,i,reached,_,_,_,_⟩ := AspisOneTx.accepted_detailsS stored tr m H accept
  obtain ⟨parsed,wire,alignment,cert⟩ := AspisOneTx.parsedS stored tr p reached
  exact ⟨p,parsed,wire,alignment,cert,by simp only [parsedRoots,parsed]⟩


def transcriptSite (x : Public) (whole : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (s : Site Bytes State) : Prop :=
  siteHit AspisRows40.FinalStarts.decFinal (fun p m _t c => OnTranscript x whole p m c) s

/-- No parallel address/decode selection: filter the canonical KS sites by
their actual decoder completion, retaining the canonical chronological index. -/
def finalObserver (input : Input)
    (whole : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (h : History) (after : List (Bytes × State)) : FinalObserver := fun call =>
  ⟨input.statement.pubBytes, parsedRoots input.stored,
    (((scan AspisRows40.FinalStarts.decFinal 0 h.table (call.log ++ after)).filter
      (fun s => s.index < call.log.length ∧ transcriptSite input.statement whole s)).map Site.index).toFinset⟩

theorem selected_iff (input : Input)
    (whole : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (h : History) (after : List (Bytes × State)) (call : CallRecord) (i : Nat) :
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
    (h : History) (after : List (Bytes × State)) (call : CallRecord) (s : Site Bytes State)
    (member : s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table (call.log ++ after))
    (within : s.index < call.log.length)
    (hit : siteHit AspisRows40.FinalStarts.decFinal
      (attached (AspisAcceptance.bad AspisOneTx.decodePairS) input.statement whole) s) :
    s.index ∈ (finalObserver input whole h after call).selected := by
  apply (selected_iff input whole h after call s.index).mpr
  rcases hit with ⟨own,pend,g,p,m,c,decoded,follow,_,onFinal⟩
  exact ⟨s,member,within,⟨own,pend,g,p,m,c,decoded,follow,onFinal⟩,rfl⟩


/-- Exact parser-level root split; no 66/88 coverage conversion occurs here. -/
theorem reused_iff (produced : Run → List State) (r : Run) :
    RootSplit.Reused produced r ↔
      ∃ root ∈ parsedRoots r.2.1.forgery.stored, root ∈ produced r := by
  constructor
  · rintro ⟨p,parsed,k,bound,member⟩
    exact ⟨_,(mem_parsedRoots _ _).mpr ⟨p,parsed,k,bound,rfl⟩,member⟩
  · rintro ⟨root,parsed,member⟩
    obtain ⟨p,hp,k,bound,equal⟩ := (mem_parsedRoots _ _).mp parsed
    exact ⟨p,hp,k,bound,equal.symm ▸ member⟩


/-- The fresh-root event is exactly the negation of the existing reused-root
branch, using the same parser and the same three stored roots. -/
theorem fresh_iff (produced : Run → List State) (r : Run) :
    ¬ RootSplit.Reused produced r ↔
      ∀ root ∈ parsedRoots r.2.1.forgery.stored, root ∉ produced r := by
  constructor
  · intro fresh root member reused
    exact fresh ((reused_iff produced r).mpr ⟨root,member,reused⟩)
  · intro fresh reused
    obtain ⟨root,member,reused⟩ := (reused_iff produced r).mp reused
    exact fresh root member reused

#check @fresh_iff
#print axioms fresh_iff

#check @accepted_parser
#print axioms accepted_parser
#check @selected_iff
#print axioms selected_iff
#check @attached_site_selected
#print axioms attached_site_selected
#check @reused_iff
#print axioms reused_iff

#print axioms mem_parsedRoots
end AspisRR.ParsedClassifierAttachment
end
