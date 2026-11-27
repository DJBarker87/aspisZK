import AspisRR23ParsedAttachment
import AspisRR23CanonicalCap

/-! Separation for completions on the actual parsed final transcript.
The full canonical scan is deliberately not asserted empty: S may have
successfully decoded starts for its own, different transcript. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired.ParsedAttachment
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
variable {Tape : Type}
attribute [local instance] Classical.propDecidable

/-- Uses the existing guarded DecoderPathsFixed on the explicit parsed final
observer. Its selection has been connected to the classifier above; the path
provenance instance remains a conformance obligation, not a new callback. -/
theorem final_simulator_hit_collision {O : Type} (iv : State) (Q : Nat)
    (S : (Simulator Tape)) (drawn : (DrawsObserver Tape)) (path : (PathsObserver Tape))
    (source : SourcePathsFixed S drawn path)
    (x : Public) (h : History) (ow : (JointCall Tape) × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (complete : (h.log ++ ow.1.log).Sublist r.1)
    (after : List (Bytes × State))
    (input : OraclePortStoredExperimentC4.Input)
    (whole : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1)
      (finalObserver input whole h after))
    (fresh : ∀ root ∈ parsedRoots input.stored, root ∉ (drawn x h ow.1).roots)
    (s : Site Bytes State)
    (member : s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table (ow.1.log ++ after))
    (within : s.index < ow.1.log.length)
    (hit : siteHit AspisRows40.FinalStarts.decFinal
      (attached (AspisAcceptance.bad AspisOneTx.decodePairS) input.statement whole) s) :
    BinCombinedMerkleCollision.Coll iv Q r := by
  by_contra outside
  obtain ⟨pre,eq,idx,tab,freshAddress,decoded⟩ := scan_spec _ _ _ _ s member
  have idx' : s.index = pre.length := by simpa only [Nat.zero_add] using idx
  have combinedPosition : (ow.1.log ++ after)[s.index]? = some (s.address,s.answer) := by
    rw [eq,idx']
    simp
  have position : ow.1.log[s.index]? = some (s.address,s.answer) := by
    simpa only [List.getElem?_append, if_pos within] using combinedPosition
  have chosen := attached_site_selected input whole h after ow.1 s member within hit
  have absent := SelectedCap.no_selected_decode iv Q S drawn path source x h ow
    supported positive H r consistent budget outside complete (finalObserver input whole h after)
    decoder fresh s.index (s.address,s.answer) chosen position
  have combinedBefore : AspisRR.LazyContext.finalTable h.table
      ((ow.1.log ++ after).take s.index) = s.before := by
    rw [eq,idx',List.take_left,KSCanonicalCap.finalTable_eq_applyTrace,← tab]
  have before : AspisRR.LazyContext.finalTable h.table (ow.1.log.take s.index) = s.before := by
    simpa only [List.take_append, Nat.sub_eq_zero_of_le (Nat.le_of_lt within),
      List.take_zero, List.append_nil] using combinedBefore
  rw [before] at absent
  exact decoded absent

#check @final_simulator_hit_collision
#print axioms final_simulator_hit_collision
end AspisRR.Repaired.ParsedAttachment
end
