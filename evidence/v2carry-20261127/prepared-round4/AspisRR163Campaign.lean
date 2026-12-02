import AspisRR163Meta
import AspisRR163CampaignS7Core
import AspisRR163Projection

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.jointRun
  Round163Core.jointLog readAll inputs sample callCode

open OraclePortStoredExperimentC4
abbrev probe := Round157.probe

def initial : History := ⟨emptyTable,[],[]⟩
def sampleLog (H : Bytes → State) (a : Nat) := (inputs a).map (fun z => (z,H z)) ++ [([],H [])]
def sampled (H : Bytes → State) (a : Nat) (h : History) : History :=
  ⟨(sampleLog H a).foldl (fun tab av => put tab av.1 av.2) h.table,
    h.log ++ sampleLog H a,h.replies⟩

theorem sampled_eval (H : Bytes → State) (a : Nat) (h : History) :
    eval H (track (sample a 0) h) = (sampleLog H a,(Round155.fixedPublic,sampled H a h)) := by
  rw [track_eval,sample_eval]
  rfl

def adv (f : Input) : Adversary := .prove_h 0 fun _ => .prove_h 1 fun reply =>
  .hash probe fun v => .output (if v = 0 then f else
    reply.getD (Round155.fallback Round155.fixedPublic))
def campaign (f : Input) (D : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment D AspisR33.dV_aspisR33
    (VisitTrace.game sample callCode Round155.tape Round155.tape
      (adv f) 0 [] [] 0 initial)
def outcome (f : Input) (c : JointCall SRun) (v : State) : Outcome :=
  ⟨if v = 0 then f else c.reply.getD (Round155.fallback Round155.fixedPublic),
    [Round155.fixedPublic,Round155.fixedPublic],[Round155.fixedPublic,Round155.fixedPublic],1,2⟩
def firstHistory (H : Bytes → State) := sampled H 0 initial
def firstTrack (H : Bytes → State) := eval H (track (callCode 0 Round155.fixedPublic (firstHistory H)) (firstHistory H))
def afterFirst (H : Bytes → State) : History :=
  ⟨(firstTrack H).2.2.table,(firstTrack H).2.2.log,(firstTrack H).2.2.replies ++ [(firstTrack H).2.1.reply]⟩
def nextHistory (H : Bytes → State) := sampled H 1 (afterFirst H)
def secondTrack (H : Bytes → State) := eval H (track (callCode 0 Round155.fixedPublic (nextHistory H)) (nextHistory H))
def terminal (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :=
  AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (outcome f (secondTrack H).2.1 (H probe)).forgery

theorem shape (f : Input) (D : LiteralByteProtocol.Decoder) :
    campaign f D =
      seq (lift .sampler (track (sample 0 0) initial)) fun xh =>
        seq (lift .simulator (track (callCode 0 xh.1 xh.2) xh.2)) fun rh =>
          .visit xh.1 xh.2 rh.1
            (seq (lift .sampler (track (sample 1 0)
              ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1.reply]⟩)) fun yh =>
              seq (lift .simulator (track (callCode 0 yh.1 yh.2) yh.2)) fun sh =>
                .visit yh.1 yh.2 sh.1
                  (.ask .adversary probe fun v =>
                    Round154.Toy.finish
                      ⟨if v = 0 then f else sh.1.reply.getD (Round155.fallback Round155.fixedPublic),
                        [yh.1,xh.1],[yh.1,xh.1],1,2⟩
                      (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
                        (if v = 0 then f else sh.1.reply.getD (Round155.fallback Round155.fixedPublic))))) := by
  simpa only [campaign,VisitTrace.experiment,adv,
    Round163CampaignS7Core.twoCallTrace,Round163CampaignS7Core.adv,
    Round154.Toy.finish_eq] using
    Round163CampaignS7Core.shape sample callCode
      (fun input => AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)
      initial probe (Round155.fallback Round155.fixedPublic) f

theorem actual (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign f D)).1 =
      sampleLog H 0 ++ (firstTrack H).1 ++ sampleLog H 1 ++ (secondTrack H).1 ++
        (probe,H probe) :: (eval H (terminal f D H)).1 ∧
    (run H (campaign f D)).2.1.1 = outcome f (secondTrack H).2.1 (H probe) ∧
    (run H (campaign f D)).2.2.2 =
      [⟨Round155.fixedPublic,firstHistory H,(firstTrack H).2.1,
        sampleLog H 1 ++ (secondTrack H).1 ++ (probe,H probe) :: (eval H (terminal f D H)).1⟩,
       ⟨Round155.fixedPublic,nextHistory H,(secondTrack H).2.1,
        (probe,H probe) :: (eval H (terminal f D H)).1⟩] := by
  simpa only [campaign,VisitTrace.experiment,adv,
    Round163CampaignS7Core.twoCallTrace,Round163CampaignS7Core.adv,
    Round154.Toy.finish_eq,firstHistory,firstTrack,afterFirst,nextHistory,secondTrack,
    outcome,terminal] using
    Round163CampaignS7Core.actual sample callCode
      (fun input => AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)
      initial probe (Round155.fallback Round155.fixedPublic) f H Round155.fixedPublic
      (sampleLog H) (sampled H) (sampled_eval H)

theorem ledger_lengths (H : Bytes → State) :
    (firstHistory H).replies.length = 0 ∧ (nextHistory H).replies.length = 1 := by
  simp only [firstHistory,nextHistory,sampled,initial,afterFirst,firstTrack,track_eval,
    List.length_append,List.length_singleton,List.length_nil,and_self]

theorem call_ids (H : Bytes → State) (h : History) (id : CommitmentId)
    (carried : Round95.Carries (eval H (callCode 0 Round155.fixedPublic h)).2.privateRun id) :
    id.attempt = h.replies.length := by
  simp only [callCode,Round163Core.publishedCode] at carried
  change Round95.Carries (eval H (Round163Core.publishedCodeAt (salts h) (Round156.base h.replies.length) 18 0
    Round155.fixedPublic h)).2.privateRun id at carried
  rw [Round163Core.source_eval _ _ _ _ _ _ Round155.fixed_public_source] at carried
  exact congrArg CommitmentId.attempt (Round163Core.joint_ids (salts h) (Round156.base h.replies.length) H 18 _ id carried)
theorem honest (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round95.HonestRunsClassified callCode (run H (campaign f D)).2.2.2 := by
  refine ⟨call_classified,?_⟩
  rw [(actual f D H).2.2]
  intro i j v w id other hv hw ca cb ne
  have ilt := (List.getElem?_eq_some_iff.mp hv).1
  have jlt := (List.getElem?_eq_some_iff.mp hw).1
  change i < 2 at ilt
  change j < 2 at jlt
  have casesI : i = 0 ∨ i = 1 := by omega
  have casesJ : j = 0 ∨ j = 1 := by omega
  rcases casesI with rfl | rfl <;> rcases casesJ with rfl | rfl
  · exact False.elim (ne rfl)
  · cases Option.some.inj hv; cases Option.some.inj hw
    have a := call_ids H (firstHistory H) id (by simpa only [firstTrack,track_eval] using ca)
    have b := call_ids H (nextHistory H) other (by simpa only [secondTrack,track_eval] using cb)
    rw [(ledger_lengths H).1] at a
    rw [(ledger_lengths H).2] at b
    rw [a,b]; omega
  · cases Option.some.inj hv; cases Option.some.inj hw
    have a := call_ids H (nextHistory H) id (by simpa only [secondTrack,track_eval] using ca)
    have b := call_ids H (firstHistory H) other (by simpa only [firstTrack,track_eval] using cb)
    rw [(ledger_lengths H).2] at a
    rw [(ledger_lengths H).1] at b
    rw [a,b]; omega
  · exact False.elim (ne rfl)

theorem outcome_hash (f : Input) (c : JointCall SRun) (v : State) :
    (outcome f c v).hashCalls = 1 := rfl

theorem hash_calls (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (campaign f D))).2.1.hashCalls = 1 := by
  exact counter H (campaign f D) (outcome f (secondTrack H).2.1 (H probe))
    (actual f D H).2.1 (outcome_hash f (secondTrack H).2.1 (H probe))

theorem two_calls (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign f D)).2.2.2.length = 2 := by
  rw [(actual f D H).2.2]
  rfl

#print axioms sampled_eval
#print axioms shape
#print axioms actual
#print axioms ledger_lengths
#print axioms call_ids
#print axioms honest
#print axioms outcome_hash
#print axioms hash_calls
#print axioms two_calls
end AspisRR.Round163
end
