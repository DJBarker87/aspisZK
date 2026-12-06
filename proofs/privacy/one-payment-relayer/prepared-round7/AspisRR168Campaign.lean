import AspisRR168Derivation
import AspisRR163Meta
import AspisRR163Projection
import AspisRR163CampaignS7Core

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round168.Fixed
open Round163 (counter trace_owner_bound)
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
def sampleLog (seedTape : Nat → State) (H : Bytes → State) (a : Nat) := ((inputs seedTape) a).map (fun z => (z,H z)) ++ [([],H [])]
def sampled (seedTape : Nat → State) (H : Bytes → State) (a : Nat) (h : History) : History :=
  ⟨((sampleLog seedTape) H a).foldl (fun tab av => put tab av.1 av.2) h.table,
    h.log ++ (sampleLog seedTape) H a,h.replies⟩

theorem sampled_eval (seedTape : Nat → State) (H : Bytes → State) (a : Nat) (h : History) :
    eval H (track ((sample seedTape) a 0) h) = ((sampleLog seedTape) H a,(Round155.fixedPublic,(sampled seedTape) H a h)) := by
  rw [track_eval,(sample_eval seedTape)]
  rfl

def adv (f : Input) : Adversary := .prove_h 0 fun _ => .prove_h 1 fun reply =>
  .hash probe fun v => .output (if v = 0 then f else
    reply.getD (Round155.fallback Round155.fixedPublic))
def campaign (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment D AspisR33.dV_aspisR33
    (VisitTrace.game (sample seedTape) (callCode seedTape) Round155.tape Round155.tape
      (adv f) 0 [] [] 0 initial)
def outcome (f : Input) (c : JointCall SRun) (v : State) : Outcome :=
  ⟨if v = 0 then f else c.reply.getD (Round155.fallback Round155.fixedPublic),
    [Round155.fixedPublic,Round155.fixedPublic],[Round155.fixedPublic,Round155.fixedPublic],1,2⟩
def firstHistory (seedTape : Nat → State) (H : Bytes → State) := (sampled seedTape) H 0 initial
def firstTrack (seedTape : Nat → State) (H : Bytes → State) := eval H (track ((callCode seedTape) 0 Round155.fixedPublic ((firstHistory seedTape) H)) ((firstHistory seedTape) H))
def afterFirst (seedTape : Nat → State) (H : Bytes → State) : History :=
  ⟨((firstTrack seedTape) H).2.2.table,((firstTrack seedTape) H).2.2.log,((firstTrack seedTape) H).2.2.replies ++ [((firstTrack seedTape) H).2.1.reply]⟩
def nextHistory (seedTape : Nat → State) (H : Bytes → State) := (sampled seedTape) H 1 ((afterFirst seedTape) H)
def secondTrack (seedTape : Nat → State) (H : Bytes → State) := eval H (track ((callCode seedTape) 0 Round155.fixedPublic ((nextHistory seedTape) H)) ((nextHistory seedTape) H))
def terminal (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :=
  AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (outcome f ((secondTrack seedTape) H).2.1 (H probe)).forgery

theorem shape (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) :
    (campaign seedTape) f D =
      seq (lift .sampler (track ((sample seedTape) 0 0) initial)) fun xh =>
        seq (lift .simulator (track ((callCode seedTape) 0 xh.1 xh.2) xh.2)) fun rh =>
          .visit xh.1 xh.2 rh.1
            (seq (lift .sampler (track ((sample seedTape) 1 0)
              ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1.reply]⟩)) fun yh =>
              seq (lift .simulator (track ((callCode seedTape) 0 yh.1 yh.2) yh.2)) fun sh =>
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
    Round163CampaignS7Core.shape (sample seedTape) (callCode seedTape)
      (fun input => AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)
      initial probe (Round155.fallback Round155.fixedPublic) f

theorem actual (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H ((campaign seedTape) f D)).1 =
      (sampleLog seedTape) H 0 ++ ((firstTrack seedTape) H).1 ++ (sampleLog seedTape) H 1 ++ ((secondTrack seedTape) H).1 ++
        (probe,H probe) :: (eval H ((terminal seedTape) f D H)).1 ∧
    (run H ((campaign seedTape) f D)).2.1.1 = outcome f ((secondTrack seedTape) H).2.1 (H probe) ∧
    (run H ((campaign seedTape) f D)).2.2.2 =
      [⟨Round155.fixedPublic,(firstHistory seedTape) H,((firstTrack seedTape) H).2.1,
        (sampleLog seedTape) H 1 ++ ((secondTrack seedTape) H).1 ++ (probe,H probe) :: (eval H ((terminal seedTape) f D H)).1⟩,
       ⟨Round155.fixedPublic,(nextHistory seedTape) H,((secondTrack seedTape) H).2.1,
        (probe,H probe) :: (eval H ((terminal seedTape) f D H)).1⟩] := by
  simpa only [campaign,VisitTrace.experiment,adv,
    Round163CampaignS7Core.twoCallTrace,Round163CampaignS7Core.adv,
    Round154.Toy.finish_eq,firstHistory,firstTrack,afterFirst,nextHistory,secondTrack,
    outcome,terminal] using
    Round163CampaignS7Core.actual (sample seedTape) (callCode seedTape)
      (fun input => AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)
      initial probe (Round155.fallback Round155.fixedPublic) f H Round155.fixedPublic
      (sampleLog seedTape H) (sampled seedTape H) (sampled_eval seedTape H)

theorem ledger_lengths (seedTape : Nat → State) (H : Bytes → State) :
    ((firstHistory seedTape) H).replies.length = 0 ∧ ((nextHistory seedTape) H).replies.length = 1 := by
  simp only [firstHistory,nextHistory,sampled,initial,afterFirst,firstTrack,track_eval,
    List.length_append,List.length_singleton,List.length_nil,and_self]

theorem call_ids (seedTape : Nat → State) (H : Bytes → State) (h : History) (id : CommitmentId)
    (carried : Round95.Carries (eval H ((callCode seedTape) 0 Round155.fixedPublic h)).2.privateRun id) :
    id.attempt = h.replies.length := by
  simp only [callCode,Round163Core.publishedCode] at carried
  change Round95.Carries (eval H (Round163Core.publishedCodeAt ((salts seedTape) h) (Round156.base h.replies.length) 18 0
    Round155.fixedPublic h)).2.privateRun id at carried
  rw [Round163Core.source_eval _ _ _ _ _ _ Round155.fixed_public_source] at carried
  exact congrArg CommitmentId.attempt (Round163Core.joint_ids ((salts seedTape) h) (Round156.base h.replies.length) H 18 _ id carried)
theorem honest (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round95.HonestRunsClassified (callCode seedTape) (run H ((campaign seedTape) f D)).2.2.2 := by
  refine ⟨(call_classified seedTape),?_⟩
  rw [((actual seedTape) f D H).2.2]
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
    have a := (call_ids seedTape) H ((firstHistory seedTape) H) id (by simpa only [firstTrack,track_eval] using ca)
    have b := (call_ids seedTape) H ((nextHistory seedTape) H) other (by simpa only [secondTrack,track_eval] using cb)
    rw [((ledger_lengths seedTape) H).1] at a
    rw [((ledger_lengths seedTape) H).2] at b
    rw [a,b]; omega
  · cases Option.some.inj hv; cases Option.some.inj hw
    have a := (call_ids seedTape) H ((nextHistory seedTape) H) id (by simpa only [secondTrack,track_eval] using ca)
    have b := (call_ids seedTape) H ((firstHistory seedTape) H) other (by simpa only [firstTrack,track_eval] using cb)
    rw [((ledger_lengths seedTape) H).2] at a
    rw [((ledger_lengths seedTape) H).1] at b
    rw [a,b]; omega
  · exact False.elim (ne rfl)

theorem outcome_hash (f : Input) (c : JointCall SRun) (v : State) :
    (outcome f c v).hashCalls = 1 := rfl

theorem hash_calls (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase ((campaign seedTape) f D))).2.1.hashCalls = 1 := by
  exact counter H ((campaign seedTape) f D) (outcome f ((secondTrack seedTape) H).2.1 (H probe))
    ((actual seedTape) f D H).2.1 (outcome_hash f ((secondTrack seedTape) H).2.1 (H probe))

theorem two_calls (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H ((campaign seedTape) f D)).2.2.2.length = 2 := by
  rw [((actual seedTape) f D H).2.2]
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
end AspisRR.Round168.Fixed
end
