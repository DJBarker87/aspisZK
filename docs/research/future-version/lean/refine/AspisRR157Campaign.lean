import AspisRR157Calls

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

def probe : Bytes := indexedAddress (base 0) 0
def adv : Adversary := .prove_h 0 fun _ => .prove_h 0 fun reply =>
  .hash probe fun _ => .output (reply.getD (Round155.fallback Round155.fixedPublic))
def campaign (D : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment D AspisR33.dV_aspisR33
    (VisitTrace.game (Round155.sample Round155.fixedPublic) callCode Round155.tape Round155.tape
      adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
def outcome (c : JointCall SRun) : Outcome :=
  ⟨c.reply.getD (Round155.fallback Round155.fixedPublic),
    [Round155.fixedPublic,Round155.fixedPublic],[Round155.fixedPublic,Round155.fixedPublic],1,2⟩
def secondHistory (rh : JointCall SRun × History) (v : State) : History :=
  ⟨put rh.2.table [] v,rh.2.log ++ [([],v)],rh.2.replies ++ [rh.1.reply]⟩
def firstHistory (H : Bytes → State) := Round155.sampledHistory (H [])
def firstTrack (H : Bytes → State) := eval H (track (callCode 0 Round155.fixedPublic (firstHistory H)) (firstHistory H))
def nextHistory (H : Bytes → State) := secondHistory (firstTrack H).2 (H [])
def secondTrack (H : Bytes → State) := eval H (track (callCode 0 Round155.fixedPublic (nextHistory H)) (nextHistory H))
def terminal (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :=
  AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (outcome (secondTrack H).2.1).forgery

theorem shape (D : LiteralByteProtocol.Decoder) :
    campaign D = .ask .sampler [] fun v =>
      seq (lift .simulator (track (callCode 0 Round155.fixedPublic (Round155.sampledHistory v))
        (Round155.sampledHistory v))) fun rh =>
        .visit Round155.fixedPublic (Round155.sampledHistory v) rh.1
          (.ask .sampler [] fun w =>
            seq (lift .simulator (track (callCode 0 Round155.fixedPublic (secondHistory rh w))
              (secondHistory rh w))) fun sh =>
              .visit Round155.fixedPublic (secondHistory rh w) sh.1
                (.ask .adversary probe fun _ =>
                  Round154.Toy.finish (outcome sh.1)
                    (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (outcome sh.1).forgery))) := by
  simp only [campaign,VisitTrace.experiment,VisitTrace.game,adv,Round155.sample,Round155.tape,
    track,lift,seq,invoke,Round155.seq_assoc,Round154.Toy.finish_eq,outcome,secondHistory,
    Round155.sampledHistory]
  rfl

theorem actual (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign D)).1 =
      ([],H []) :: (firstTrack H).1 ++ ([],H []) :: (secondTrack H).1 ++
        (probe,H probe) :: (eval H (terminal D H)).1 ∧
    (run H (campaign D)).2.1.1 = outcome (secondTrack H).2.1 ∧
    (run H (campaign D)).2.2.2 =
      [⟨Round155.fixedPublic,firstHistory H,(firstTrack H).2.1,
        ([],H []) :: (secondTrack H).1 ++ (probe,H probe) :: (eval H (terminal D H)).1⟩,
       ⟨Round155.fixedPublic,nextHistory H,(secondTrack H).2.1,
        (probe,H probe) :: (eval H (terminal D H)).1⟩] := by
  rw [shape]
  simp only [run,Round97.run_seq,Round155.run_lift]
  have props := Round154.Toy.finish_properties H (outcome (secondTrack H).2.1) (terminal D H)
  change _ = _ ∧ _ = _ ∧ _ = _
  simp only [firstHistory,firstTrack,nextHistory,secondTrack,terminal] at props ⊢
  simp only [run,props.1,props.2.1,props.2.2,List.map_nil,List.nil_append]
  simp only [List.append_assoc,List.cons_append,and_self]

theorem ledger_lengths (H : Bytes → State) :
    (firstHistory H).replies.length = 0 ∧ (nextHistory H).replies.length = 1 := by
  simp only [firstHistory,Round155.sampledHistory,List.length_nil,nextHistory,secondHistory,
    firstTrack,track_eval,List.length_append,List.length_singleton,and_self]

theorem honest (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round95.HonestRunsClassified callCode (run H (campaign D)).2.2.2 := by
  refine ⟨call_classified,?_⟩
  rw [(actual D H).2.2]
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

theorem hash_calls (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (campaign D))).2.1.hashCalls = 1 := by
  rw [← run_projection,(actual D H).2.1]
  rfl

theorem two_calls (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign D)).2.2.2.length = 2 := by
  rw [(actual D H).2.2]
  rfl

#print axioms shape
#print axioms actual
#print axioms ledger_lengths
#print axioms honest
#print axioms hash_calls
#print axioms two_calls
end AspisRR.Round157
end
