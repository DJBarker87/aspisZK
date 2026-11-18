import AspisRR158Roots

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round158
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

open OraclePortStoredExperimentC4
abbrev probe := Round157.probe
abbrev callCode := Round157.callCode
abbrev firstHistory := Round157.firstHistory
abbrev secondHistory := Round157.secondHistory
abbrev firstTrack := Round157.firstTrack
abbrev nextHistory := Round157.nextHistory
abbrev secondTrack := Round157.secondTrack

def adv (f : Input) : Adversary := .prove_h 0 fun _ => .prove_h 0 fun reply =>
  .hash probe fun v => .output (if v = 0 then f else
    reply.getD (Round155.fallback Round155.fixedPublic))
def campaign (f : Input) (D : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment D AspisR33.dV_aspisR33
    (VisitTrace.game (Round155.sample Round155.fixedPublic) callCode Round155.tape Round155.tape
      (adv f) 0 [] [] 0 ⟨emptyTable,[],[]⟩)
def outcome (f : Input) (c : JointCall SRun) (v : State) : Outcome :=
  ⟨if v = 0 then f else c.reply.getD (Round155.fallback Round155.fixedPublic),
    [Round155.fixedPublic,Round155.fixedPublic],[Round155.fixedPublic,Round155.fixedPublic],1,2⟩
def terminal (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :=
  AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (outcome f (secondTrack H).2.1 (H probe)).forgery

theorem shape (f : Input) (D : LiteralByteProtocol.Decoder) :
    campaign f D = .ask .sampler [] fun v =>
      seq (lift .simulator (track (callCode 0 Round155.fixedPublic (Round155.sampledHistory v))
        (Round155.sampledHistory v))) fun rh =>
        .visit Round155.fixedPublic (Round155.sampledHistory v) rh.1
          (.ask .sampler [] fun w =>
            seq (lift .simulator (track (callCode 0 Round155.fixedPublic (secondHistory rh w))
              (secondHistory rh w))) fun sh =>
              .visit Round155.fixedPublic (secondHistory rh w) sh.1
                (.ask .adversary probe fun v =>
                  Round154.Toy.finish (outcome f sh.1 v)
                    (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (outcome f sh.1 v).forgery))) := by
  simp only [campaign,VisitTrace.experiment,VisitTrace.game,adv,Round155.sample,Round155.tape,
    track,lift,seq,invoke,Round155.seq_assoc,Round154.Toy.finish_eq,outcome,secondHistory,
    Round155.sampledHistory]
  rfl

theorem actual (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign f D)).1 =
      ([],H []) :: (firstTrack H).1 ++ ([],H []) :: (secondTrack H).1 ++
        (probe,H probe) :: (eval H (terminal f D H)).1 ∧
    (run H (campaign f D)).2.1.1 = outcome f (secondTrack H).2.1 (H probe) ∧
    (run H (campaign f D)).2.2.2 =
      [⟨Round155.fixedPublic,firstHistory H,(firstTrack H).2.1,
        ([],H []) :: (secondTrack H).1 ++ (probe,H probe) :: (eval H (terminal f D H)).1⟩,
       ⟨Round155.fixedPublic,nextHistory H,(secondTrack H).2.1,
        (probe,H probe) :: (eval H (terminal f D H)).1⟩] := by
  rw [shape]
  simp only [run,Round97.run_seq,Round155.run_lift]
  have props := Round154.Toy.finish_properties H (outcome f (secondTrack H).2.1 (H probe)) (terminal f D H)
  change _ = _ ∧ _ = _ ∧ _ = _
  simp only [firstHistory,firstTrack,nextHistory,secondTrack,Round157.firstHistory,Round157.firstTrack,Round157.nextHistory,Round157.secondTrack,terminal] at props ⊢
  simp only [run,props.1,props.2.1,props.2.2,List.map_nil,List.nil_append]
  simp only [List.append_assoc,List.cons_append,and_self]

abbrev ledger_lengths := Round157.ledger_lengths

theorem honest (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round95.HonestRunsClassified callCode (run H (campaign f D)).2.2.2 := by
  refine ⟨Round157.call_classified,?_⟩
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
    have a := Round157.call_ids H (firstHistory H) id (by simpa only [firstTrack,Round157.firstTrack,track_eval] using ca)
    have b := Round157.call_ids H (nextHistory H) other (by simpa only [secondTrack,Round157.secondTrack,track_eval] using cb)
    rw [(ledger_lengths H).1] at a
    rw [(ledger_lengths H).2] at b
    rw [a,b]; omega
  · cases Option.some.inj hv; cases Option.some.inj hw
    have a := Round157.call_ids H (nextHistory H) id (by simpa only [secondTrack,Round157.secondTrack,track_eval] using ca)
    have b := Round157.call_ids H (firstHistory H) other (by simpa only [firstTrack,Round157.firstTrack,track_eval] using cb)
    rw [(ledger_lengths H).2] at a
    rw [(ledger_lengths H).1] at b
    rw [a,b]; omega
  · exact False.elim (ne rfl)

theorem hash_calls (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (campaign f D))).2.1.hashCalls = 1 := by
  rw [← run_projection,(actual f D H).2.1]
  rfl

theorem two_calls (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign f D)).2.2.2.length = 2 := by
  rw [(actual f D H).2.2]
  rfl

#print axioms shape
#print axioms actual
#print axioms honest
#print axioms hash_calls
#print axioms two_calls
end AspisRR.Round158
end
