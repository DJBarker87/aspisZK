import AspisRR226Model

/-! Round 226, item 2 (part): the log of `genNK` is the concatenation of its segments,
each carrying the origin of the code that produced it, and a counterexample to the
literal form of the decoder lemma.

* `run_seq_log`, `run_seq_origins`: the run of a sequential composition is the run of the
  first part followed by the run of the continuation at its output.
* `verifier_pass_log`: the log and origins of a tracked verifier pass are the verifier's
  own reads, every one of origin `verifier`, whatever the history carried in.
* `repeat_submission_log`: if the SAME input is submitted twice (no payments, no reads),
  the log of the campaign is `L ++ L` with `L` the verifier's reads on that input, and
  every origin is `verifier`. So every address read by the second pass, including the
  decodable start of the second forged chain, was FIRST read by an earlier verifier pass.
  The literal wording "the verifier reads of earlier submissions are never the first read
  of a forged chain's start, except through Coll, DomainPrefixAnswer or Ev" is therefore
  false for `genNK`: the exception is a repeated or overlapping forged start. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round226
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

theorem run_seq_log {Tape O R : Type} (H : Bytes → State) (t : Trace Tape O)
    (k : O → Trace Tape R) :
    (run H (seq t k)).1 = (run H t).1 ++ (run H (k (run H t).2.1)).1 := by
  induction t with
  | done o => rfl
  | ask origin a next ih => simp only [seq, run, List.cons_append, ih]
  | visit x h r next ih => simp only [seq, run, ih]

theorem run_seq_origins {Tape O R : Type} (H : Bytes → State) (t : Trace Tape O)
    (k : O → Trace Tape R) :
    (run H (seq t k)).2.2.1 = (run H t).2.2.1 ++ (run H (k (run H t).2.1)).2.2.1 := by
  induction t with
  | done o => rfl
  | ask origin a next ih => simp only [seq, run, List.cons_append, ih]
  | visit x h r next ih => simp only [seq, run, ih]

theorem run_seq_out {Tape O R : Type} (H : Bytes → State) (t : Trace Tape O)
    (k : O → Trace Tape R) :
    (run H (seq t k)).2.1 = (run H (k (run H t).2.1)).2.1 := by
  induction t with
  | done o => rfl
  | ask origin a next ih => simp only [seq, run, ih]
  | visit x h r next ih => simp only [seq, run, ih]

/-- A tracked, lifted program: log is the program's own, origins all `origin`, and the
output's first component is the program's output. -/
theorem run_lift_track {Tape O : Type} (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (h : History) :
    (run H (lift (Tape := Tape) origin (track P h))).1 = (eval H P).1 ∧
    (run H (lift (Tape := Tape) origin (track P h))).2.1.1 = (eval H P).2 ∧
    (run H (lift (Tape := Tape) origin (track P h))).2.2.1 =
      List.replicate (eval H P).1.length origin := by
  induction P generalizing h with
  | done o => simp [lift, track, run, eval]
  | ask a next ih =>
    obtain ⟨h1, h2, h3⟩ := ih (H a) ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩
    simp [lift, track, run, eval, h1, h2, h3, List.replicate_succ]

/-- The verifier's pass on `inp`, as it sits in the campaign: its reads and their
origins, independent of the history. -/
theorem verifier_pass_log {Tape : Type} (D : LiteralByteProtocol.Decoder) (inp : Input)
    (H : Bytes → State) (h : History) :
    (run H (lift (Tape := Tape) .verifier (track
      (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp) h))).1 =
        (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1 ∧
    (run H (lift (Tape := Tape) .verifier (track
      (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp) h))).2.2.1 =
        List.replicate (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1.length
          .verifier :=
  ⟨(run_lift_track H .verifier _ h).1, (run_lift_track H .verifier _ h).2.2⟩

/-- The same input submitted twice, nothing else. -/
def twice (inp : Input) : CampNK 0 2 :=
  .submit (.done inp) fun _ => .submit (.done inp) fun _ => .stop

theorem repeat_submission_log (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (inp : Input) (H : Bytes → State) :
    let L := (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1
    (run H (genNK tape (twice inp) D)).1 = L ++ L ∧
    (run H (genNK tape (twice inp) D)).2.2.1 =
      List.replicate L.length .verifier ++ List.replicate L.length .verifier := by
  intro L
  simp only [genNK, twice, gameNK, subRun, seq]
  refine ⟨?_, ?_⟩
  · rw [run_seq_log, (verifier_pass_log D inp H _).1, run_seq_log, (verifier_pass_log D inp H _).1]
    simp [run, L]
  · rw [run_seq_origins, (verifier_pass_log D inp H _).2, run_seq_origins,
      (verifier_pass_log D inp H _).2]
    simp [run, L]

/-- Corollary: every read of the second pass is a read, at the same address with the same
answer, of the first pass, whose origin is the verifier. -/
theorem repeat_second_pass_first_read_verifier (tape : Nat → State)
    (D : LiteralByteProtocol.Decoder) (inp : Input) (H : Bytes → State)
    (e : Bytes × State)
    (he : e ∈ (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1) :
    ∃ i, (run H (genNK tape (twice inp) D)).1[i]? = some e ∧
      (run H (genNK tape (twice inp) D)).2.2.1[i]? = some VisitTrace.Origin.verifier ∧
      i < (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1.length := by
  obtain ⟨h1, h2⟩ := repeat_submission_log tape D inp H
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem he
  refine ⟨i, ?_, ?_, hi⟩
  · rw [h1, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hie]
  · rw [h2, List.getElem?_append_left (by simpa using hi)]; simp [hi]

#print axioms run_seq_log
#print axioms run_seq_origins
#print axioms run_lift_track
#print axioms verifier_pass_log
#print axioms repeat_submission_log
#print axioms repeat_second_pass_first_read_verifier

end AspisRR.Round226
