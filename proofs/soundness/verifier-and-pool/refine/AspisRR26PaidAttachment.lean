import AspisRR26OriginPartition
import AspisRR25OperationalPaidMass

/-! The four-origin execution's paid projection is exactly round 25's paid
tree, including relation gates and honest samples. No new adversary domain. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open AspisR1 OraclePortStoredExperimentC4
variable {Tape Seed O : Type}
attribute [local instance] Classical.propDecidable

/-- Reply projection commutes with tracking in the unpaid marked program. -/
theorem marked_track_reply (P : Program Bytes State (JointCall Tape)) (h : History)
    (k : Reply → History → AspisRR.MarkedMass.Marked Bytes State O) :
    AspisRR.OperationalOrigins.seq (AspisRR.OperationalOrigins.lift false (track P h))
        (fun rh => k rh.1.reply rh.2) =
      AspisRR.OperationalOrigins.seq
        (AspisRR.OperationalOrigins.lift false (track (bind P (fun r => .done r.reply)) h))
        (fun rh => k rh.1 rh.2) := by
  induction P generalizing h with
  | done r => rfl
  | ask a next ih =>
      simp only [track, AspisV8R19.OracleProgramOps.bind,
        AspisRR.OperationalOrigins.lift, AspisRR.OperationalOrigins.seq]
      congr 1; funext v; exact ih v _

theorem paid_invoke (code : Public → History → Program Bytes State (JointCall Tape))
    (x : Public) (h : History) (k : Reply → History → Trace Tape O) :
    mark (choose .adversary) (invoke code x h k) =
      AspisRR.OperationalOrigins.seq
        (AspisRR.OperationalOrigins.lift false
          (track (bind (code x h) (fun r => .done r.reply)) h))
        (fun rh => mark (choose .adversary) (k rh.1 rh.2)) := by
  rw [invoke, mark_seq, mark_lift]
  simpa only [mark, choose, reduceCtorEq, decide_false] using
    marked_track_reply (code x h) h (fun reply hh => mark (choose .adversary) (k reply hh))

theorem paid_game
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) :
    mark (choose .adversary) (game sample code nc pc adv j xs hs q h) =
      AspisRR.OperationalOrigins.game sample
        (fun s x h => bind (code s x h) (fun r => .done r.reply)) nc pc adv j xs hs q h := by
  induction adv generalizing j xs hs q h with
  | output f => rfl
  | hash a k ih =>
      simp only [game, mark, AspisRR.OperationalOrigins.game, choose, decide_true]
      congr 1; funext v; exact ih v _ _ _ _ _
  | prove x w k ih =>
      by_cases rel : LiteralProtocol.relation x w
      · simp only [game, if_pos rel, paid_invoke, AspisRR.OperationalOrigins.game,
          Prove, if_pos rel]
        congr 1; funext rh; exact ih rh.1 _ _ _ _ _
      · simp only [game, if_neg rel, AspisRR.OperationalOrigins.game, Prove, if_neg rel,
          track, AspisRR.OperationalOrigins.lift, AspisRR.OperationalOrigins.seq]
        exact ih none _ _ _ _ _
  | prove_h i k ih =>
      simp only [game, mark_seq, mark_lift, paid_invoke,
        AspisRR.OperationalOrigins.game, choose, reduceCtorEq, decide_false]
      congr 1; funext xh
      congr 1; funext rh; exact ih rh.1 _ _ _ _ _

theorem paid_experiment (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Trace Tape Outcome) :
    mark (choose .adversary) (experiment D d P) =
      AspisRR.OperationalOrigins.experiment D d (mark (choose .adversary) P) := by
  simp only [experiment, mark_seq, mark_lift, mark, choose, reduceCtorEq, decide_false,
    AspisRR.OperationalOrigins.experiment]

/-- The paid branch of this SAME four-origin tree has the existing Q_H cap.
The budget is still HashLimit, not a silent replacement of outcome Budget. -/
theorem paid_count
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (Q_H : Nat)
    (limit : AspisRR.OperationalOrigins.HashLimit adv Q_H)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    AspisRR.MarkedMass.CountBound
      (mark (choose .adversary) (experiment D d
        (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩))) Q_H := by
  rw [paid_experiment, paid_game]
  apply AspisRR.OperationalOrigins.experiment_count
  exact AspisRR.OperationalOrigins.game_count sample _ nc pc adv Q_H limit
    0 [] [] 0 ⟨emptyTable,[],[]⟩

#check @marked_track_reply
#print axioms marked_track_reply
#check @paid_invoke
#print axioms paid_invoke
#check @paid_game
#print axioms paid_game
#check @paid_experiment
#print axioms paid_experiment
#check @paid_count
#print axioms paid_count
end AspisRR.VisitTrace
end
