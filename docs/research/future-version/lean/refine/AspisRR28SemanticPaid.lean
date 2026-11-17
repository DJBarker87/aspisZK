import AspisRR28MemoPaidMass

/-! The paid arm of the actual four-origin experiment needs ONLY its runtime
adversary counter bound. No structural HashLimit or second work cap. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.OperationalOrigins
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.Operational AspisRR.MarkedMass
variable {I A O R Seed : Type} [DecidableEq I]

 theorem work_seq (H : I → A) (P : Marked I A O) (k : O → Marked I A R) :
    work H (seq P k) = work H P + work H (k (eval H (erase P)).2) := by
  induction P with
  | done o => simp only [seq, work, erase, eval, Nat.zero_add]
  | ask paid i next ih => simp only [seq, work, erase, eval, ih, Nat.add_assoc]

 theorem work_unpaid (H : I → A) (P : Program I A O) : work H (lift false P) = 0 := by
  induction P with
  | done o => rfl
  | ask i next ih => simp only [lift, work, Bool.false_eq_true, ite_false, Nat.zero_add, ih]

/-- EXACT runtime work identity for the old paid instrumentation, with all
sampler and simulator reads present in the same interpreter. -/
theorem work_game_counter
    (sample : Nat → Seed → Program Bytes State Public)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (adv : Adversary) (H : Bytes → State)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    work H (game sample sim nc pc adv j xs hs q h) + q =
      (eval H (witnessFreeGame sample sim nc pc adv j xs hs q h)).2.hashCalls := by
  induction adv generalizing j xs hs q h with
  | output f => simp only [game, work, witnessFreeGame, eval, Nat.zero_add]
  | hash a k ih =>
      simp only [game, work, ite_true, witnessFreeGame, eval]
      have b := ih (H a) j xs hs (q+1)
        ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
      omega
  | prove x w k ih =>
      simp only [game, work_seq, work_unpaid, Nat.zero_add, erase_lift,
        witnessFreeGame, eval_bind]
      apply ih
  | prove_h i k ih =>
      simp only [game, work_seq, work_unpaid, Nat.zero_add, erase_lift,
        witnessFreeGame, eval_bind]
      apply ih

/-- Unpaid verification does not change runtime adversary work. -/
theorem work_experiment (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Marked Bytes State Outcome) (H : Bytes → State) :
    work H (experiment D d P) = work H P := by
  simp only [experiment, work_seq, work_unpaid, work, Nat.add_zero]

#check @work_seq
#print axioms work_seq
#check @work_unpaid
#print axioms work_unpaid
#check @work_game_counter
#print axioms work_game_counter
#check @work_experiment
#print axioms work_experiment
end AspisRR.OperationalOrigins

namespace AspisRR.VisitTrace
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
open AspisR1 OraclePortStoredExperimentC4
variable {Tape Seed : Type}
attribute [local instance] Classical.propDecidable

/-- Identity with the counter on the SAME observed tree, not a new guard. -/
theorem paid_work_counter
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    AspisRR.MarkedMass.work H (mark (choose .adversary) P) =
      (eval H (erase P)).2.1.hashCalls := by
  intro P
  rw [paid_experiment, paid_game, AspisRR.OperationalOrigins.work_experiment]
  rw [erase_experiment, erase_game, AspisRR.OperationalOrigins.experiment_counter]
  simpa only [Nat.add_zero] using AspisRR.OperationalOrigins.work_game_counter sample
    (fun s x h => bind (code s x h) (fun r => .done r.reply)) nc pc adv H
    0 [] [] 0 ⟨emptyTable,[],[]⟩

/-- Runtime hq is the ONE adversary work hypothesis. It counts all adversary
queries, including cached/repeated ones, but no honest/simulator/verifier work. -/
theorem operational_paid_mass_semantic
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (Q_H : Nat)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H : Bytes → State, (eval H (erase P)).2.1.hashCalls ≤ Q_H) →
    lazyMean (observe P) emptyTable (fun r => indicator (PaidHit r.2)) ≤
      (Q_H : ℚ) * AspisPerStep.RowStarts.capMax := by
  intro P hq
  have equality : lazyMean (observe P) emptyTable (fun r => indicator (PaidHit r.2)) =
      lazyMean (AspisRR.MarkedMass.erase (mark (choose .adversary) P)) emptyTable
        (fun r => indicator (AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
          (AspisCharge40.classifier40 AspisOneTx.decodePairS) (mark (choose .adversary) P) emptyTable r.1)) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    rw [eval_observe]
    apply indicator_iff
    simp only [PaidHit, snapshot]
    rw [loggedHit_eq]
    simp only [OriginHit, List.append_nil, erase_mark]
  rw [equality]
  apply AspisRR.MarkedMass.paid_hit_mass_of_work _ _ _ AspisPerStep.RowStarts.capMax_nonneg
  · intro a T own pend g decoded
    exact (AspisCharge40.decFinal_le_charge40 AspisOneTx.decodePairS a T own pend g decoded).trans
      (AspisRowStarts40.charge40_le_capMax a T)
  · intro H
    have ce : complete emptyTable H = H := by funext a; rfl
    rw [ce]
    rw [paid_work_counter]
    exact hq H

#check @paid_work_counter
#print axioms paid_work_counter
#check @operational_paid_mass_semantic
#print axioms operational_paid_mass_semantic
end AspisRR.VisitTrace
end
