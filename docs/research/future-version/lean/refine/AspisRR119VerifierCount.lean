import AspisRR117Count
import AspisRR33WorkLedger

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round119
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Gate occurrences are a subset of the issued verifier reads, including cache hits. -/
theorem verifier_subset (xs : List Round72.QueryCut) :
    Round117.verifierCount xs ≤ (xs.filter (fun f => f.origin = .verifier)).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons f xs ih =>
    by_cases g : Round116.Gate (Round105.prefixOfCut f) <;>
      by_cases o : f.origin = .verifier <;>
        simp_all [Round117.verifierCount,List.filter] <;> omega

theorem verifier_reads {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    ((Round72.cuts H T log calls).filter (fun f => f.origin = .verifier)).length =
      originWork .verifier H T := by
  induction T generalizing log calls with
  | done o => rfl
  | ask origin a next ih =>
    simp only [Round72.cuts,originWork,mark,AspisRR.MarkedMass.work]
    by_cases eq : origin = .verifier <;>
      simp [List.filter,eq,choose,ih,Nat.add_comm,originWork] at *
  | visit x h c next ih => exact ih log (calls ++ [⟨x,h,c,(run H next).1⟩])

/-- No verifier-origin read is issued by the pre-verification game. -/
theorem game_verifier_zero {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) :
    originWork .verifier H (VisitTrace.game sample code nc pc adv j xs hs q h) = 0 := by
  induction adv generalizing j xs hs q h with
  | output f => rfl
  | hash a k ih =>
    simpa only [VisitTrace.game,originWork,mark,choose,reduceCtorEq,decide_false,
      AspisRR.MarkedMass.work,Bool.false_eq_true,ite_false,Nat.zero_add]
      using ih (H a) j xs hs (q+1) ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
  | prove x w k ih =>
    by_cases rel : LiteralProtocol.relation x w
    · simp only [VisitTrace.game,if_pos rel,invoke,originWork_seq,originWork_lift,
        reduceCtorEq,ite_false,Nat.zero_add,originWork_visit]
      apply ih
    · simp only [VisitTrace.game,if_neg rel]; apply ih
  | prove_h i k ih =>
    simp only [VisitTrace.game,invoke,originWork_seq,originWork_lift,
      reduceCtorEq,ite_false,Nat.zero_add,originWork_visit]
    apply ih

/-- The existing 1111 issued-read bound also bounds the unchanged prefix gate. -/
theorem operational_verifier_bound {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    Round117.verifierCount (Round72.cuts H T [] []) ≤
      ((Round72.cuts H T [] []).filter (fun f => f.origin = .verifier)).length ∧
    ((Round72.cuts H T [] []).filter (fun f => f.origin = .verifier)).length ≤ 1111 := by
  intro T
  refine ⟨verifier_subset _,?_⟩
  rw [verifier_reads]
  simp only [T,VisitTrace.experiment,originWork_seq,originWork_lift,
    ite_true,originWork_done,Nat.add_zero]
  rw [game_verifier_zero,Nat.zero_add]
  exact AspisR33.verifier_issued D _ H _ _

theorem operational_count {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (Q_H Q_S : Nat) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    Round117.gateCount (Round72.cuts H T [] []) ≤ Q_H + Q_S + 1111 := by
  intro T hb sb
  have paid := Round117.operational_paid_accounting H sample code nc pc adv D Q_H Q_S hb sb
  have bound := operational_verifier_bound H sample code nc pc adv D
  dsimp only at paid bound
  omega

#print axioms verifier_subset
#print axioms verifier_reads
#print axioms game_verifier_zero
#print axioms operational_verifier_bound
#print axioms operational_count
end AspisRR.Round119
end
