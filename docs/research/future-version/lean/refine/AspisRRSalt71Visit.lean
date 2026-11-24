import AspisRRSalt70Install

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt71
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt46 AspisRR.RoundSalt61 AspisRR.RoundSalt65
open AspisRR.RoundSalt66 AspisRR.RoundSalt68 AspisRR.RoundSalt70
attribute [local instance] Classical.propDecidable

section Generic
variable {Tape O R : Type}
def Calls (K : Bytes → State) (code : Public → History → Program Bytes State (JointCall Tape)) : Trace Tape O → Prop
  | .done _ => True
  | .ask _ a next => Calls K code (next (K a))
  | .visit x h c next => c = (eval K (code x h)).2 ∧ Calls K code next

theorem calls_lift (K : Bytes → State) (code : Public → History → Program Bytes State (JointCall Tape))
    (origin : VisitTrace.Origin) (P : Program Bytes State O) (k : O → Trace Tape R)
    (tail : Calls K code (k (eval K P).2)) : Calls K code (seq (lift origin P) k) := by
  induction P with
  | done o => exact tail
  | ask a next ih => exact ih (K a) tail

theorem calls_seq (K : Bytes → State) (code : Public → History → Program Bytes State (JointCall Tape))
    (P : Trace Tape O) (k : O → Trace Tape R) (head : Calls K code P)
    (tail : Calls K code (k (eval K (erase P)).2)) : Calls K code (seq P k) := by
  induction P with
  | done o => exact tail
  | ask origin a next ih => exact ih (K a) head tail
  | visit x h c next ih => exact ⟨head.1, ih head.2 tail⟩

theorem calls_invoke (K : Bytes → State) (code : Public → History → Program Bytes State (JointCall Tape))
    (x : Public) (h : History) (k : Reply → History → Trace Tape O)
    (tail : ∀ reply hh, Calls K code (k reply hh)) : Calls K code (invoke code x h k) := by
  unfold invoke
  apply calls_lift
  rw [track_eval]
  exact ⟨rfl, tail _ _⟩

theorem calls_game {Seed : Type} (K : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Public → History → Program Bytes State (JointCall Tape)) (nc pc : Nat → Seed)
    (adv : Adversary) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    Calls K code (VisitTrace.game sample (fun _ => code) nc pc adv j xs hs q h) := by
  induction adv generalizing j xs hs q h with
  | output f => trivial
  | hash a k ih => exact ih (K a) _ _ _ _ _
  | prove x w k ih =>
      by_cases rel : LiteralProtocol.relation x w
      · rw [VisitTrace.game, if_pos rel]
        apply calls_invoke
        intro reply hh
        exact ih reply _ _ _ _ _
      · rw [VisitTrace.game, if_neg rel]
        exact ih none _ _ _ _ _
  | prove_h i k ih =>
      unfold VisitTrace.game
      apply calls_lift
      apply calls_invoke
      intro reply hh
      exact ih reply _ _ _ _ _

theorem calls_member (K : Bytes → State) (code : Public → History → Program Bytes State (JointCall Tape))
    (P : Trace Tape O) (good : Calls K code P) (v : Invocation Tape)
    (hv : v ∈ (run K P).2.2.2) : v.call = (eval K (code v.publicInput v.history)).2 := by
  induction P with
  | done o => cases hv
  | ask origin a next ih => exact ih (K a) good hv
  | visit x h c next ih =>
      rcases List.mem_cons.mp hv with eq | hv
      · subst v; exact good.1
      · exact ih good.2 hv
end Generic

theorem visit_call {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) :
    v.call = (eval K (callCodeI nodeC D tape 0 v.publicInput v.history)).2 := by
  have good : Calls K (fun x h => callCodeI nodeC D tape 0 x h) (genI nodeC D tape C dec) := by
    unfold genI VisitTrace.experiment
    apply calls_seq
    · exact calls_game K _ _ _ _ _ _ _ _ _ _
    · apply calls_lift
      trivial
  exact calls_member K _ _ good v hv

#print axioms calls_lift
#print axioms calls_seq
#print axioms calls_invoke
#print axioms calls_game
#print axioms calls_member
#print axioms visit_call
end AspisRR.RoundSalt71
end
