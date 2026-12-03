import AspisRR26VisitAssembly
import AspisRRSalt28Run

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt43
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11
attribute [local instance] Classical.propDecidable

section Generic
variable {Tape O R : Type}

def VAgree (H : Bytes → State) : Trace Tape O → Prop
  | .done _ => True
  | .ask _ a next => VAgree H (next (H a))
  | .visit _ h _ next => TableAgrees H h.table ∧ VAgree H next

theorem vagree_lift (H : Bytes → State) (origin : VisitTrace.Origin) (P : Program Bytes State O)
    (k : O → Trace Tape R) (tail : VAgree H (k (eval H P).2)) :
    VAgree H (seq (lift origin P) k) := by
  induction P with
  | done o => exact tail
  | ask a next ih => exact ih (H a) tail

theorem vagree_seq (H : Bytes → State) (P : Trace Tape O) (k : O → Trace Tape R)
    (head : VAgree H P) (tail : VAgree H (k (eval H (erase P)).2)) :
    VAgree H (seq P k) := by
  induction P with
  | done o => exact tail
  | ask origin a next ih => exact ih (H a) head tail
  | visit x h r next ih => exact ⟨head.1, ih head.2 tail⟩

theorem vagree_invoke (H : Bytes → State)
    (code : Public → History → Program Bytes State (JointCall Tape))
    (x : Public) (h : History) (agree : TableAgrees H h.table)
    (k : Reply → History → Trace Tape O)
    (tail : ∀ reply hh, TableAgrees H hh.table → VAgree H (k reply hh)) :
    VAgree H (invoke code x h k) := by
  unfold invoke
  apply vagree_lift
  have good := track_agrees H (code x h) h agree
  rw [track_eval] at good ⊢
  exact ⟨agree, tail _ _ good⟩

theorem vagree_game {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table) :
    VAgree H (VisitTrace.game sample code nc pc adv j xs hs q h) := by
  induction adv generalizing j xs hs q h with
  | output f => trivial
  | hash a k ih =>
      exact ih (H a) j xs hs (q+1)
        ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
        (agrees_put H h.table agree a)
  | prove x w k ih =>
      by_cases rel : LiteralProtocol.relation x w
      · rw [VisitTrace.game, if_pos rel]
        apply vagree_invoke H (code (pc j)) x h agree
        intro reply hh good
        exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good
      · rw [VisitTrace.game, if_neg rel]
        exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies ++ [none]⟩ agree
  | prove_h i k ih =>
      unfold VisitTrace.game
      apply vagree_lift
      have good := track_agrees H (sample i (nc j)) h agree
      rw [track_eval] at good ⊢
      apply vagree_invoke H (code (pc j)) _ _ good
      intro reply hh good'
      exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good'

theorem vagree_experiment (H : Bytes → State) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Trace Tape Outcome) (head : VAgree H P) : VAgree H (VisitTrace.experiment D d P) := by
  apply vagree_seq H P _ head
  apply vagree_lift
  trivial

theorem vagree_member (H : Bytes → State) (P : Trace Tape O) (agree : VAgree H P)
    (v : Invocation Tape) (member : v ∈ (run H P).2.2.2) : TableAgrees H v.history.table := by
  induction P with
  | done o => cases member
  | ask origin a next ih => exact ih (H a) agree member
  | visit x h r next ih =>
      rcases List.mem_cons.mp member with eq | member
      · subst v; exact agree.1
      · exact ih agree.2 member

end Generic

/-- Every visit starts with an oracle-consistent table, for any sampler and
    instrumented call code. In particular, this applies to any future indexed
    code plugged into this same campaign construction. -/
theorem campaign_visit_agree {Tape Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (dec : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (v : Invocation Tape)
    (hv : v ∈ (run H (VisitTrace.experiment dec AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 Round168.Fixed.initial))).2.2.2) :
    TableAgrees H v.history.table := by
  apply vagree_member H _ _ v hv
  apply vagree_experiment
  apply vagree_game
  intro a w hit
  simp [Round168.Fixed.initial, emptyTable] at hit

/-- The existing saved-leaf run has the same visit invariant. -/
theorem genR3S_visit_agree {n : Nat} (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (v : Invocation SRun)
    (hv : v ∈ (run H (RoundSalt28.genR3S' D tape C dec)).2.2.2) :
    TableAgrees H v.history.table := by
  exact campaign_visit_agree _ _ _ _ _ _ H v hv

#print axioms vagree_lift
#print axioms vagree_seq
#print axioms vagree_invoke
#print axioms vagree_game
#print axioms vagree_experiment
#print axioms vagree_member
#print axioms campaign_visit_agree
#print axioms genR3S_visit_agree
end AspisRR.RoundSalt43
end
