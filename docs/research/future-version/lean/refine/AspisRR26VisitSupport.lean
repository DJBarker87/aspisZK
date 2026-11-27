import AspisRR26JointSupport

set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open AspisR1 OraclePortStoredExperimentC4
variable {Tape O R : Type}
attribute [local instance] Classical.propDecidable

/-- Execution invariant used only in this proof. It is derived below from
JointLaw on the actual tree, not exported as a new simulator contract. -/
def Supported (H : Bytes → State) (S : AspisRR.Repaired.Simulator Tape) :
    Trace Tape O → Prop
  | .done _ => True
  | .ask _ a next => Supported H S (next (H a))
  | .visit x h r next => (∃ weight, (r,weight) ∈ S x h ∧ 0 < weight) ∧ Supported H S next

theorem supported_lift (H : Bytes → State) (S : AspisRR.Repaired.Simulator Tape)
    (origin : Origin) (P : Program Bytes State O) (k : O → Trace Tape R)
    (tail : Supported H S (k (eval H P).2)) :
    Supported H S (seq (lift origin P) k) := by
  induction P with
  | done o => exact tail
  | ask a next ih => exact ih (H a) tail

theorem supported_seq (H : Bytes → State) (S : AspisRR.Repaired.Simulator Tape)
    (P : Trace Tape O) (k : O → Trace Tape R) (head : Supported H S P)
    (tail : Supported H S (k (eval H (erase P)).2)) :
    Supported H S (seq P k) := by
  induction P with
  | done o => exact tail
  | ask origin a next ih => exact ih (H a) head tail
  | visit x h r next ih => exact ⟨head.1,ih head.2 tail⟩

theorem supported_invoke (H : Bytes → State) (n : Nat)
    (S : AspisRR.Repaired.Simulator Tape)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (law : ConditionalTableLawFixed S n code) (t : Fin n) (x : Public) (h : History)
    (agree : TableAgrees H h.table) (k : Reply → History → Trace Tape O)
    (tail : ∀ reply hh, TableAgrees H hh.table → Supported H S (k reply hh)) :
    Supported H S (invoke (code t) x h k) := by
  unfold invoke
  apply supported_lift
  have good := track_agrees H (code t x h) h agree
  rw [track_eval] at good ⊢
  exact ⟨joint_eval_supported H n S code law t x h agree,tail _ _ good⟩

theorem supported_game (H : Bytes → State) (n : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (S : AspisRR.Repaired.Simulator Tape)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (law : ConditionalTableLawFixed S n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table) :
    Supported H S (game sample code nc pc adv j xs hs q h) := by
  induction adv generalizing j xs hs q h with
  | output f => trivial
  | hash a k ih =>
      exact ih (H a) j xs hs (q+1)
        ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
        (agrees_put H h.table agree a)
  | prove x w k ih =>
      by_cases rel : LiteralProtocol.relation x w
      · rw [game, if_pos rel]
        apply supported_invoke H n S code law (pc j) x h agree
        intro reply hh good
        exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good
      · rw [game, if_neg rel]
        exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies ++ [none]⟩ agree
  | prove_h i k ih =>
      unfold game
      apply supported_lift
      have good := track_agrees H (sample i (nc j)) h agree
      rw [track_eval] at good ⊢
      apply supported_invoke H n S code law (pc j) _ _ good
      intro reply hh good'
      exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good'

theorem supported_experiment (H : Bytes → State) (S : AspisRR.Repaired.Simulator Tape)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Trace Tape Outcome)
    (head : Supported H S P) : Supported H S (experiment D d P) := by
  apply supported_seq H S P _ head
  apply supported_lift
  trivial

theorem supported_member (H : Bytes → State) (S : AspisRR.Repaired.Simulator Tape)
    (P : Trace Tape O) (supported : Supported H S P)
    (v : Invocation Tape) (member : v ∈ (run H P).2.2.2) :
    ∃ weight, (v.call,weight) ∈ S v.publicInput v.history ∧ 0 < weight := by
  induction P with
  | done o => cases member
  | ask origin a next ih => exact ih (H a) supported member
  | visit x h r next ih =>
      rcases List.mem_cons.mp member with eq | member
      · subst v; exact supported.1
      · exact ih supported.2 member

/-- Positive joint support is derived for every actual visit, with no
support callback, no record-only replacement and no union over the calls. -/
theorem operational_visit_support (H : Bytes → State) (n : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (S : AspisRR.Repaired.Simulator Tape)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (law : ConditionalTableLawFixed S n code)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    ∀ v ∈ (run H P).2.2.2,
      ∃ weight, (v.call,weight) ∈ S v.publicInput v.history ∧ 0 < weight := by
  dsimp only
  intro v member
  apply supported_member H S _ _ v member
  apply supported_experiment
  exact supported_game H n sample S code law nc pc adv 0 [] [] 0
    ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv)

#check @supported_lift
#print axioms supported_lift
#check @supported_seq
#print axioms supported_seq
#check @supported_invoke
#print axioms supported_invoke
#check @supported_game
#print axioms supported_game
#check @supported_experiment
#print axioms supported_experiment
#check @supported_member
#print axioms supported_member
#check @operational_visit_support
#print axioms operational_visit_support
end AspisRR.VisitTrace
end
