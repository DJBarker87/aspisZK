import AspisRR26OperationalVisits

/-! Prefix/call/suffix assembly on the same chronological interpreter trace.
The only simulator assumption is the existing chronological-provider row. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open AspisR1 OraclePortStoredExperimentC4
variable {Tape Seed O R : Type}
attribute [local instance] Classical.propDecidable

def TableAgrees (H : Bytes → State) (t : Table Bytes State) : Prop :=
  ∀ a v, t a = some v → v = H a

theorem agrees_put (H : Bytes → State) (t : Table Bytes State)
    (agree : TableAgrees H t) (a : Bytes) : TableAgrees H (put t a (H a)) := by
  intro b v hv
  by_cases eq : b = a
  · subst b; simpa only [put, ite_true, Option.some.injEq] using hv.symm
  · exact agree b v (by simpa only [put, if_neg eq] using hv)

theorem complete_agrees (H : Bytes → State) (t : Table Bytes State)
    (agree : TableAgrees H t) : complete t H = H := by
  funext a
  cases ht : t a with
  | none => simp only [complete, ht, Option.getD_none]
  | some v => simp only [complete, ht, Option.getD_some]; exact agree a v ht

theorem track_agrees (H : Bytes → State) (P : Program Bytes State O)
    (h : History) (agree : TableAgrees H h.table) :
    TableAgrees H (eval H (track P h)).2.2.table := by
  induction P generalizing h with
  | done o => exact agree
  | ask a next ih => exact ih (H a) _ (agrees_put H h.table agree a)

/-- Deterministic event-position invariant; proved for the operational tree
below. It is not an extra theorem premise on a simulator or an observer. -/
def Aligned (H : Bytes → State) : List (Bytes × State) → Trace Tape O → Prop
  | _, .done _ => True
  | before, .ask _ a next => Aligned H (before ++ [(a,H a)]) (next (H a))
  | before, .visit _ h r next => before = h.log ++ r.log ∧ Aligned H before next

theorem aligned_lift (H : Bytes → State) (origin : Origin)
    (P : Program Bytes State O) (k : O → Trace Tape R) (before : List (Bytes × State))
    (tail : Aligned H (before ++ (eval H P).1) (k (eval H P).2)) :
    Aligned H before (seq (lift origin P) k) := by
  induction P generalizing before with
  | done o => simpa only [eval, erase, lift, seq, List.append_nil] using tail
  | ask a next ih =>
      apply ih (H a) (before ++ [(a,H a)])
      simpa only [eval, List.append_assoc, List.singleton_append] using tail

theorem aligned_seq (H : Bytes → State) (P : Trace Tape O)
    (k : O → Trace Tape R) (before : List (Bytes × State))
    (head : Aligned H before P)
    (tail : Aligned H (before ++ (eval H (erase P)).1) (k (eval H (erase P)).2)) :
    Aligned H before (seq P k) := by
  induction P generalizing before with
  | done o => simpa only [eval, erase, lift, seq, List.append_nil] using tail
  | ask origin a next ih =>
      apply ih (H a) _ head
      simpa only [erase, eval, List.append_assoc, List.singleton_append] using tail
  | visit x h r next ih => exact ⟨head.1,ih before head.2 tail⟩

theorem aligned_invoke (H : Bytes → State) (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code)
    (t : Fin n) (x : Public) (h : History) (agree : TableAgrees H h.table)
    (k : Reply → History → Trace Tape O)
    (tail : ∀ reply hh, TableAgrees H hh.table → Aligned H hh.log (k reply hh)) :
    Aligned H h.log (invoke (code t) x h k) := by
  unfold invoke
  apply aligned_lift
  have logged := (provider.2 t x h H).1
  rw [complete_agrees H h.table agree] at logged
  have tracked := track_agrees H (code t x h) h agree
  rw [track_eval] at tracked ⊢
  refine ⟨by rw [logged],?_⟩
  exact tail _ _ tracked

/-- Every actually reached simulator visit has its real pre-call log. Failed
relation gates create no fictitious calls. Sampler reads advance that history. -/
theorem aligned_game (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code)
    (nc pc : Nat → Fin n) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table) :
    Aligned H h.log (game sample code nc pc adv j xs hs q h) := by
  induction adv generalizing j xs hs q h with
  | output f => trivial
  | hash a k ih =>
      exact ih (H a) j xs hs (q+1)
        ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
        (agrees_put H h.table agree a)
  | prove x w k ih =>
      by_cases rel : LiteralProtocol.relation x w
      · rw [game, if_pos rel]
        apply aligned_invoke H n c code provider (pc j) x h agree
        intro reply hh good
        exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good
      · rw [game, if_neg rel]
        exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies ++ [none]⟩ agree
  | prove_h i k ih =>
      unfold game
      apply aligned_lift
      have good := track_agrees H (sample i (nc j)) h agree
      rw [track_eval] at good ⊢
      apply aligned_invoke H n c code provider (pc j) _ _ good
      intro reply hh good'
      exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good'

theorem aligned_experiment (H : Bytes → State) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (P : Trace Tape Outcome) (before : List (Bytes × State))
    (head : Aligned H before P) : Aligned H before (experiment D d P) := by
  apply aligned_seq H P _ before head
  apply aligned_lift
  trivial

/-- EXACT whole-trace decomposition, not just a membership/sublist claim. -/
theorem invocation_decomposition (H : Bytes → State) (P : Trace Tape O)
    (before : List (Bytes × State)) (aligned : Aligned H before P)
    (v : Invocation Tape) (member : v ∈ (run H P).2.2.2) :
    before ++ (run H P).1 = v.history.log ++ v.call.log ++ v.after := by
  induction P generalizing before with
  | done o => cases member
  | ask origin a next ih =>
      have eq := ih (H a) _ aligned member
      simpa only [run, List.append_assoc, List.singleton_append] using eq
  | visit x h r next ih =>
      rcases List.mem_cons.mp member with eq | member
      · subst v
        exact congrArg (fun log => log ++ (run H next).1) aligned.1
      · exact ih before aligned.2 member

/-- The complete-log premise of the repaired simulator collision theorem is
therefore derived for this instrumented operational game plus verifier. -/
theorem operational_visit_complete (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    ∀ v ∈ (run H P).2.2.2,
      (run H P).1 = v.history.log ++ v.call.log ++ v.after ∧
      (v.history.log ++ v.call.log).Sublist (run H P).1 := by
  dsimp only
  intro v member
  have aligned := aligned_experiment H D d _ []
    (aligned_game H n c sample code provider nc pc adv 0 [] [] 0
      ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
  have eq := invocation_decomposition H _ [] aligned v member
  simp only [List.nil_append] at eq
  exact ⟨eq,by rw [eq]; exact List.sublist_append_left _ _⟩

#check @agrees_put
#print axioms agrees_put
#check @complete_agrees
#print axioms complete_agrees
#check @track_agrees
#print axioms track_agrees
#check @aligned_lift
#print axioms aligned_lift
#check @aligned_seq
#print axioms aligned_seq
#check @aligned_invoke
#print axioms aligned_invoke
#check @aligned_game
#print axioms aligned_game
#check @aligned_experiment
#print axioms aligned_experiment
#check @invocation_decomposition
#print axioms invocation_decomposition
#check @operational_visit_complete
#print axioms operational_visit_complete
end AspisRR.VisitTrace
end
