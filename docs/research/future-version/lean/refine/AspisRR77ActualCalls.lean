import AspisRR77TranscriptChained
import AspisRR26VisitSupport

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round77
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open AspisR1 OraclePortStoredExperimentC4
open PVSim.Round23 PVSim.Round23.Provenance
variable {Seed O R : Type}
attribute [local instance] Classical.propDecidable

/-- Derived interpreter invariant: all visited statements are retained by the
terminal names projection. Not a hypothesis on code or on the experiment. -/
def Named (H : Bytes → State) (names : O → List Public) : List Public → Trace SRun O → Prop
  | xs,.done o => ∀ x ∈ xs, x ∈ names o
  | xs,.ask _ a next => Named H names xs (next (H a))
  | xs,.visit x _ _ next => Named H names (x::xs) next

theorem named_weaken (H : Bytes → State) (names : O → List Public)
    (xs ys : List Public) (sub : ∀ x ∈ xs, x ∈ ys) (T : Trace SRun O)
    (good : Named H names ys T) : Named H names xs T := by
  induction T generalizing xs ys with
  | done o => exact fun x hx => good x (sub x hx)
  | ask origin a next ih => exact ih (H a) xs ys sub good
  | visit x h c next ih =>
    apply ih (x::xs) (x::ys) _ good
    intro y hy
    rcases List.mem_cons.mp hy with eq | mem
    · exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons_of_mem _ (sub y mem)

theorem named_lift (H : Bytes → State) (names : R → List Public) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (k : O → Trace SRun R) (xs : List Public)
    (tail : Named H names xs (k (eval H P).2)) : Named H names xs (seq (lift origin P) k) := by
  induction P with
  | done o => exact tail
  | ask a next ih => exact ih (H a) tail

theorem named_retained (H : Bytes → State) (names : O → List Public)
    (xs : List Public) (T : Trace SRun O) (good : Named H names xs T) :
    ∀ x ∈ xs, x ∈ names (VisitTrace.run H T).2.1 := by
  induction T generalizing xs with
  | done o => exact good
  | ask origin a next ih => exact ih (H a) xs good
  | visit y h c next ih => exact fun x hx => ih (y::xs) good x (List.mem_cons_of_mem _ hx)

theorem named_member (H : Bytes → State) (names : O → List Public)
    (xs : List Public) (T : Trace SRun O) (good : Named H names xs T)
    (v : Invocation SRun) (member : v ∈ (VisitTrace.run H T).2.2.2) :
    v.publicInput ∈ names (VisitTrace.run H T).2.1 := by
  induction T generalizing xs with
  | done o => cases member
  | ask origin a next ih => exact ih (H a) xs good member
  | visit x h c next ih =>
    rcases List.mem_cons.mp member with eq | mem
    · subst v
      exact named_retained H names (x::xs) next good x (by simp)
    · exact ih (x::xs) good mem

theorem named_game (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) :
    Named H Outcome.queried xs (VisitTrace.game sample code nc pc adv j xs hs q h) := by
  induction adv generalizing j xs hs q h with
  | output f => exact fun x hx => hx
  | hash a k ih => exact ih (H a) j xs hs (q+1) _
  | prove x w k ih =>
    by_cases rel : LiteralProtocol.relation x w
    · rw [VisitTrace.game,if_pos rel,VisitTrace.invoke]
      apply named_lift
      exact ih _ (j+1) (x::xs) hs q _
    · rw [VisitTrace.game,if_neg rel]
      exact named_weaken H Outcome.queried xs (x::xs) (by intro y hy; simp [hy]) _
        (ih none (j+1) (x::xs) hs q _)
  | prove_h i k ih =>
    unfold VisitTrace.game
    apply named_lift
    unfold VisitTrace.invoke
    apply named_lift
    exact ih _ (j+1) _ _ q _

theorem named_experiment (H : Bytes → State) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (T : Trace SRun Outcome) (xs : List Public)
    (good : Named H Outcome.queried xs T) :
    Named H (fun o : Outcome × Bool => o.1.queried) xs (VisitTrace.experiment D d T) := by
  induction T generalizing xs with
  | done o =>
    apply named_lift
    exact good
  | ask origin a next ih => exact ih (H a) xs good
  | visit x h c next ih => exact ih (x::xs) good

def Executed (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Trace SRun O → Prop
  | .done _ => True
  | .ask _ a next => Executed H code (next (H a))
  | .visit x h c next =>
      (∃ seed, TableAgrees H h.table ∧ (eval H (code seed x h)).2 = c ∧
        (eval H (code seed x h)).1 = c.log) ∧ Executed H code next

theorem executed_lift (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (origin : VisitTrace.Origin) (P : Program Bytes State O) (k : O → Trace SRun R)
    (tail : Executed H code (k (eval H P).2)) : Executed H code (seq (lift origin P) k) := by
  induction P with
  | done o => exact tail
  | ask a next ih => exact ih (H a) tail

theorem executed_invoke (H : Bytes → State) (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code) (t : Fin n) (x : Public) (h : History)
    (agree : TableAgrees H h.table) (k : Reply → History → Trace SRun O)
    (tail : ∀ reply hh, TableAgrees H hh.table → Executed H code (k reply hh)) :
    Executed H code (VisitTrace.invoke (code t) x h k) := by
  unfold VisitTrace.invoke
  apply executed_lift
  have logged := (provider.2 t x h H).1
  rw [complete_agrees H h.table agree] at logged
  have good := track_agrees H (code t x h) h agree
  rw [track_eval] at good ⊢
  exact ⟨⟨t,agree,rfl,logged.symm⟩,tail _ _ good⟩

theorem executed_game (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code) (nc pc : Nat → Fin n)
    (adv : Adversary) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (agree : TableAgrees H h.table) :
    Executed H code (VisitTrace.game sample code nc pc adv j xs hs q h) := by
  induction adv generalizing j xs hs q h with
  | output f => trivial
  | hash a k ih => exact ih (H a) j xs hs (q+1) _ (agrees_put H h.table agree a)
  | prove x w k ih =>
    by_cases rel : LiteralProtocol.relation x w
    · rw [VisitTrace.game,if_pos rel]
      apply executed_invoke H n c code provider (pc j) x h agree
      intro reply hh good
      exact ih reply (j+1) (x::xs) hs q _ good
    · rw [VisitTrace.game,if_neg rel]
      exact ih none (j+1) (x::xs) hs q _ agree
  | prove_h i k ih =>
    unfold VisitTrace.game
    apply executed_lift
    have good := track_agrees H (sample i (nc j)) h agree
    rw [track_eval] at good ⊢
    apply executed_invoke H n c code provider (pc j) _ _ good
    intro reply hh good'
    exact ih reply (j+1) _ _ q _ good'

theorem executed_experiment (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (D : LiteralByteProtocol.Decoder) (d : Decision) (T : Trace SRun Outcome)
    (good : Executed H code T) : Executed H code (VisitTrace.experiment D d T) := by
  induction T with
  | done o => apply executed_lift; trivial
  | ask origin a next ih => exact ih (H a) good
  | visit x h c next ih => exact ⟨good.1,ih good.2⟩

theorem executed_member (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (T : Trace SRun O) (good : Executed H code T)
    (v : Invocation SRun) (member : v ∈ (VisitTrace.run H T).2.2.2) :
    ∃ seed, TableAgrees H v.history.table ∧
      (eval H (code seed v.publicInput v.history)).2 = v.call ∧
      (eval H (code seed v.publicInput v.history)).1 = v.call.log := by
  induction T with
  | done o => cases member
  | ask origin a next ih => exact ih (H a) good member
  | visit x h c next ih =>
    rcases List.mem_cons.mp member with eq | mem
    · subst v; exact good.1
    · exact ih good.2 mem

#print axioms named_weaken
#print axioms named_lift
#print axioms named_retained
#print axioms named_member
#print axioms named_game
#print axioms named_experiment
#print axioms executed_lift
#print axioms executed_invoke
#print axioms executed_game
#print axioms executed_experiment
#print axioms executed_member
end AspisRR.Round77
end
