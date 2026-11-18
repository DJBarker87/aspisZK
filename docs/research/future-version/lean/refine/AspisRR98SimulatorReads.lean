import AspisRR98ReplayCuts

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round98
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
variable {O R : Type}
attribute [local instance] Classical.propDecidable

def simInputs (H : Bytes → State) : Trace SRun O → List Bytes
  | .done _ => []
  | .ask origin a next => if origin = .simulator then a :: simInputs H (next (H a)) else simInputs H (next (H a))
  | .visit _ _ _ next => simInputs H next

abbrev dataCalls (H : Bytes → State) (T : Trace SRun O) :=
  (run H T).2.2.2.map Round57.invocationData

def SimCovered (H : Bytes → State) (T : Trace SRun O) : Prop :=
  ∀ a ∈ simInputs H T, ∃ x h call, (x,h,call) ∈ dataCalls H T ∧ a ∈ call.log.map Prod.fst

theorem simInputs_seq (H : Bytes → State) (T : Trace SRun O) (k : O → Trace SRun R) :
    simInputs H (seq T k) = simInputs H T ++ simInputs H (k (run H T).2.1) := by
  induction T with
  | done o => rfl
  | ask origin a next ih => by_cases hs : origin = .simulator <;> simp [seq,simInputs,run,hs,ih]
  | visit x h c next ih => exact ih

theorem dataCalls_seq (H : Bytes → State) (T : Trace SRun O) (k : O → Trace SRun R) :
    dataCalls H (seq T k) = dataCalls H T ++ dataCalls H (k (run H T).2.1) := by
  unfold dataCalls
  rw [← Round57.calls_scan,Round57.scan_seq]
  simp only [Round57.calls,List.filterMap_append]
  rw [← Round57.calls_scan H T,← Round57.calls_scan H (k (run H T).2.1)]
  rw [show (eval H (erase T)).2 = (run H T).2.1 from (congrArg Prod.snd (run_projection H T)).symm]
  rfl

theorem simCovered_seq (H : Bytes → State) (T : Trace SRun O) (k : O → Trace SRun R)
    (first : SimCovered H T) (last : SimCovered H (k (run H T).2.1)) : SimCovered H (seq T k) := by
  intro a mem
  rw [simInputs_seq] at mem
  rw [dataCalls_seq]
  rcases List.mem_append.mp mem with old | tail
  · obtain ⟨x,h,c,call,read⟩ := first a old
    exact ⟨x,h,c,List.mem_append_left _ call,read⟩
  · obtain ⟨x,h,c,call,read⟩ := last a tail
    exact ⟨x,h,c,List.mem_append_right _ call,read⟩

theorem simInputs_lift (H : Bytes → State) (origin : VisitTrace.Origin) (P : Program Bytes State O) :
    simInputs H (VisitTrace.lift (Tape := SRun) origin P) =
      if origin = .simulator then (eval H P).1.map Prod.fst else [] := by
  induction P with
  | done o => simp [simInputs,VisitTrace.lift,eval]
  | ask a next ih =>
    by_cases hs : origin = .simulator
    · subst origin
      simpa [simInputs,VisitTrace.lift,eval] using congrArg (List.cons a) (ih (H a))
    · simp [simInputs,VisitTrace.lift,eval,hs,ih]

theorem simCovered_other_lift (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (different : origin ≠ .simulator) :
    SimCovered H (VisitTrace.lift (Tape := SRun) origin P) := by
  intro a mem
  rw [simInputs_lift,if_neg different] at mem
  cases mem

theorem simCovered_invoke (H : Bytes → State) (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code) (seed : Fin n) (x : Public) (h : History)
    (agree : TableAgrees H h.table) (k : Reply → History → Trace SRun O)
    (tail : ∀ reply hh, TableAgrees H hh.table → SimCovered H (k reply hh)) :
    SimCovered H (VisitTrace.invoke (code seed) x h k) := by
  have logged := (provider.2 seed x h H).1
  rw [complete_agrees H h.table agree] at logged
  have good := track_agrees H (code seed x h) h agree
  rw [track_eval] at good
  unfold VisitTrace.invoke
  intro a mem
  rw [simInputs_seq,simInputs_lift,if_pos rfl] at mem
  rw [dataCalls_seq]
  have runLift := congrArg Prod.snd (run_projection H (VisitTrace.lift (Tape := SRun) .simulator (track (code seed x h) h)))
  simp only [erase_lift,track_eval] at runLift
  have output : (run H (VisitTrace.lift (Tape := SRun) .simulator (track (code seed x h) h))).2.1 =
      (eval H (track (code seed x h) h)).2 := by simpa only [track_eval] using runLift
  rw [output,track_eval] at mem ⊢
  rcases List.mem_append.mp mem with read | rest
  · refine ⟨x,h,(eval H (code seed x h)).2,List.mem_append_right _ ?_,?_⟩
    · simp [dataCalls,run,Round57.invocationData]
    · simpa only [logged] using read
  · obtain ⟨y,hh,call,member,read⟩ := tail _ _ good a rest
    exact ⟨y,hh,call,List.mem_append_right _ (by simpa [dataCalls,run] using List.mem_cons_of_mem _ member),read⟩

theorem simCovered_game (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code) (nc pc : Nat → Fin n) (adv : Adversary)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table) :
    SimCovered H (VisitTrace.game sample code nc pc adv j xs hs q h) := by
  induction adv generalizing j xs hs q h with
  | output f => intro a mem; cases mem
  | hash a k ih =>
    simpa only [VisitTrace.game,SimCovered,simInputs,dataCalls,run,reduceCtorEq,ite_false] using
      ih (H a) j xs hs (q+1) _ (agrees_put H h.table agree a)
  | prove x w k ih =>
    by_cases rel : LiteralProtocol.relation x w
    · rw [VisitTrace.game,if_pos rel]
      apply simCovered_invoke H n c code provider (pc j) x h agree
      intro reply hh good
      exact ih reply (j+1) (x::xs) hs q _ good
    · rw [VisitTrace.game,if_neg rel]
      exact ih none (j+1) (x::xs) hs q _ agree
  | prove_h i k ih =>
    unfold VisitTrace.game
    apply simCovered_seq H _ _ (simCovered_other_lift H .sampler _ (by decide))
    have good := track_agrees H (sample i (nc j)) h agree
    rw [track_eval] at good
    have output := congrArg Prod.snd (run_projection H (VisitTrace.lift (Tape := SRun) .sampler (track (sample i (nc j)) h)))
    simp only [erase_lift,track_eval] at output
    rw [output]
    apply simCovered_invoke H n c code provider (pc j) _ _ good
    intro reply hh good'
    exact ih reply (j+1) _ _ q _ good'

#print axioms simInputs_seq
#print axioms dataCalls_seq
#print axioms simCovered_seq
#print axioms simInputs_lift
#print axioms simCovered_other_lift
#print axioms simCovered_invoke
#print axioms simCovered_game
end AspisRR.Round98
end
