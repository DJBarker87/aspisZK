import AspisRR98SimulatorReads

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round98
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
variable {O R : Type}
attribute [local instance] Classical.propDecidable

def NoVerifier (H : Bytes → State) : Trace SRun O → Prop
  | .done _ => True
  | .ask origin a next => origin ≠ .verifier ∧ NoVerifier H (next (H a))
  | .visit _ _ _ next => NoVerifier H next

theorem noVerifier_seq (H : Bytes → State) (T : Trace SRun O) (k : O → Trace SRun R)
    (first : NoVerifier H T) (last : NoVerifier H (k (run H T).2.1)) : NoVerifier H (seq T k) := by
  induction T with
  | done o => exact last
  | ask origin a next ih => exact ⟨first.1,ih (H a) first.2 last⟩
  | visit x h c next ih => exact ih first last

theorem noVerifier_lift (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (different : origin ≠ .verifier) : NoVerifier H (VisitTrace.lift origin P) := by
  induction P with
  | done o => trivial
  | ask a next ih => exact ⟨different,ih (H a)⟩

theorem noVerifier_game {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    NoVerifier H (VisitTrace.game sample code nc pc adv j xs hs q h) := by
  induction adv generalizing j xs hs q h with
  | output f => trivial
  | hash a k ih => exact ⟨by decide,ih (H a) j xs hs (q+1) _⟩
  | prove x w k ih =>
    by_cases rel : LiteralProtocol.relation x w
    · rw [VisitTrace.game,if_pos rel,VisitTrace.invoke]
      apply noVerifier_seq H _ _ (noVerifier_lift H .simulator _ (by decide))
      exact ih _ (j+1) _ _ q _
    · rw [VisitTrace.game,if_neg rel]
      exact ih none (j+1) _ _ q _
  | prove_h i k ih =>
    unfold VisitTrace.game
    apply noVerifier_seq H _ _ (noVerifier_lift H .sampler _ (by decide))
    unfold VisitTrace.invoke
    apply noVerifier_seq H _ _ (noVerifier_lift H .simulator _ (by decide))
    exact ih _ (j+1) _ _ q _

theorem cut_noVerifier (H : Bytes → State) (T : Trace SRun O) (good : NoVerifier H T)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) (f : Round72.QueryCut)
    (cut : f ∈ Round72.cuts H T log calls) : f.origin ≠ .verifier := by
  induction T generalizing log calls with
  | done o => cases cut
  | ask origin a next ih =>
    rcases List.mem_cons.mp cut with eq | rest
    · subst f; exact good.1
    · exact ih (H a) good.2 _ _ rest
  | visit x h c next ih => exact ih good _ _ cut

theorem cut_simInput (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) (f : Round72.QueryCut)
    (cut : f ∈ Round72.cuts H T log calls) (sim : f.origin = .simulator) : f.address ∈ simInputs H T := by
  induction T generalizing log calls with
  | done o => cases cut
  | ask origin a next ih =>
    rcases List.mem_cons.mp cut with eq | rest
    · subst f
      change origin = .simulator at sim
      simp [simInputs,sim]
    · have tail := ih (H a) _ _ rest
      by_cases hs : origin = .simulator <;> simp [simInputs,hs,tail]
  | visit x h c next ih => exact ih _ _ cut

theorem verifier_cut_calls (H : Bytes → State) (P : Program Bytes State O) (k : O → R)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) (f : Round72.QueryCut)
    (cut : f ∈ Round72.cuts H (seq (VisitTrace.lift .verifier P) (fun o => .done (k o))) log calls) :
    f.origin = .verifier ∧ f.beforeCalls = calls := by
  induction P generalizing log calls with
  | done o => cases cut
  | ask a next ih =>
    rcases List.mem_cons.mp cut with eq | rest
    · subst f; exact ⟨rfl,rfl⟩
    · exact ih (H a) _ calls rest

#print axioms noVerifier_seq
#print axioms noVerifier_lift
#print axioms noVerifier_game
#print axioms cut_noVerifier
#print axioms cut_simInput
#print axioms verifier_cut_calls
end AspisRR.Round98
end
