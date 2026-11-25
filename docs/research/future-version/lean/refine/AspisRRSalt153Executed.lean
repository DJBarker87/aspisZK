import AspisRRSalt152Fields

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt153
open AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt143 AspisRR.RoundSalt145
open AspisRR.RoundSalt146 AspisRR.RoundSalt149
attribute [local irreducible] family forcedBuild

/-- Membership in the retained retry history identifies an actual evaluation,
including rejection and terminal-error attempts. -/
theorem executed_attempt (a : Nat → Program Bytes State AttemptTrace)
    (H : Bytes → State) (r k j : Nat) (t : AttemptTrace)
    (mem : (j,t) ∈ (eval H (loop a k r)).2.attempts) :
    t = (eval H (a j)).2 := by
  induction r generalizing k with
  | zero =>
    simp only [loop,eval_bind,eval,stop] at mem
    cases List.mem_singleton.mp mem
    rfl
  | succ r ih =>
    cases hv : (eval H (a k)).2.verdict with
    | none =>
      simp only [loop,eval_bind,hv,eval,stop] at mem
      cases List.mem_singleton.mp mem
      rfl
    | some v => cases v with
      | false =>
        simp only [loop,eval_bind,hv,eval,finish] at mem
        rcases List.mem_cons.mp mem with head | tail
        · cases head; rfl
        · exact ih (k+1) tail
      | true =>
        simp only [loop,eval_bind,hv,eval,stop] at mem
        cases List.mem_singleton.mp mem
        rfl

/-- The completed build of an executed attempt is the corresponding forced
diagnostic, with the actual dependent payloads and transcript answers. -/
theorem completed_attempt {Private : Type} (D : OrderedData Private)
    (m : Nat) (s : CallSeeds) (k : Nat) (H : Bytes → State) (b : Built)
    (completed : (eval H (attempt D m s k)).2.built = some b) :
    b = (eval H (forcedBuild D m s k)).2 := by
  unfold attempt attemptCore at completed
  cases he : D.early (D.privateInput m k) with
  | none => simp only [he,eval] at completed; cases completed
  | some v => cases v with
    | false => simp only [he,eval] at completed; cases completed
    | true =>
      simp only [he,eval_bind,eval] at completed
      have eq := Option.some.inj completed
      exact eq.symm.trans (by
        simp only [forcedBuild,eval_bind,eval])

/-- Completion cannot select a diagnostic for an unexecuted attempt. -/
theorem executed_completed_diagnostic {Private : Type} (D : OrderedData Private)
    (m : Nat) (s : CallSeeds) (k : Nat) (H : Bytes → State)
    (t : AttemptTrace) (b : Built)
    (entered : (k,t) ∈ (eval H (enrichedCall D m s)).2.attempts)
    (completed : t.built = some b) :
    b = (eval H (forcedBuild D m s k)).2 := by
  have actual := executed_attempt (attempt D m s) H 7 0 k t entered
  exact completed_attempt D m s k H b (actual ▸ completed)

#print axioms executed_attempt
#print axioms completed_attempt
#print axioms executed_completed_diagnostic
end AspisRR.RoundSalt153
end
