import AspisPrivacyCertificate62p1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeFactor33P
open PTOP.ComposeWidths35P PTOP.ComposeFactor39P PTOP.ComposeArithmetic27P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- A publishing call identifies the actual reached attempt and threaded store.
The named premise `published` is the observed publishing branch. -/
theorem published_reached62 {C D : Type} (H : Hash) (s : CallInputs21 C D) :
    ∀ n k store j pub, (eval H (callCode21 s n k store)).2.outcome = .published j pub →
    ∃ st, Reached35 H s n k store j st ∧ (eval H (attemptCode21 s j st)).2.outcome = .published pub := by
  intro n
  induction n with
  | zero => intro k store j pub hp; simp [callCode21,eval] at hp
  | succ n ih =>
    intro k store j pub hp
    simp only [callCode21,eval_bind,record_eval] at hp
    generalize actual : eval H (attemptCode21 s k store) = av at hp
    cases branch : av.2.outcome with
    | refused why =>
      simp only [branch,eval_bind,eval,prependAttempt21] at hp
      obtain ⟨st,reached,attempt⟩ := ih (k+1) av.2.store j pub hp
      refine ⟨st,Reached35.next n k store why j st ?_ ?_,attempt⟩
      · rw [actual]; exact branch
      · simpa only [actual] using reached
    | terminal why => simp [branch,eval,terminalCall21,terminalOutcome21] at hp
    | published p =>
      simp only [branch,eval,terminalCall21,terminalOutcome21,CallOutcome21.published.injEq] at hp
      rcases hp with ⟨rfl,rfl⟩
      exact ⟨store,Reached35.here n k store,by rw [actual]; exact branch⟩

/-- The emitted publication's stage and reachability follow from the existing
Glob38 and publishing branch. No added readback or linking premise. -/
theorem glob_published_stage62 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) (k : Nat) (pub : Publication)
    (published : G.g.out.outcome = .published k pub) :
    let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    ∃ st, Reached35 H s 8 0 store k st ∧
      Nonempty (Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub) := by
  intro H
  have hp : (eval H (callCode21 s 8 0 store)).2.outcome = .published k pub := by
    have out := out_eq39 G
    unfold honestCallGuarded21 honestCall21 at out
    rw [if_pos G.precheck] at out
    rw [out]
    exact published
  obtain ⟨st,reached,attempt⟩ := published_reached62 H s 8 0 store k pub hp
  exact ⟨st,reached,stages27 H s k st pub attempt⟩

#print axioms published_reached62
#print axioms glob_published_stage62
end PTOP.AspisPrivacyCertificate62
