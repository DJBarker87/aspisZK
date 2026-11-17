import AspisCampaignPreparedCode
import AspisPinnedProgramAgreement

/-! Replay from the reified SOURCE digest-call log. This is deliberately not
R9-ERR-REPLAY: the missing step is coverage of these calls by the MODEL run.
No coverage or result-factorisation assumption is introduced here. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable

/-- A fixed deterministic completion of a finite oracle record. -/
def replayOracle (pairs : List (Bytes × State)) (q : Bytes) : State :=
  if h : ∃ answer, (q,answer) ∈ pairs then Classical.choose h else 0

theorem recorded_answers {α : Type} (p : Program Bytes State α) (H : Oracle) :
    ∀ pair ∈ (eval H p).1, H pair.1 = pair.2 := by
  induction p with
  | done a => intro pair h; exact False.elim (List.not_mem_nil h)
  | ask q next ih =>
    intro pair h
    change pair ∈ (q,H q) :: (eval H (next (H q))).1 at h
    rcases List.mem_cons.mp h with heq | ht
    · cases heq; rfl
    · exact ih (H q) pair ht

/-- Complete result and ordered reads are reconstructed, including a program
whose output itself is an abort/divergence value. -/
theorem program_replay {α : Type} (p : Program Bytes State α) (H : Oracle) :
    eval (replayOracle (eval H p).1) p = eval H p := by
  apply PinnedProgramAgreement.eval_of_trace_agreement
  intro pair hp
  have ex : ∃ answer, (pair.1,answer) ∈ (eval H p).1 := ⟨pair.2,hp⟩
  unfold replayOracle
  rw [dif_pos ex]
  exact (recorded_answers p H _ (Classical.choose_spec ex)).symm

/-- This observer depends on the fixed source code and the supplied log only. -/
def observeCode {α : Type} (p : DigCode α) (pairs : List (Bytes × State)) : Result α :=
  p.run (dig (replayOracle pairs))

theorem code_replay {α : Type} (p : DigCode α) (H : Oracle) :
    p.run (dig H) = observeCode p (eval H p.program).1 := by
  have h := congrArg Prod.snd (program_replay p.program H)
  simpa only [DigCode.eval_value, observeCode] using h.symm

/-- All source semantic outcomes, not an accepted-run projection. The log is
that of semanticVerify.program, NOT SourceObservations.modelRun. -/
theorem semantic_source_replay
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (H : Oracle) :
    aspis_r1_cost_probe.r1_semantic.verify_unobserved (dig H) pub proof () =
      observeCode (semanticVerify pub proof ())
        (eval H (semanticVerify pub proof ()).program).1 := by
  rw [← semanticVerify_source]
  exact code_replay _ H

/-- Every Prepared result and scratch-array outcome is retained. The already
computed semantic value and View are fixed inputs to this local helper. -/
theorem prepared_source_replay
    (sem : aspis_r1_cost_probe.r1_semantic.Verified Unit)
    (v : aspis_r1_cost_probe.verifier.View)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Oracle) :
    aspis_r1_cost_probe.verifier.Prepared.new (dig H) sem v () g =
      observeCode (preparedNew sem v () g)
        (eval H (preparedNew sem v () g).program).1 := by
  rw [← preparedNew_source]
  exact code_replay _ H

set_option pp.fullNames true
#check @recorded_answers
#print axioms recorded_answers
#check @program_replay
#print axioms program_replay
#check @code_replay
#print axioms code_replay
#check @semantic_source_replay
#print axioms semantic_source_replay
#check @prepared_source_replay
#print axioms prepared_source_replay
end AspisCampaign.SemanticCode
end
