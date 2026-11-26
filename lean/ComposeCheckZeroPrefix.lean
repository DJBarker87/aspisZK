import ComposeCheckZeroConsume

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- Recover the semantic arithmetic at exactly the selected attempt padding.
The prelude may fail and poles remain permitted; no successful attempt is assumed. -/
theorem attempt_prefix_safe {Z D : Type} (s : CallInputs21 Z D) (k : Nat) (store : Store) (H : Hash)
    (public_error_absent : ∀ lambda chi, s.helper lambda chi ≠ .error .publicError)
    (padding_added : ∀ (r : Ready21) lambda chi raw, s.helper lambda chi = .ok raw →
      ∃ hs, Semantic.applyPadding (s.padding r) raw = .ok hs ∧ hs.length = 1024 ∧
        Semantic.sum hs = Semantic.zero) :
    let b := backbone21 s
    let d := attemptData7 b.data k store
    let pad := paddingAt14m H b (padding21 s) d
    let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
    ∀ run, (prefixRun7 d s.publicInput body.1 s.helper pad b.encodeC2 b.maskSum).2 = some run →
      run.outcome = .stopped (.helper .activePole) ∨ ∃ sem, run.outcome = .success sem := by
  dsimp only
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let fixed := attemptInput27 H s k store
  intro run hr
  have hid := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  rw [hid] at hr
  have hr' := hr
  simp only [prefixExecution9,eval_bind] at hr'
  cases ha : (preludeRun26 H fixed d).2.outcome with
  | Rejected why =>
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome = _ at ha
    simp only [ha,eval] at hr'
    cases hr'
  | Accepted ready =>
    have hp := attempt_padding27 H s k store ready ha
    change pad = s.padding (restrictReady21 ready) at hp
    have ha' : (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome =
      .Accepted ready := ha
    simp only [ha',eval_bind,eval] at hr'
    have he : (semanticRun26 H fixed d ready).2 = run := by
      exact Option.some.inj hr'
    rw [← he]
    unfold semanticRun26
    simp only [semanticCode_eval]
    have hpad : fixed.padding = s.padding (restrictReady21 ready) := hp
    simp only [hpad]
    apply semantic_only_pole_or_success _ H _ _ _ ready _ _ s.helper _ _ _ public_error_absent
    exact padding_added (restrictReady21 ready)

#print axioms attempt_prefix_safe
end PTOP.ComposeCheckZero
end
