import ComposeReplayXuc

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReplayX
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
local infix:25 " ≃ₑ " => _root_.Equiv


/-- ADDED lookup hypothesis identifies the preceding scanner state. -/
theorem pair_previousX (H : Hash) (n : Nat) (start : State) :
    ∀ i p, (pairsAnswers5 H n start)[i]? = some p →
      (i = 0 ∧ p.before = start) ∨
      ∃ prev, 0 < i ∧ (pairsAnswers5 H n start)[i-1]? = some prev ∧ p.before = prev.advanced := by
  induction n generalizing start with
  | zero => intro i p hit; simp [pairsAnswers5] at hit
  | succ n ih =>
    intro i p hit
    cases i with
    | zero =>
      simp only [pairsAnswers5,List.getElem?_cons_zero,Option.some.injEq] at hit
      subst p
      exact Or.inl ⟨rfl,rfl⟩
    | succ i =>
      let first : Pair5 := ⟨start,H (OpeningFrame5.squeeze start).address,H (OpeningFrame5.advance start).address⟩
      have hit' : (pairsAnswers5 H n first.advanced)[i]? = some p := by
        simpa only [pairsAnswers5,List.getElem?_cons_succ,first] using hit
      rcases ih first.advanced i p hit' with ⟨hi,hp⟩ | ⟨prev,hi,hprev,hp⟩
      · subst i
        exact Or.inr ⟨first,by omega,by rfl,hp⟩
      · refine Or.inr ⟨prev,by omega,?_,hp⟩
        have hidx : Nat.succ i-1 = Nat.succ (i-1) := by omega
        rw [hidx]
        simpa only [pairsAnswers5,List.getElem?_cons_succ,first] using hprev

#print axioms pair_previousX
end PTOP.ComposeReplayX
end
