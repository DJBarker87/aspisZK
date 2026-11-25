import ComposeReplayXt5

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


/-- A symbolic end-state wrapper avoids specializing the recurrence. -/
theorem rail_end_from_startX (x : AspisRR.Public) (H : Hash) (root : Bytes)
    (messages : Nat → Fin 256 × Bytes) (n : Nat) :
    (eval H (rowsCode3 x messages 0 n (H root))).2.state =
      railBefore35 H root (semanticRail35 messages) n := by
  simpa only [railBefore35, Nat.zero_add] using rows_rail_state35 x H root messages 0 n

#print axioms rail_end_from_startX

/-- ADDED chain and hit hypotheses expose adjacent row states. -/
theorem row_chain_previousX (x : AspisRR.Public) (H : Hash) (row : Nat) (state : State) (rows : List Row4)
    (chain_added : RowChain35 x H row state rows) :
    ∀ i z, rows[i]? = some z →
      (i = 0 ∧ z.before = state) ∨
      ∃ w, 0 < i ∧ rows[i-1]? = some w ∧ z.before = w.advanced := by
  induction chain_added with
  | nil => intro i z hit; simp at hit
  | cons row state tag payload tail next ih =>
    intro i z hit
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hit
      subst z
      exact Or.inl ⟨rfl,rfl⟩
    | succ i =>
      have hit' : tail[i]? = some z := by simpa only [List.getElem?_cons_succ] using hit
      rcases ih i z hit' with ⟨hi,hz⟩ | ⟨w,hi,hw,hz⟩
      · subst i
        exact Or.inr ⟨_,by omega,by rfl,hz⟩
      · refine Or.inr ⟨w,by omega,?_,hz⟩
        have hidx : Nat.succ i - 1 = Nat.succ (i-1) := by omega
        rw [hidx, List.getElem?_cons_succ]
        exact hw

#print axioms row_chain_previousX
end PTOP.ComposeReplayX
end
