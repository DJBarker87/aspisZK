import ComposeReplayXuh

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


/-- ADDED allocation and accepted-scanner hypotheses identify the final block. -/
theorem closed_rho_blockX {D : Type} (a : Arith5 D) (m : Material5) (x : AspisRR.Public) (H : Hash)
    (st : State) (attempt : Nat) (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18))
    (weights_added : a.weights (restrictMaterial5 m) (ordinarySample5 (kBlock24 a m x H st).squeezed) = some w)
    (evaluation_added : a.evaluate (q1Vector24 a m x H st w) = some word)
    (ps : List Nat) (last : State)
    (accepted_added : (queryReceipt24 a m x H st attempt ctx seed w word).outcome = .accepted ps last) :
    (closedOpening6 a m x H 2 st attempt ctx seed).rho = some (blockAnswers5 H last 32 []) := by
  unfold closedOpening6
  simp only [ne_eq,not_true_eq_false,ite_false]
  dsimp only [gBlock24,kBlock24,qVector24,a0Block24,q1Vector24,w1Vector24,a1Block24,finalVector24,
    queryReceipt24,foldedInput24] at weights_added evaluation_added accepted_added ⊢
  simp only [restrictMaterial5] at weights_added evaluation_added accepted_added ⊢
  simp only [weights_added,evaluation_added,accepted_added]

#print axioms closed_rho_blockX
end PTOP.ComposeReplayX
end
