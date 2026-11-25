import ComposeReplayXh8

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
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv


/-- Within each attempt, global reads follow block order. -/
theorem call_block_orderX {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel k : Nat) (store : Store) :
    ((eval (nativeLabelHash36s H) (call33 s fuel k store)).1).Pairwise
      (fun x y => x.1.1.1 = y.1.1.1 → blockRank33 x.1.1.2.1 ≤ blockRank33 y.1.1.2.1) := by
  induction fuel generalizing k store with
  | zero => simp [call33, eval]
  | succ fuel ih =>
    simp only [call33, eval_bind, eval_record33_36s]
    have same (x : (Occurrence33 × Bytes) × State)
        (hx : x ∈ (eval (nativeLabelHash36s H) (attempt33 s k store)).1) : x.1.1.1 = k :=
      (eval_all33 _ _ (nativeLabelHash36s H) (attempt_bounds33 s k store).1 x hx).1
    have local_order : ((eval (nativeLabelHash36s H) (attempt33 s k store)).1).Pairwise
        (fun x y => x.1.1.1 = y.1.1.1 → blockRank33 x.1.1.2.1 ≤ blockRank33 y.1.1.2.1) := by
      apply List.Pairwise.imp _ (ordered_evalX _ _ (attempt_rankX s k store).2)
      intro x y hr _
      exact hr
    cases out : (eval (nativeLabelHash36s H) (attempt33 s k store)).2.outcome with
    | terminal why => simpa only [out, eval, List.append_nil] using local_order
    | published pub => simpa only [out, eval, List.append_nil] using local_order
    | refused why =>
      simp only [out, eval_bind, eval, List.append_nil]
      apply List.pairwise_append.mpr
      refine ⟨local_order, ih _ _, ?_⟩
      intro x hx y hy eq
      have hxk := same x hx
      have bounds := eval_all33 _ _ (nativeLabelHash36s H) (call_range33 s fuel (k+1) _).1 y hy
      omega

#print axioms call_block_orderX
end PTOP.ComposeReplayX
end
