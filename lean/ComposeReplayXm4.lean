import ComposeReplayXm3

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


/-- The separate leaf segment is contained in the path segment. -/
theorem leafReadsX_sub_forest (x : AspisRR.Public) (p : Publication) (tc : Reader40)
    (tr : Block33 → Nat → State) :
    ∀ e ∈ leafReads10 x ⟨p, transcriptAnswersX tc⟩, e ∈ forestReadsX x tr p := by
  intro e he
  simp only [leafReads10, openedLeaves10, List.mem_map, List.mem_flatMap] at he
  obtain ⟨leaf, ⟨q, hq, hleaf⟩, heq⟩ := he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hleaf
  subst e
  unfold forestReadsX
  apply List.mem_flatMap.mpr
  refine ⟨q, hq, ?_⟩
  simp only [queryPathsX, List.mem_append, pathReadsX, List.mem_cons]
  rcases hleaf with h1 | h2 | h3
  · subst leaf; exact Or.inl (Or.inl (Or.inl rfl))
  · subst leaf; exact Or.inl (Or.inr (Or.inl rfl))
  · subst leaf; exact Or.inr (Or.inl rfl)

/-- ADDED premise: membership of the path segment. -/
theorem leaf_member_of_forestX (x : AspisRR.Public) (p : Publication) (tc : Reader40)
    (tr : Block33 → Nat → State) (P : Bytes × State → Prop)
    (path_added : ∀ e ∈ forestReadsX x tr p, P e) :
    ∀ e ∈ leafReads10 x ⟨p, transcriptAnswersX tc⟩, P e := by
  intro e he
  exact path_added e (leafReadsX_sub_forest x p tc tr e he)

#print axioms leafReadsX_sub_forest
#print axioms leaf_member_of_forestX
end PTOP.ComposeReplayX
end
