import ComposeReplayXmb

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


/-- ADDED premises: bounded coordinate agreement and global native-tree pairs. -/
theorem path_tree_memberX (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (H : Hash) (d : PModel.Input) (tree : TreeFlavour36s)
    (tag : Tree) (q : Nat) (hq : q < 2^18) (P : Bytes × State → Prop)
    (coordinates_added : ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
      tr block (base + PModel.offset 18 l + idx) = PModel.foldRow x (treeBackend36s H tree) d l idx)
    (nodes_added : ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
      P (nativeTreeAddress36s x H d tree l idx, tr block (base + PModel.offset 18 l + idx))) :
    ∀ e ∈ pathReadsX x tr block base
      ⟨tag, q, ⟨treeTag36s tree, d.payload q, d.salt q, PModel.foldRow x (treeBackend36s H tree) d 0 q⟩,
        (List.range 18).map fun l => PModel.foldRow x (treeBackend36s H tree) d l (siblingIndex8 (q / 2^l))⟩, P e := by
  intro e he
  simp only [pathReadsX, List.mem_cons] at he
  rcases he with h | h
  · subst e
    have hi : q < PModel.width 18 0 := by simpa [PModel.width] using hq
    have hn := nodes_added 0 q (by omega) hi
    rw [coordinates_added 0 q (by omega) hi] at hn
    exact hn
  · exact parent_tree_memberX x tr block base H d tree q hq P coordinates_added nodes_added e h

#print axioms path_tree_memberX
end PTOP.ComposeReplayX
end
