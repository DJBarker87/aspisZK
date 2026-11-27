import ComposeReplayXma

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


/-- ADDED premises: bounded tree coordinates agree with the reader, and their native node pairs satisfy P. -/
theorem parent_tree_memberX (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (H : Hash) (d : PModel.Input) (tree : TreeFlavour36s)
    (q : Nat) (hq : q < 2^18) (P : Bytes × State → Prop)
    (coordinates_added : ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
      tr block (base + PModel.offset 18 l + idx) = PModel.foldRow x (treeBackend36s H tree) d l idx)
    (nodes_added : ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
      P (nativeTreeAddress36s x H d tree l idx, tr block (base + PModel.offset 18 l + idx))) :
    ∀ e ∈ parentReadsX x tr block base 0 q (PModel.foldRow x (treeBackend36s H tree) d 0 q)
      ((List.range 18).map fun l => PModel.foldRow x (treeBackend36s H tree) d l (siblingIndex8 (q / 2^l))), P e := by
  let f := PModel.foldRow x (treeBackend36s H tree) d
  have ha : ∀ l, l < 18 → tr block (base + PModel.offset 18 (l+1) + (q / 2^l)/2) = f (l+1) ((q / 2^l)/2) := by
    intro l hl
    exact coordinates_added (l+1) _ (by omega) (query_parent_boundsX q l hq hl).2.2.2
  have hn : ∀ l, l < 18 → P (AspisRR.Repaired.frameAddress x (if (q / 2^l) % 2 = 0 then
          .node (f l (q / 2^l)) (f l (siblingIndex8 (q / 2^l)))
        else .node (f l (siblingIndex8 (q / 2^l))) (f l (q / 2^l))), f (l+1) ((q / 2^l)/2)) := by
    intro l hl
    rw [parent_frameX]
    have h := nodes_added (l+1) ((q / 2^l)/2) (by omega) (query_parent_boundsX q l hq hl).2.2.2
    rw [ha l hl] at h
    exact h
  have h := parent_range_memberX x tr block base f q P ha hn 18 0 (by omega)
  simpa only [Nat.pow_zero, Nat.div_one, ← List.range_eq_range', f] using h

#print axioms parent_tree_memberX
end PTOP.ComposeReplayX
end
