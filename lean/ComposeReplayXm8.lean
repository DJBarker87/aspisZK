import ComposeReplayXm7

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


/-- ADDED premises: the bounded parent answers and corresponding native node events. -/
theorem parent_range_memberX (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (f : Nat → Nat → State) (q : Nat)
    (P : Bytes × State → Prop)
    (answer_added : ∀ l, l < 18 → tr block (base + PModel.offset 18 (l+1) + (q / 2^l)/2) =
      f (l+1) ((q / 2^l)/2))
    (node_added : ∀ l, l < 18 →
      P (AspisRR.Repaired.frameAddress x (if (q / 2^l) % 2 = 0 then
          .node (f l (q / 2^l)) (f l (siblingIndex8 (q / 2^l)))
        else .node (f l (siblingIndex8 (q / 2^l))) (f l (q / 2^l))),
        f (l+1) ((q / 2^l)/2))) :
    ∀ n l, l+n ≤ 18 → ∀ e ∈ parentReadsX x tr block base l (q / 2^l)
      (f l (q / 2^l)) ((List.range' l n).map fun j => f j (siblingIndex8 (q / 2^j))), P e := by
  intro n
  induction n with
  | zero =>
    intro l bound e he
    simp [parentReadsX] at he
  | succ n ih =>
    intro l bound e he
    have hl : l < 18 := by omega
    have divstep : (q / 2^l)/2 = q / 2^(l+1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    simp only [List.range'_succ, List.map_cons, parentReadsX, List.mem_cons, treeHeightX] at he
    rcases he with he | he
    · subst e
      rw [answer_added l hl]
      exact node_added l hl
    · rw [answer_added l hl, divstep] at he
      exact ih (l+1) (by omega) e he

#print axioms parent_range_memberX
end PTOP.ComposeReplayX
end
