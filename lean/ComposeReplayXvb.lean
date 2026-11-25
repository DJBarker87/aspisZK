import ComposeReplayXva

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


section StagedMapX
variable {F E A B Ch C TC J TR P PC : Type}
  [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype J] [Fintype TR]
  [Nonempty TC] [Nonempty J] [Nonempty TR] {n m nq : Nat} (pivot : Fin n → Bool)
  (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq) (cOf : TC → C)
  (joint : J → Option (A × B)) (publish : C × (URecord F nq × V F E n m nq) → TR → P)

/-- ADDED equality says the staged attempt published this output. -/
theorem staged_publishedX (env : Environment32 PC) (gates : Gates32 C) (pc : PC)
    (arith : Columns F n → C → (J × TR) → ArithmeticSite32 → Option ArithmeticCut32)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base) (t : JointTape22 TC J TR) (p : P)
    (published_added : stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish env gates pc arith W hW t = .inr (some p)) :
    ∃ cu, p = publish cu t.2.2 := by
  unfold stagedAttempt32 at published_added
  cases he : env.prelude pc with
  | some tag => simp [he] at published_added
  | none =>
    simp only [he,Option.elim_none] at published_added
    cases hj : joint t.2.1 with
    | none => simp [hj] at published_added
    | some pair =>
      simp only [hj,Option.elim_some] at published_added
      have h := afterSample_publishedX _ _ _ _ _ _ _ published_added
      cases ho : obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf t.1) pair.1 pair.2 with
      | none => simp [ho] at h
      | some cu =>
        simp only [ho,Option.elim_some,Sum.inr.injEq,Option.some.injEq] at h
        exact ⟨cu,h.symm⟩

#print axioms staged_publishedX
end StagedMapX
end PTOP.ComposeReplayX
end
