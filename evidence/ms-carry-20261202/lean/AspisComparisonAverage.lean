import AspisAdaptivePublicSimulator
import AbstractCutBound

/-! The adaptive one-payment comparison restated with table averages and the
wallet point masses: the wallet product weight mu is the actual wallet law's
point masses, and the auxiliary slots of the native space are averaged out. -/
noncomputable section
open Classical
open scoped BigOperators
namespace ManySpend.AdaptivePublic
open PTOP PTOP.ComposeReplayX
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
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
open PTOP.ComposeCheckZero
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62 PTOP.ComposeFinal53 PTOP.ComposeFinal52P PTOP.CallLaw31V
open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate51P
open V1Close PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.PrivacyGame.Chain.Adaptive
open ManySpend.FiniteTree
open ManySpend.FiniteLaw
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}
variable {I : Type} [Fintype I] [Nonempty I]
variable (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (w : I → ManySpend.Witness F) (x : I → AspisRR.Public) (st : I → WalletStore)
set_option hygiene false in
local notation "a" => fun i => candidateData P aw ae (w i) (x i) (st i)


theorem massK51_average {A B C : Type} [Fintype A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
    {N : Nat} (mu : C → ℚ) (f : (A → B) → C → Prop) :
    mass (weightK51 (A := A) (B := B) (N := N) mu) (fun z => f z.1 z.2.1) =
      average (fun h : A → B => ∑ c, mu c * T1AssemblyPivot.indicator (f h c)) := by
  rw [massK51]
  have hm : ∀ h c, mass (uniform : (Fin N → B) → ℚ) (fun u => f (h,c,u).1 (h,c,u).2.1) =
      if f h c then 1 else 0 := by
    intro h c
    rw [mass_uniform_average]
    show average (fun _ : Fin N → B => if f h c then (1 : ℚ) else 0) = _
    exact average_const _
  simp only [hm]
  unfold average uniform T1AssemblyPivot.indicator
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem sum_prod_average {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (mu : C → ℚ) (K : (A → B) → C → ℚ) :
    (∑ pc : (A → B) × C, (uniform pc.1 * mu pc.2) * K pc.1 pc.2) =
      average (fun h : A → B => ∑ c, mu c * K h c) := by
  rw [Fintype.sum_prod_type]
  unfold average uniform
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem comparison_average {Pi R : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
    {Q1 Q2 : Nat} (sel : R → I)
    (d : TwoPhase (AU a) State (RawObservation Pi) R Q1 Q2) (epsChk : ℚ)
    (hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf sel d h)) epsChk)
    (wallet : HonestCall.Law PC50) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 (fun c => wallet.mass (· = c)) 190 nu) :
    |average (fun h : AU a → State => ∑ r, wallet.mass (· = r) *
        T1AssemblyPivot.indicator (nativeRaw a publish0 sel d h r = true)) -
      average (fun h : AU a → State => ∑ σ, wallet.mass (· = σ) *
        (let i := stmtOf sel d h
         publicKernel P publish0 (pubView (a i).s (a i).store) σ
           (h (addressIn a i (anchor57 (a i).s (a i).store)))
           (fun o => G4 (rawDet a i) d (h,o) = true)))| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190 := by
  have core := privacy_public P aw ae w x st publish0 sel d epsChk hyp _ nu walletKeys
  have e1 : mass (weightK51 (A := AU a) (B := State) (N := callSlots a) (fun c => wallet.mass (· = c)))
      (fun z => nativeRaw a publish0 sel d z.1 z.2.1 = true) =
      average (fun h : AU a → State => ∑ r, wallet.mass (· = r) *
        T1AssemblyPivot.indicator (nativeRaw a publish0 sel d h r = true)) := by
    convert massK51_average (A := AU a) (B := State) (C := PC50) (N := callSlots a) _
      (fun h r => nativeRaw a publish0 sel d h r = true) using 2 <;> first | rfl | exact Subsingleton.elim _ _
  have e2 : (∑ pc : (AU a → State) × PC50, (uniform pc.1 * wallet.mass (· = pc.2)) *
      (let i := stmtOf sel d pc.1
       publicKernel P publish0 (pubView (a i).s (a i).store) pc.2
         (pc.1 (addressIn a i (anchor57 (a i).s (a i).store)))
         (fun o => G4 (rawDet a i) d (pc.1,o) = true))) =
      average (fun h : AU a → State => ∑ σ, wallet.mass (· = σ) *
        (let i := stmtOf sel d h
         publicKernel P publish0 (pubView (a i).s (a i).store) σ
           (h (addressIn a i (anchor57 (a i).s (a i).store)))
           (fun o => G4 (rawDet a i) d (h,o) = true))) := by
    convert sum_prod_average (A := AU a) (B := State) (C := PC50) _ (fun h σ => let i := stmtOf sel d h
      publicKernel P publish0 (pubView (a i).s (a i).store) σ
        (h (addressIn a i (anchor57 (a i).s (a i).store)))
        (fun o => G4 (rawDet a i) d (h,o) = true)) using 2
    all_goals first
      | exact congrArg (fun i => @Finset.univ _ i) (Subsingleton.elim _ _)
      | congr! 4
  rw [e1, e2] at core
  exact core

end ManySpend.AdaptivePublic
end
#print axioms ManySpend.AdaptivePublic.comparison_average
