import AdaptiveAspisCarriers
import ObserverHitTransport
import AspisAdaptiveHit
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX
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


open PTOP.CallLaw31V

open PTOP.ComposeStopV PTOP.CausalWitness20V PTOP.ComposeStaged32V
attribute [local irreducible] pubOf50 publishX attachAttemptX replayLogX
set_option maxRecDepth 16384

open PTOP.CallNearV
open PTOP.AspisPrivacyCertificate55gP

open PTOP.ComposeFinal53 PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeFinalV PTOP.ComposeFinal52P PTOP.ComposeStopV PTOP.ComposeModelV




open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate58cP PTOP.ComposeReplayX

open PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate56cP
open scoped BigOperators
attribute [local irreducible] baselineInput62 nativeG063 Finset.sum mass weightK51 Fintype.card Finset.univ
attribute [-instance] Subtype.instDecidableEq
namespace AdaptiveAspis


open PrivacyGame.Chain.Carrier
open PTOP.AspisPrivacyCertificate56aP
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (a : I → AspisData pivot F E) {Pi : Type} (publish0 : Publication → Pi)
attribute [local irreducible] gameFinite62 nativeEmitX62


open PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate55gP

def hitObserver {R : Type} {Q1 Q2 : Nat} (i : I) (h : AU a → State)
    (d : TwoPhase (AU a) State (OU a publish0) R Q1 Q2) :
    TwoPhase ↥(AD57 (a i).s (a i).store) State (Obs62 (a i).s (a i).store publish0) R Q1 Q2 :=
  Carrier.fixedObserver (addressIn a i) (observationIn a publish0 i)
    (anchor57 (a i).s (a i).store) h (fun _ => h) d

theorem hit_union_iff {R : Type} {Q1 Q2 : Nat} (i : I) (h : AU a → State)
    (d : TwoPhase (AU a) State (OU a publish0) R Q1 Q2)
    (c : PC50) (u : Fin (callSlots a) → State) :
    PrivacyGame.Chain.Hit (shared a i) (game a publish0 i) (det a publish0 i) d (h,c,u) ↔
      PrivacyGame.Chain.Hit (S57 (a i).s (a i).store) (gameFinite62 (a i).s (a i).store publish0)
        (detFinite62 (a i).s (a i).store publish0) (hitObserver a publish0 i h d)
        (restrictTable a i h,c,u) := by
  rw [shared_image]
  exact Carrier.hit_lift (addressIn a i) (address_injective a i) (observationIn a publish0 i)
    (S57 (a i).s (a i).store) (anchor57 (a i).s (a i).store)
    (Finset.mem_singleton_self _) (gameFinite62 (a i).s (a i).store publish0)
    (detFinite62 (a i).s (a i).store publish0) (det a publish0 i)
    (det_local a publish0 i) d h c u

theorem hit_union_per_table {R : Type} {Q1 Q2 : Nat} (i : I) (h : AU a → State)
    (d : TwoPhase (AU a) State (OU a publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (bits : Nat)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu bits nu)
    (guard : sourcePublicCheck (a i).s.publicInput = true)
    (precheck : publicPrecheck21 (a i).s = true)
    (width : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 (a i).s).encodeC2 r hs j).length = 128) :
    mass (productWeight mu (uniform : (Fin (callSlots a) → State) → ℚ))
      (fun z => Dc67 z.1 ∧ PrivacyGame.Chain.Hit (shared a i) (game a publish0 i)
        (det a publish0 i) d (h,z) ∧ ¬collision a publish0 i h z.1 z.2) ≤
      ManyHit.hitCharge Q2 bits CallLawPivot.K := by
  have identity : ∀ z : PC50 × (Fin (callSlots a) → State),
      (Dc67 z.1 ∧ PrivacyGame.Chain.Hit (shared a i) (game a publish0 i)
        (det a publish0 i) d (h,z) ∧ ¬collision a publish0 i h z.1 z.2) ↔
      ManyHit.goodHit (a i).s (a i).store publish0 (hitObserver a publish0 i h d)
        (restrictTable a i h) z := by
    intro z
    rw [hit_union_iff]
    simp only [ManyHit.goodHit,GoodSpace65,collision]
    tauto
  rw [mass_event_congr62 _ _ _ identity]
  exact ManyHit.hit_per_table (a i).s (a i).store publish0 (hitObserver a publish0 i h d)
    mu nu bits walletKeys guard precheck width (restrictTable a i h)

theorem hit_union_adaptive {R : Type} {Q1 Q2 : Nat} (sel : R → I)
    (d : TwoPhase (AU a) State (OU a publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (bits : Nat)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu bits nu)
    (guard : ∀ h : AU a → State, sourcePublicCheck (a (stmtOf sel d h)).s.publicInput = true)
    (precheck : ∀ h : AU a → State, publicPrecheck21 (a (stmtOf sel d h)).s = true)
    (width : ∀ (h : AU a → State) (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 (a (stmtOf sel d h)).s).encodeC2 r hs j).length = 128) :
    mass (weightK51 (A := AU a) (B := State) (N := callSlots a) mu)
      (fun x => Dc67 x.2.1 ∧ HitA (shared a) sel (game a publish0) (det a publish0) d x ∧
        ¬collision a publish0 (stmtOf sel d x.1) x.1 x.2.1 x.2.2) ≤
      ManyHit.hitCharge Q2 bits CallLawPivot.K := by
  unfold weightK51
  rw [mass_product]
  calc
    _ ≤ ∑ h : AU a → State, uniform h * ManyHit.hitCharge Q2 bits CallLawPivot.K := by
      apply Finset.sum_le_sum
      intro h _
      apply mul_le_mul_of_nonneg_left _ (uniform_nonneg51 h)
      exact hit_union_per_table a publish0 (stmtOf sel d h) h d mu nu bits walletKeys
        (guard h) (precheck h) (width h)
    _ = _ := by rw [← Finset.sum_mul,sum_uniform51,one_mul]

#print axioms hit_union_adaptive
#print axioms hit_union_iff
#print axioms hit_union_per_table
end AdaptiveAspis
end PTOP.AspisPrivacyCertificate62
end
