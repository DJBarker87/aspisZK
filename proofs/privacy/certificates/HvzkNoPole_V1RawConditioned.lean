import V1RawConditioned
import HvzkNoPole46
import HvzkNoPoleWr
import HvzkNoPole_62w23
import HvzkNoPole_62x1
import HvzkNoPole_62v5
import HvzkNoPole_62v6
import HvzkNoPole_62w22
import HvzkNoPole_62w24
import HvzkNoPole_63_65i
import HvzkNoPole_63_65o
import HvzkNoPole_63_65q
import HvzkNoPole_63g21
import HvzkNoPole_63_65r
import HvzkNoPole_63n
import HvzkNoPole_63n1
import HvzkNoPole_63w
import HvzkNoPole_63w1
import HvzkNoPole_63w2
import HvzkNoPole_63w3
import HvzkNoPole_63_67v
import HvzkNoPole_63_69aa
import HvzkNoPole_63_69ae
import HvzkNoPole_63_69e
import HvzkNoPole_63_69f
import HvzkNoPole_63_69af
import HvzkNoPole_63_69mb
import HvzkNoPole_63_69x
import HvzkNoPole_63_69mc
import HvzkNoPole_OneSpendFinal
import HvzkNoPole_V1RawApprox
import HvzkNoPole_AdaptiveBaselineFacts
import HvzkNoPole_UnionApprox
import HvzkNoPole_AdaptiveNumeric
import HvzkNoPole_AdaptiveConditioned
import HvzkNoPole_AdaptiveWalletTransport
import HvzkNoPole_V1RawUnion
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
variable (a : I → AspisData pivot F E) {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
attribute [local irreducible] gameFinite62 nativeEmitX62


open PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate58eP

theorem privacy_conditioned_raw_union_np {R : Type} {Q1 Q2 : Nat} (sel : R → I)
    (d : TwoPhase (AU a) State (RawObservation Pi) R Q1 Q2) (epsChk : ℚ)
    (hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf sel d h)) epsChk)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) :
    |mass (weightK51 (A := AU a) (B := State) (N := callSlots a) (condLaw55 mu Dc67))
        (fun x => G0A sel (game a publish0) (observeRaw a publish0 d) x = true) -
      ∑ pc : (AU a → State) × PC50, (uniform pc.1 * condLaw55 mu Dc67 pc.2) *
        rawBaseline a publish0 sel d pc| ≤
      (Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^200 + 8*epsChk := by
  let NK := (Finset.univ : Finset CoinCoord50).filter (fun cn => ¬nonceKey63 cn)
  let NR := (Finset.univ : Finset CoinCoord50).filter nonceKey63
  have hNK : ∀ cn ∈ NK, ¬nonceKey63 cn := fun cn hc => (Finset.mem_filter.mp hc).2
  have hNR : ∀ cn ∈ NR, nonceKey63 cn := fun cn hc => (Finset.mem_filter.mp hc).2
  have hall : ∀ cn : CoinCoord50, cn ∈ NK ∨ cn ∈ NR := by
    intro cn
    by_cases hk : nonceKey63 cn
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
  have pre : ∀ x : Space (AU a) State PC50 (callSlots a),
      ∀ b ∈ (freshRun (shared a (stmtOf sel d x.1)) (game a publish0 (stmtOf sel d x.1)) x).reads,
      ∃ w ∈ windows56 (a (stmtOf sel d x.1)).s.publicInput.pubBytes.length b.val,
        (∃ j : Fin (callSlots a), x.2.2 j = w) ∨ (∃ cn ∈ NK, x.2.1 cn = w) ∨
          (∃ cn ∈ NR, x.2.1 cn = w) := by
    intro x b hb
    obtain ⟨w,hw,hc⟩ := preCover_union a publish0 (stmtOf sel d x.1)
      (hyp x.1).guard_added (hyp x.1).c2width_added x.1 x.2.1 x.2.2 b hb
    refine ⟨w,hw,?_⟩
    rcases hc with hj | ⟨cn,hcn⟩
    · exact Or.inl hj
    · rcases hall cn with hn | hr
      · exact Or.inr (Or.inl ⟨cn,hn,hcn⟩)
      · exact Or.inr (Or.inr ⟨cn,hr,hcn⟩)
  have hit := hit_union_adaptive a publish0 sel (observeRaw a publish0 d) mu nu 190 walletKeys
    (fun h => (hyp h).guard_added) (fun h => (hyp h).precheck_added)
    (fun h => (hyp h).c2width_added)
  have key := AdaptiveWeighted.privacy_final_good_distinct65A
    (Y := fun pc => modelFiber a publish0 sel (observeRaw a publish0 d) pc.1)
    (shared a) (game a publish0) (fun i o x => ∃ b, det a publish0 i o x = some b)
    (det a publish0) (fun _ _ _ _ => True) (b1_union a publish0) sel (observeRaw a publish0 d)
    (_root_.Equiv.refl PC50) nonceKey63 mu 190
    (keysEntropy_of_product55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu walletKeys)
    Dc67 delta190_63 delta190_pos63 (nonce_mass19069 mu nu walletKeys) NK NR hNK hNR
    Subtype.val (fun i => (a i).s.publicInput.pubBytes.length) pre
    (modelWeight a publish0 sel (observeRaw a publish0 d))
    (fun pc y => v58_nonneg (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store _ y)
    (modelOutput a publish0 sel (observeRaw a publish0 d)) (modelBad a publish0 sel (observeRaw a publish0 d))
    (fun pc u => collision a publish0 (stmtOf sel d pc.1) pc.1 pc.2 u)
    (fun _ _ _ => True.intro)
    (fun pc => law_union a publish0 (stmtOf sel d pc.1) (hyp pc.1).guard_added
      (hyp pc.1).hvar (hyp pc.1).c2width pc.1 pc.2)
    0 1 epsChk
    (rawBaseline a publish0 sel d) (ManyHit.hitCharge Q2 190 CallLawPivot.K)
    (fun pc => aliasBound_union a publish0 (stmtOf sel d pc.1) pc.1 pc.2)
    (fun pc => collisionBound_union a publish0 (stmtOf sel d pc.1) pc.1 pc.2)
    hit (fun pc => (approx_raw_union_np a publish0 sel d epsChk hyp pc).1)
    (fun pc => (approx_raw_union_np a publish0 sel d epsChk hyp pc).2)
  have counts := nonce_partition_counts69 NK NR hNK hNR
  convert key.trans (AdaptiveWallet.conditioned_numeric_np Q1 Q2 NK.card NR.card epsChk counts.1 counts.2) using 1
  congr 2
  · exact mass_fintype_congr62 _ _ _ _
  · exact V1Close.oracleMean_enumeration _ _ _ _

#print axioms privacy_conditioned_raw_union_np
end AdaptiveAspis
end PTOP.AspisPrivacyCertificate62
end
