import AspisPrivacyCertificate62v1
import AspisPrivacyCertificate62x1
import AspisPrivacyCertificate62t22
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate55dP
open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate55gP PTOP.Weighted55P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56bP PTOP.AspisPrivacyCertificate56cP
open PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57bP PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57dP PTOP.AspisPrivacyCertificate57eP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate58aP PTOP.AspisPrivacyCertificate58bP PTOP.AspisPrivacyCertificate58cP
open ComposeArithmetic25P
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot CausalWitness20P LinkModel LinkModelPivot SpecAttemptPivot
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false


attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] gameTree62 gameFinite62 gmFinite62 detFinite62 markFinite62 cf62 collision62 average role_split33 guarded33
variable {C0 D0 Pi0 : Type} (s0 : CallInputs21 C0 D0) (store : Store) (publish0 : Publication → Pi0)
/-- Exact open real-game Hit bound, with every numerical charge retained. -/
@[irreducible] def NumericalHit62 {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (h k : Nat) : Prop :=
  mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28423216) mu)
    (PrivacyGame.Chain.Hit (S57 s0 store) (gameFinite62 s0 store publish0) (detFinite62 s0 store publish0) d) ≤
    (156044361 : ℚ) * ((Q2 : ℚ) + 1256) *
      ((28423472 : ℚ) / (2 : ℚ)^256 + (k : ℚ) / (2 : ℚ)^h)

/-- The explicit full-bound proposition. This is only a definition, not a row. -/
@[irreducible] def PrivacyConclusion62 {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (h k : Nat) (NK NR : Finset CoinCoord50) (epsChk : ℚ)
    (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ) : Prop :=
  |mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28423216) mu)
      (fun x => PrivacyGame.Chain.G0 (gameFinite62 s0 store publish0) d x = true) -
    ∑ pc : (↥(AD57 s0 store) → State) × PC50,
      ((uniform : (↥(AD57 s0 store) → State) → ℚ) pc.1 * mu pc.2) * baseline pc| ≤
    ((Q1 : ℚ) * ((28423216 : ℚ) + NK.card) / (2 : ℚ)^256 + (Q1 : ℚ) * NR.card / (2 : ℚ)^h) +
    (156044361 : ℚ) * ((Q2 : ℚ) + 1256) * ((28423472 : ℚ) / (2 : ℚ)^256 + (k : ℚ) / (2 : ℚ)^h) +
    8 * (((4096 * PTOP.ComposeStop45P.fibre45 : Nat) : ℚ) / (256^32 : Nat) + epsChk) +
    (403939589679720 : ℚ) / (2 : ℚ)^256

theorem privacy_numeric62 {R : Type} {Q1 Q2 : Nat}
    (guard : sourcePublicCheck s0.publicInput = true) (hvar : s0.variant = 2)
    (c2width : ∀ (pc : PC50) (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 (withCoins50 s0 pc)).encodeC2 r hs i).length = 128)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (isKey : CoinCoord50 → Prop) (mu : PC50 → ℚ) (h k : Nat)
    (nu : CoinCoord50 → State → ℚ)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu)
    (NK NR : Finset CoinCoord50) (hNK : ∀ cn ∈ NK, ¬ isKey cn) (hNR : ∀ cn ∈ NR, isKey cn)
    (hall : ∀ cn : CoinCoord50, cn ∈ NK ∨ cn ∈ NR)
    (epsChk : ℚ) (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ)
    -- ADDED OPEN numerical Hit premise; not adopted as a row.
    (hitBound_open_added : NumericalHit62 s0 store publish0 d mu h k)
    (approxUp : ∀ pc : (↥(AD57 s0 store) → State) × PC50,
      mass (v58 s0 store pc) (fun y => PrivacyGame.Chain.G4 (detFinite62 s0 store publish0) d (pc.1, gmFinite62 s0 store publish0 pc y) = true ∧
        ¬badI58 s0 store pc y) ≤ baseline pc + K*(((4096 * PTOP.ComposeStop45P.fibre45 : Nat) : ℚ) / (256^32 : Nat) + epsChk))
    (approxLo : ∀ pc : (↥(AD57 s0 store) → State) × PC50,
      baseline pc ≤ mass (v58 s0 store pc) (fun y => PrivacyGame.Chain.G4 (detFinite62 s0 store publish0) d (pc.1, gmFinite62 s0 store publish0 pc y) = true ∧
        ¬badI58 s0 store pc y) + mass (v58 s0 store pc) (badI58 s0 store pc) + K*(((4096 * PTOP.ComposeStop45P.fibre45 : Nat) : ℚ) / (256^32 : Nat) + epsChk)) :
    PrivacyConclusion62 s0 store publish0 d mu h k NK NR epsChk baseline := by
  have ke := keysEntropy_of_product55 (_root_.Equiv.refl PC50) isKey mu h nu walletKeys_added
  have hb := hitBound_open_added
  unfold NumericalHit62 at hb
  have key := privacy_game62 s0 store publish0 guard hvar c2width d isKey mu h ke NK NR hNK hNR hall
    (((4096 * PTOP.ComposeStop45P.fibre45 : Nat) : ℚ) / (256^32 : Nat) + epsChk) baseline
    ((156044361 : ℚ) * ((Q2 : ℚ)+1256) * ((28423472 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h))
    hb approxUp approxLo
  unfold PrivacyConclusion62
  exact key.trans (le_of_eq (full_constants62 Q1 Q2 NK.card NR.card h k epsChk))

#print axioms privacy_numeric62
end PTOP.AspisPrivacyCertificate62
