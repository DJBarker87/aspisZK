import AspisPrivacyCertificate62t2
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


attribute [local irreducible] gameTree62
section FiniteFacts
variable {C0 D0 Pi0 : Type} (s0 : CallInputs21 C0 D0) (store : Store) (publish0 : Publication → Pi0)

def cf62 (c : PC50) (sigma : ↥(S57 s0 store) → State) (u : Fin 28423216 → State) : Prop :=
  ¬ collision62 s0 store publish0 c sigma u

theorem preCoverFinite62 (guard : sourcePublicCheck s0.publicInput = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s0).encodeC2 r hs i).length = 128)
    (x : Space ↥(AD57 s0 store) State PC50 28423216) :
    ∀ a ∈ (freshRun (S57 s0 store) (gameFinite62 s0 store publish0) x).reads,
      ∃ w ∈ windows56 s0.publicInput.pubBytes.length a.val,
        (∃ i : Fin 28423216, x.2.2 i = w) ∨ (∃ cn : CoinCoord50, x.2.1 cn = w) := by
  intro a ha
  have hh : a ∈ (freshRun (S57 s0 store) (gameTree62 s0 store publish0) x).reads := by
    simpa only [freshRun,gameFinite62,fresh_map62] using ha
  exact preCover62 s0 store publish0 guard c2width x a hh

theorem aliasBoundFinite62 (pc : (↥(AD57 s0 store) → State) × PC50) :
    mass (uniform : (Fin 28423216 → State) → ℚ)
      (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (gameFinite62 s0 store publish0) (pc.1,pc.2,u)) ≤ (0 : ℚ) / 1 := by
  have eq : (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (gameFinite62 s0 store publish0) (pc.1,pc.2,u)) =
      (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (gameTree62 s0 store publish0) (pc.1,pc.2,u)) :=
    funext (fun u => propext (alias_finite62 s0 store publish0 (pc.1,pc.2,u)))
  rw [eq]
  have noAlias : ∀ u, ¬ PrivacyGame.Chain.Alias (S57 s0 store) (gameTree62 s0 store publish0) (pc.1,pc.2,u) :=
    fun u => by
      unfold gameTree62
      exact off_Alias29 (O := Observation31 (Pi0 × List (Bytes × State)))
        (Z := Observation31 (Pi0 × List (Bytes × State))) (S57 s0 store) (enc57 s0 store) id (.inr none) 28423216
        (fun c => erase33 (extendedCode62 (withCoins50 s0 c) store publish0)) (pc.1,pc.2,u)
  have zeroMass : mass (uniform : (Fin 28423216 → State) → ℚ)
      (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (gameTree62 s0 store publish0) (pc.1,pc.2,u)) = 0 := by
    simp only [mass,if_neg (noAlias _),Finset.sum_const_zero]
  rw [zeroMass]
  norm_num

theorem collisionBound62 (pc : (↥(AD57 s0 store) → State) × PC50) :
    mass (uniform : (Fin 28423216 → State) → ℚ)
      (collision62 s0 store publish0 pc.2 (sharedContext (S57 s0 store) pc.1)) ≤ Coll30 := by
  have eq := mass_event_congr62 (uniform : (Fin 28423216 → State) → ℚ) _ _
    (collision_extended_old62 s0 store publish0 pc.2 (sharedContext (S57 s0 store) pc.1))
  rw [eq]
  exact collisionBound57 s0 store id
    (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
      (gameTree57 s0 store id pc.2) (sharedContext (S57 s0 store) pc.1)) pc
end FiniteFacts
#print axioms preCoverFinite62
#print axioms aliasBoundFinite62
#print axioms collisionBound62
end PTOP.AspisPrivacyCertificate62
