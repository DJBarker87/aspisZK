import AspisPrivacyCertificate63_65m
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
/-- `privacy_gameGood65_distinct`: the executed (conditioned) key law, PreAny and Hit terms divided by `delta`. -/
theorem privacy_gameGood65_distinct {R : Type} {Q1 Q2 : Nat}
    (guard : sourcePublicCheck s0.publicInput = true) (hvar : s0.variant = 2)
    (c2width : ∀ (pc : PC50) (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 (withCoins50 s0 pc)).encodeC2 r hs i).length = 128)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (isKey : CoinCoord50 → Prop) (mu : PC50 → ℚ) (h : Nat)
    (ke : KeysEntropy51 (_root_.Equiv.refl PC50) isKey mu h) (Dc : PC50 → Prop) (delta : ℚ) (hdelta : 0 < delta)
    (hD : delta ≤ ∑ c, (if Dc c then mu c else 0))
    (NK NR : Finset CoinCoord50) (hNK : ∀ cn ∈ NK, ¬ isKey cn) (hNR : ∀ cn ∈ NR, isKey cn)
    (hall : ∀ cn : CoinCoord50, cn ∈ NK ∨ cn ∈ NR)
    (eps : ℚ) (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ) (hitE : ℚ)
    (hitBound : mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28427056) mu)
      (fun v => Dc v.2.1 ∧ PrivacyGame.Chain.Hit (S57 s0 store) (gameFinite62 s0 store publish0) (detFinite62 s0 store publish0) d v ∧
        ¬collision62 s0 store publish0 v.2.1 (sharedContext (S57 s0 store) v.1) v.2.2) ≤ hitE)
    (approxUp : ∀ pc : (↥(AD57 s0 store) → State) × PC50,
      mass (v58 s0 store pc) (fun y => PrivacyGame.Chain.G4 (detFinite62 s0 store publish0) d (pc.1, gmFinite62 s0 store publish0 pc y) = true ∧
        ¬badI58 s0 store pc y) ≤ baseline pc + K*eps)
    (approxLo : ∀ pc : (↥(AD57 s0 store) → State) × PC50,
      baseline pc ≤ mass (v58 s0 store pc) (fun y => PrivacyGame.Chain.G4 (detFinite62 s0 store publish0) d (pc.1, gmFinite62 s0 store publish0 pc y) = true ∧
        ¬badI58 s0 store pc y) + mass (v58 s0 store pc) (badI58 s0 store pc) + K*eps) :
    |mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28427056) (condLaw55 mu Dc))
        (fun x => PrivacyGame.Chain.G0 (gameFinite62 s0 store publish0) d x = true) -
      ∑ pc : (↥(AD57 s0 store) → State) × PC50,
        ((uniform : (↥(AD57 s0 store) → State) → ℚ) pc.1 * condLaw55 mu Dc pc.2) * baseline pc| ≤
      ((0 : Nat) : ℚ) / ((1 : Nat) : ℚ) +
      ((Q1 : ℚ) * ((28427056 : Nat) + NK.card) / Fintype.card State + (Q1 : ℚ) * NR.card / (2 ^ h : ℚ)) / delta +
      hitE / delta + K*eps + Coll30 := by
  have : Nonempty PC50 := ⟨fun _ => PVSim.Causal.zero⟩
  have c2w0 : ∀ r hs i, ((backbone21 s0).encodeC2 r hs i).length = 128 :=
    fun r hs i => c2width (fun _ => PVSim.Causal.zero) r hs i
  have pre : ∀ x : Space ↥(AD57 s0 store) State PC50 28427056,
      ∀ a ∈ (freshRun (S57 s0 store) (gameFinite62 s0 store publish0) x).reads,
      ∃ w ∈ windows56 s0.publicInput.pubBytes.length (Subtype.val a),
        (∃ i : Fin 28427056, x.2.2 i = w) ∨ (∃ cn ∈ NK, (_root_.Equiv.refl PC50) x.2.1 cn = w) ∨
          (∃ cn ∈ NR, (_root_.Equiv.refl PC50) x.2.1 cn = w) := by
    intro x a ha
    obtain ⟨w, hw, hc⟩ := preCoverFinite62 s0 store publish0 guard c2w0 x a ha
    refine ⟨w, hw, ?_⟩
    rcases hc with hi | ⟨cn, hcn⟩
    · exact Or.inl hi
    · rcases hall cn with h1 | h2
      · exact Or.inr (Or.inl ⟨cn, h1, hcn⟩)
      · exact Or.inr (Or.inr ⟨cn, h2, hcn⟩)
  have hb1 := fun c => b1_finite62 s0 store publish0 c (cf62 s0 store publish0 c)
  have hlaw := lawFinite62 s0 store publish0 guard hvar c2width
  have hnn := PTOP.AspisPrivacyCertificate58eP.v58_nonneg s0 store
  have hali := aliasBoundFinite62 s0 store publish0
  have hcol := collisionBound62 s0 store publish0
  have key := @privacy_final_good_distinct65 ↥(AD57 s0 store) (Obs62 s0 store publish0) R PC50 CoinCoord50
    (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _) inferInstance inferInstance
    (Y58 s0 store) inferInstance (show Nonempty PC50 from ⟨fun _ => zero⟩) 28427056 Q1 Q2 (S57 s0 store)
    (gameFinite62 s0 store publish0) (markFinite62 s0 store publish0) (detFinite62 s0 store publish0) (cf62 s0 store publish0)
    hb1 d (_root_.Equiv.refl PC50) isKey mu h ke Dc delta
    hdelta hD NK NR hNK hNR Subtype.val s0.publicInput.pubBytes.length pre (v58 s0 store) hnn
    (gmFinite62 s0 store publish0) (badI58 s0 store)
    (fun pc u => collision62 s0 store publish0 pc.2 (sharedContext (S57 s0 store) pc.1) u)
    (fun pc u hn => by unfold cf62; exact hn) (fun pc => by
      intro z
      convert hlaw pc z using 1
      all_goals exact mass_fintype_congr62 _ _ _ _) 0 1 eps baseline hitE
    hali hcol
    hitBound approxUp approxLo
  exact key

#print axioms privacy_gameGood65_distinct
end PTOP.AspisPrivacyCertificate62
