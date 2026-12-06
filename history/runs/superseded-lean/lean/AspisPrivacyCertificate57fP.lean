import AspisPrivacyCertificate57eP
import AspisPrivacyCertificate56cP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate57f.lean (sha256 269d2ab91d7e36cb): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 10, part f (suffix 57): the coordinate cover in the form of cover49 and privacy_final57. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate57fP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57bP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57dP PTOP.AspisPrivacyCertificate57eP PTOP.AspisPrivacyCertificate56bP PTOP.AspisPrivacyCertificate56cP PTOP.AspisPrivacyCertificate55gP ComposeArithmetic25P
open PTOP.AspisPrivacyCertificate56fP PTOP.AspisPrivacyCertificate56gP PTOP.AspisPrivacyCertificate56hP PTOP.AspisPrivacyCertificate56iP PTOP.AspisPrivacyCertificate56jP PTOP.AspisPrivacyCertificate56kP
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
open PrivacyGame PrivacyGame.Chain
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false







section Coordinates

/-- The joint coordinates of the real call: the tape cells and the private-coin coordinates. -/
abbrev J57 := Fin 28427056 ⊕ CoinCoord50

/-- The window of a coordinate at an address: the designated operand of the address (independent of the coordinate). -/
def windows57 (Pub : Nat) : J57 → Bytes → List State := fun _ i => windows56 Pub i

/-- The coordinate cover: a non-statement read of the labelled log has a window element equal to a coordinate of
`(u, pc)`. -/
theorem coordinate_cover57 {C0 D0 : Type} (s0 : CallInputs21 C0 D0) (store : Store)
    (guard : sourcePublicCheck s0.publicInput = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s0).encodeC2 r hs i).length = 128)
    (pc : PC50) (u : Fin 28427056 → State)
    (sigma : ↥(sourceShared35 (withCoins50 s0 pc) store) → State)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s (sourceHash35 (withCoins50 s0 pc) store ⟨store, .exhausted, []⟩ u sigma))
      (guarded33 (withCoins50 s0 pc) store)).1)
    (hne : e.1.2 ≠ s0.publicInput.pubBytes) :
    ∃ j : J57, Sum.elim u pc j ∈ windows57 s0.publicInput.pubBytes.length j e.1.2 := by
  obtain ⟨w, hw, hc⟩ := labelled_read_cover57' (withCoins50 s0 pc) store ⟨store, .exhausted, []⟩ u sigma guard
    c2width e member hne
  have hwd : w ∈ windows56 s0.publicInput.pubBytes.length e.1.2 := hw
  rcases hc with ⟨i, hi⟩ | ⟨k, hk8, sec, hs, hw'⟩
  · exact ⟨.inl i, by simpa [windows57, hi] using hwd⟩
  · rw [withCoins_coins_nat50 s0 pc k hk8] at hs
    obtain ⟨hn, i, hr', hsd⟩ := get_secrets_fields50 _ _ sec hs
    rcases hw' with h | h | h
    · exact ⟨.inr (⟨k, hk8⟩, .nonce), by simpa [windows57, coinsOf50, h, hn] using hwd⟩
    · exact ⟨.inr (⟨k, hk8⟩, .root i), by simpa [windows57, coinsOf50, h, hr'] using hwd⟩
    · exact ⟨.inr (⟨k, hk8⟩, .saltSeed i), by simpa [windows57, coinsOf50, h, hsd] using hwd⟩

/-- WholeCallCover39 for the real call, GIVEN the one remaining attachment premise `logRead`: every non-shared address
in the fresh cache of the simulator run `r` that the decoder does not mention is the address of a non-statement read of the
labelled log of the call at the coins and tape of the joint coordinate vector.  Coordinates are the tape cells and the
coin coordinates, the inventory is all of them (card 28,427,320), the window map is `windows57`. -/
theorem wholeCallCover57 {C0 D0 : Type} (s0 : CallInputs21 C0 D0) (store : Store)
    (guard : sourcePublicCheck s0.publicInput = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s0).encodeC2 r hs i).length = 128)
    {X O : Type} (reads : O → List (Bytes × State))
    (r : X → (J57 → State) → List (Bytes × State) × Option O)
    (logRead : ∀ (x : X) (v : J57 → State) (i : Bytes), i ≠ s0.publicInput.pubBytes →
      AspisRR.Round139.freshCache (fun b => b = s0.publicInput.pubBytes) (r x v).1 i ≠ none →
      (match (r x v).2 with | none => True | some pi => ∀ e ∈ reads pi, e.1 ≠ i) →
      ∃ (sigma : ↥(sourceShared35 (withCoins50 s0 (fun cn => v (Sum.inr cn))) store) → State)
        (e : (Occurrence33 × Bytes) × State),
        e ∈ (eval (nativeLabelHash36s (sourceHash35 (withCoins50 s0 (fun cn => v (Sum.inr cn))) store
          ⟨store, .exhausted, []⟩ (fun t => v (Sum.inl t)) sigma))
          (guarded33 (withCoins50 s0 (fun cn => v (Sum.inr cn))) store)).1 ∧ e.1.2 = i) :
    WholeCallCover39 (fun b => b = s0.publicInput.pubBytes) reads r (fun _ _ => (Finset.univ : Finset J57))
      (fun j i => windows57 s0.publicInput.pubBytes.length j i) := by
  intro x v i hS hc hl
  have hne : i ≠ s0.publicInput.pubBytes := hS
  obtain ⟨sigma, e, he, ei⟩ := logRead x v i hne hc hl
  obtain ⟨j, hj⟩ := coordinate_cover57 s0 store guard c2width (fun cn => v (Sum.inr cn))
    (fun t => v (Sum.inl t)) sigma e he (by rw [ei]; exact hne)
  refine ⟨j, Finset.mem_univ _, ?_⟩
  rw [ei] at hj
  cases j with
  | inl t => simpa using hj
  | inr cn => simpa using hj

end Coordinates

section Final
variable {C0 D0 : Type} (s0 : CallInputs21 C0 D0) (store : Store)

/-- The alias event is empty for the cache-mode game tree: `aliasBound` with P = 0. -/
theorem aliasBound57 {Pi : Type} (publish : CallResult21 → Pi) (pc : (↥(AD57 s0 store) → State) × PC50) :
    mass (uniform : (Fin 28427056 → State) → ℚ)
      (fun u => Alias (S57 s0 store) (gameTree57 s0 store publish) (pc.1, pc.2, u)) ≤
      ((0 : Nat) : ℚ) / ((1 : Nat) : ℚ) := by
  have h : ∀ u, ¬ Alias (S57 s0 store) (gameTree57 s0 store publish) (pc.1, pc.2, u) := fun u =>
    off_Alias29 (S57 s0 store) (enc57 s0 store) publish (publish ⟨store, .exhausted, []⟩) 28427056
      (fun c => honestCallGuarded21 (withCoins50 s0 c) store) (pc.1, pc.2, u)
  have : mass (uniform : (Fin 28427056 → State) → ℚ)
      (fun u => Alias (S57 s0 store) (gameTree57 s0 store publish) (pc.1, pc.2, u)) = 0 := by
    unfold mass
    simp [h]
  rw [this]
  simp

/-- The collision bound of the game tree: any classifier, `Coll30`. -/
theorem collisionBound57 {Pi : Type} (publish : CallResult21 → Pi)
    (kind : (Fin 28427056 → State) → Fin 28427056 → Option WholeKind30)
    (pc : (↥(AD57 s0 store) → State) × PC50) :
    mass (uniform : (Fin 28427056 → State) → ℚ)
      (AnswerCollision30 (S57 s0 store) (gameTree57 s0 store publish pc.2)
        (sharedContext (S57 s0 store) pc.1) kind) ≤ Coll30 :=
  call_collision_bound30 _ _ _ kind

end Final

end PTOP.AspisPrivacyCertificate57fP

#print axioms PTOP.AspisPrivacyCertificate57fP.coordinate_cover57
#print axioms PTOP.AspisPrivacyCertificate57fP.wholeCallCover57
#print axioms PTOP.AspisPrivacyCertificate57fP.aliasBound57
#print axioms PTOP.AspisPrivacyCertificate57fP.collisionBound57
