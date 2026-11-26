import AspisPrivacyCertificate55eP
import AspisPrivacyCertificate57cP
import AspisPrivacyCertificate57fP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate57g.lean (sha256 df51b144fef0b7f6): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 10, part g (suffix 57): privacy_final57. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate57gP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57bP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57dP PTOP.AspisPrivacyCertificate57eP PTOP.AspisPrivacyCertificate56bP PTOP.AspisPrivacyCertificate56cP PTOP.AspisPrivacyCertificate55eP PTOP.AspisPrivacyCertificate55gP
open PTOP.AspisPrivacyCertificate56fP PTOP.AspisPrivacyCertificate56gP PTOP.AspisPrivacyCertificate56hP PTOP.AspisPrivacyCertificate56iP PTOP.AspisPrivacyCertificate56jP PTOP.AspisPrivacyCertificate56kP
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot CausalWitness20P LinkModel LinkModelPivot SpecAttemptPivot
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PrivacyGame PrivacyGame.Chain T1AssemblyPivot CallLawPivot
open PVSim.Causal (CallInputs21 CallResult21 backbone21 sourcePublicCheck)
open PVSim.Prelude (Store)
open PTOP.AspisPrivacyCertificate57fP
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false








section Final
variable {C0 D0 : Type} (s0 : CallInputs21 C0 D0) (store : Store)

/-- The collision-free points: no answer collision of the game tree at coins `c`, shared answers `σ`, tape `u`. -/
def cf57 {Pi : Type} (publish : CallResult21 → Pi)
    (kind : (Fin 28427056 → State) → Fin 28427056 → Option WholeKind30) :
    PC50 → (↥(S57 s0 store) → State) → (Fin 28427056 → State) → Prop :=
  fun c σ u => ¬ AnswerCollision30 (S57 s0 store) (gameTree57 s0 store publish c) σ kind u

attribute [-instance] Subtype.instDecidableEq

/-- `privacy_final57`: `privacy_final56` for the real call's game (carrier `AD57`, tree `gameTree57`, coins `PC50`,
n = 28,427,056, alias bound with P = 0, M = 1), with DISCHARGED: `preCover` (`preCover57`), `hcf` (by the choice
`collision = AnswerCollision30`, `cf = not collision`), `aliasBound` (`aliasBound57`), `collisionBound` (`collisionBound57`),
`hmem` (inside the classification).  REMAINING hypotheses: `b1`, `law`, `hitBound`, `approxUp`, `approxLo`, `ke`,
the guard and `c2width` of the call, `hall` (every coin coordinate is counted in NK or NR: ADDED, a counting premise
that the pass-8 numbers implicitly used).  The bound expression is `privacy_final56`'s with P = 0, M = 1. -/
theorem privacy_final57 {Pi R Y : Type} [Fintype Pi] [Fintype Y] {Q1 Q2 : Nat}
    (publish : CallResult21 → Pi)
    (guard : sourcePublicCheck s0.publicInput = true)
    (c2width : ∀ r hs i, ((backbone21 s0).encodeC2 r hs i).length = 128)
    (kind : (Fin 28427056 → State) → Fin 28427056 → Option WholeKind30)
    (mark : Pi → ↥(AD57 s0 store) → Prop) (det : Pi → ↥(AD57 s0 store) → Option State)
    (b1 : ∀ c, B1cf56 (S57 s0 store) (gameTree57 s0 store publish c) mark det (cf57 s0 store publish kind c))
    (d : TwoPhase ↥(AD57 s0 store) State Pi R Q1 Q2)
    (isKey : CoinCoord50 → Prop) (mu : PC50 → ℚ) (h : Nat)
    (ke : KeysEntropy51 (_root_.Equiv.refl PC50) isKey mu h)
    (NK NR : Finset CoinCoord50) (hNK : ∀ cn ∈ NK, ¬ isKey cn) (hNR : ∀ cn ∈ NR, isKey cn)
    (hall : ∀ cn : CoinCoord50, cn ∈ NK ∨ cn ∈ NR)
    (v : ((↥(AD57 s0 store) → State) × PC50) → Y → ℚ) (hv : ∀ pc y, 0 ≤ v pc y)
    (gm : ((↥(AD57 s0 store) → State) × PC50) → Y → Pi)
    (badI : ((↥(AD57 s0 store) → State) × PC50) → Y → Prop)
    (law : ∀ pc : (↥(AD57 s0 store) → State) × PC50, SameLaw (uniform : (Fin 28427056 → State) → ℚ)
      (kill30 (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (gameTree57 s0 store publish) (pc.1, pc.2, u) ∨
          AnswerCollision30 (S57 s0 store) (gameTree57 s0 store publish pc.2) (sharedContext (S57 s0 store) pc.1) kind u)
        (fun u => (fresh (S57 s0 store) (gameTree57 s0 store publish pc.2) (fun _ => none) u
          (sharedContext (S57 s0 store) pc.1)).output))
      (v pc) (fun y => if badI pc y then none else some (gm pc y)))
    (eps : ℚ) (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ) (hitE : ℚ)
    (hitBound : mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28427056) mu)
      (PrivacyGame.Chain.Hit (S57 s0 store) (gameTree57 s0 store publish) det d) ≤ hitE)
    (approxUp : ∀ pc : (↥(AD57 s0 store) → State) × PC50,
      mass (v pc) (fun y => PrivacyGame.Chain.G4 det d (pc.1, gm pc y) = true ∧ ¬badI pc y) ≤ baseline pc + K*eps)
    (approxLo : ∀ pc : (↥(AD57 s0 store) → State) × PC50,
      baseline pc ≤ mass (v pc) (fun y => PrivacyGame.Chain.G4 det d (pc.1, gm pc y) = true ∧ ¬badI pc y) +
        mass (v pc) (badI pc) + K*eps) :
    |mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28427056) mu)
        (fun x => PrivacyGame.Chain.G0 (gameTree57 s0 store publish) d x = true) -
      ∑ pc : (↥(AD57 s0 store) → State) × PC50,
        ((uniform : (↥(AD57 s0 store) → State) → ℚ) pc.1 * mu pc.2) * baseline pc| ≤
      ((0 : Nat) : ℚ) / ((1 : Nat) : ℚ) +
      ((Q1 : ℚ) * ((28427056 : Nat) + NK.card) / Fintype.card State + (Q1 : ℚ) * NR.card / (2 ^ h : ℚ)) +
      hitE + K*eps + Coll30 := by
  have : Nonempty PC50 := ⟨fun _ => PVSim.Causal.zero⟩
  have pre : ∀ x : Space ↥(AD57 s0 store) State PC50 28427056,
      ∀ a ∈ (freshRun (S57 s0 store) (gameTree57 s0 store publish) x).reads,
      ∃ w ∈ windows56 s0.publicInput.pubBytes.length (Subtype.val a),
        (∃ i : Fin 28427056, x.2.2 i = w) ∨ (∃ cn ∈ NK, (_root_.Equiv.refl PC50) x.2.1 cn = w) ∨
          (∃ cn ∈ NR, (_root_.Equiv.refl PC50) x.2.1 cn = w) := by
    intro x a ha
    obtain ⟨w, hw, hc⟩ := preCover57 s0 store publish guard c2width x a ha
    refine ⟨w, hw, ?_⟩
    rcases hc with hi | ⟨cn, hcn⟩
    · exact Or.inl hi
    · rcases hall cn with h1 | h2
      · exact Or.inr (Or.inl ⟨cn, h1, hcn⟩)
      · exact Or.inr (Or.inr ⟨cn, h2, hcn⟩)
  have key := privacy_final56 (A := ↥(AD57 s0 store)) (Pi := Pi) (R := R) (C := PC50) (Cn := CoinCoord50) (Y := Y)
    (n := 28427056) (Q1 := Q1) (Q2 := Q2) (S57 s0 store) (gameTree57 s0 store publish) mark det
    (cf57 s0 store publish kind) b1 d (_root_.Equiv.refl PC50) isKey mu h ke NK NR hNK hNR
    Subtype.val s0.publicInput.pubBytes.length pre v hv gm badI
    (fun pc u => AnswerCollision30 (S57 s0 store) (gameTree57 s0 store publish pc.2)
      (sharedContext (S57 s0 store) pc.1) kind u)
    (fun pc u hn => hn) law 0 1 eps baseline hitE (aliasBound57 s0 store publish)
    (collisionBound57 s0 store publish kind) hitBound approxUp approxLo
  exact key

end Final

/-- The PreAny term of `privacy_final57` at h = 190 (keys: at most 8 key coordinates).  NK and NR partition the 264 coin
coordinates (`hall` and the disjointness `hNK`/`hNR`), so `|NK| + |NR| = 264`; with `|NR| <= 8` we have `|NK| <= 264`
(the pass-8 figure `|NK| = 256` holds only when there are exactly 8 key coordinates).  Either way the term is below
`Q1 / 2^158`. -/
theorem preany_numbers57 (Q1 kk nk : Nat) (hnk : nk ≤ 264) (hk : kk ≤ 8) :
    (Q1 : ℚ) * ((28427056 : Nat) + nk) / Fintype.card State + (Q1 : ℚ) * kk / (2 ^ 190 : ℚ) ≤
      (Q1 : ℚ) / (2 : ℚ) ^ 158 := by
  rw [state_bits49]
  push_cast
  have hQ : (0 : ℚ) ≤ Q1 := Nat.cast_nonneg _
  have hn : (nk : ℚ) ≤ 264 := by exact_mod_cast hnk
  have hk' : (kk : ℚ) ≤ 8 := by exact_mod_cast hk
  have e1 : (Q1 : ℚ) * (28427056 + nk) / 2 ^ 256 ≤ (Q1 : ℚ) * 28427320 / 2 ^ 256 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hQ) (by positivity)
  have e2 : (Q1 : ℚ) * kk / 2 ^ 190 ≤ (Q1 : ℚ) * 8 / 2 ^ 190 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk' hQ) (by positivity)
  have e3 : (Q1 : ℚ) * 28427320 / 2 ^ 256 + (Q1 : ℚ) * 8 / 2 ^ 190 ≤ (Q1 : ℚ) / 2 ^ 158 := by
    have eq : (Q1 : ℚ) * 28427320 / 2 ^ 256 + (Q1 : ℚ) * 8 / 2 ^ 190 =
        (Q1 : ℚ) * (28427320 / 2 ^ 256 + 8 / 2 ^ 190) := by ring
    rw [eq]
    calc (Q1 : ℚ) * (28427320 / 2 ^ 256 + 8 / 2 ^ 190) ≤ (Q1 : ℚ) * (1 / 2 ^ 158) :=
          mul_le_mul_of_nonneg_left (by norm_num) hQ
      _ = (Q1 : ℚ) / 2 ^ 158 := by ring
  linarith

end PTOP.AspisPrivacyCertificate57gP

#print axioms PTOP.AspisPrivacyCertificate57gP.privacy_final57
#print axioms PTOP.AspisPrivacyCertificate57gP.preany_numbers57
