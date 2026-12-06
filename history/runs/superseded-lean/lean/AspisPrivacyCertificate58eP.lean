import AspisPrivacyCertificate58dP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate58e.lean (sha256 411d0eda1c2d3d38): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 11, part e (suffix 58): B1 reduced to a lane-side statement, and `privacy_final58`,
`privacy_final58_distinct`.

(2) b1_of_lane58: `LaneFwd58` (the forward coverage of the decoder at the executed run of a `Glob38`, stated ONLY on the
composition lane's objects) implies `B1cf56` of the game tree at every collision-free point, via `glob_of_game_tape58`.
What is NOT proved is `LaneFwd58` for the canonical decoder: see the report (the identification of the game's observation
`Pi`, `publish`, `det`, `mark` with the extended observation `Obs51` / `wholeReads48` and the transcript readback).

(6) privacy_final58 / privacy_final58_distinct: `privacy_final56` / `privacy_final56_distinct` at the real call with
  DISCHARGED: preCover (preCover57), hcf, aliasBound (aliasBound57), collisionBound (collisionBound57 with the
  pc-dependent classifier `wholeClassifier35`), the LAW (law58, on the common sum-type carrier `Y58`), and b1 reduced to
  `LaneFwd58`.
  CHANGED: the game's observation is `Observation31 Pi0` with publication `sourceOutput31 publish0` (the lane's own
  observation); the classifier of the collision event is the lane's `wholeClassifier35` of the game tree (it depended on `kind`,
  a free classifier, before; Coll30 is charged for any classifier so the bound is unchanged); `v`, `gm`, `badI` are the lane's
  (`v58`, `gm58`, `badI58`) instead of free parameters, so `approxUp`/`approxLo` are now statements about THESE objects.
  ADDED: `hvar : s0.variant = 2` (the Glob38 precheck field).
  REMAINING: `lane` (LaneFwd58), `hitBound`, `approxUp`, `approxLo`, `ke`, `hall`, guard, `hvar`, `c2width`. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate58eP
variable (pivot : Fin 10 → Bool)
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

section B1
variable {C0 D0 Pi0 : Type} (s0 : CallInputs21 C0 D0) (store : Store) (publish0 : PVSim.Causal.Publication → Pi0)

/-- The collision-free points of the game tree for the classifier `wholeClassifier35` of the game tree. -/
def cf58 : PC50 → (↥(S57 s0 store) → State) → (Fin 28427056 → State) → Prop :=
  fun c σ u => ¬ AnswerCollision30 (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0) c) σ
    (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
      (gameTree57 s0 store (sourceOutput31 publish0) c) σ) u

/-- THE LANE-SIDE FORWARD COVERAGE of a decoder `det` with marking `mark`: at the executed run of every `Glob38`
(collision-free global role run) of the lane, every pair `(a, b)` of the decoder of the observation `sourceOutput31 publish0
G.g.out` is the encoding of an address of the lane's address set whose recorded answer in the run is `b`, and is marked.
Stated only on the lane's objects (the game appears only through the encodings `enc57`, `enc38`). -/
def LaneFwd58 (mark : Observation31 Pi0 → ↥(AD57 s0 store) → Prop)
    (det : Observation31 Pi0 → ↥(AD57 s0 store) → Option State) : Prop :=
  ∀ (pc : PC50) (h : ↥(AD57 s0 store) → State) (ρ : Occurrence33 → State)
    (G : Glob38 (withCoins50 s0 pc) store (fun _ => h (anchor57 s0 store)) ρ) (a : ↥(AD57 s0 store)) (b : State),
    det (sourceOutput31 publish0 G.g.out) a = some b →
    mark (sourceOutput31 publish0 G.g.out) a ∧
      ∃ a0 ∈ sourceAddresses35 (withCoins50 s0 pc) store, a = enc57 s0 store a0 ∧
        G.g.cache (enc38 (withCoins50 s0 pc) store a0) = some b

/-- B1 (forward coverage, collision-free points) of the game tree from the lane-side statement. -/
theorem b1_of_lane58 (mark : Observation31 Pi0 → ↥(AD57 s0 store) → Prop)
    (det : Observation31 Pi0 → ↥(AD57 s0 store) → Option State)
    (guard : sourcePublicCheck s0.publicInput = true) (hvar : s0.variant = 2)
    (c2width : ∀ (pc : PC50) (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 (withCoins50 s0 pc)).encodeC2 r hs i).length = 128)
    (lane : LaneFwd58 s0 store publish0 mark det) (c : PC50) :
    B1cf56 (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0) c) mark det (cf58 s0 store publish0 c) := by
  intro sigma u hcf a b hd
  obtain ⟨h, hsig⟩ : ∃ h : ↥(AD57 s0 store) → State, sharedContext (S57 s0 store) h = sigma := by
    refine ⟨fun a => if ha : a ∈ S57 s0 store then sigma ⟨a, ha⟩ else zero, ?_⟩
    funext a
    simp [sharedContext, a.2]
  subst hsig
  obtain ⟨ρ, G, hG, hh, hout, hcache⟩ := glob_of_game_tape58 s0 store (sourceOutput31 publish0) c h u guard hvar
    (c2width c) hcf
  rw [hout] at hd ⊢
  obtain ⟨hm, a0, ha0, hae, hb⟩ := lane c h ρ G a b hd
  refine ⟨hm, ?_⟩
  rw [hae, hcache a0 ha0, hb]

end B1

section Final
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] average role_split33 guarded33
variable {C0 D0 Pi0 : Type} (s0 : CallInputs21 C0 D0) (store : Store) (publish0 : PVSim.Causal.Publication → Pi0)

theorem v58_nonneg (pc : (↥(AD57 s0 store) → State) × PC50) (y : Y58 s0 store) : 0 ≤ v58 s0 store pc y := by
  unfold v58
  split_ifs
  · positivity
  · exact le_refl _

/-- `privacy_final58`. -/
theorem privacy_final58 {R : Type} [Fintype (Observation31 Pi0)] {Q1 Q2 : Nat}
    (guard : sourcePublicCheck s0.publicInput = true) (hvar : s0.variant = 2)
    (c2width : ∀ (pc : PC50) (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 (withCoins50 s0 pc)).encodeC2 r hs i).length = 128)
    (mark : Observation31 Pi0 → ↥(AD57 s0 store) → Prop)
    (det : Observation31 Pi0 → ↥(AD57 s0 store) → Option State)
    (lane : LaneFwd58 s0 store publish0 mark det)
    (d : TwoPhase ↥(AD57 s0 store) State (Observation31 Pi0) R Q1 Q2)
    (isKey : CoinCoord50 → Prop) (mu : PC50 → ℚ) (h : Nat)
    (ke : KeysEntropy51 (_root_.Equiv.refl PC50) isKey mu h)
    (NK NR : Finset CoinCoord50) (hNK : ∀ cn ∈ NK, ¬ isKey cn) (hNR : ∀ cn ∈ NR, isKey cn)
    (hall : ∀ cn : CoinCoord50, cn ∈ NK ∨ cn ∈ NR)
    (eps : ℚ) (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ) (hitE : ℚ)
    (hitBound : mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28427056) mu)
      (PrivacyGame.Chain.Hit (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0)) det d) ≤ hitE)
    (approxUp : ∀ pc : (↥(AD57 s0 store) → State) × PC50,
      mass (v58 s0 store pc) (fun y => PrivacyGame.Chain.G4 det d (pc.1, gm58 s0 store publish0 pc y) = true ∧
        ¬badI58 s0 store pc y) ≤ baseline pc + K*eps)
    (approxLo : ∀ pc : (↥(AD57 s0 store) → State) × PC50,
      baseline pc ≤ mass (v58 s0 store pc) (fun y => PrivacyGame.Chain.G4 det d (pc.1, gm58 s0 store publish0 pc y) = true ∧
        ¬badI58 s0 store pc y) + mass (v58 s0 store pc) (badI58 s0 store pc) + K*eps) :
    |mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28427056) mu)
        (fun x => PrivacyGame.Chain.G0 (gameTree57 s0 store (sourceOutput31 publish0)) d x = true) -
      ∑ pc : (↥(AD57 s0 store) → State) × PC50,
        ((uniform : (↥(AD57 s0 store) → State) → ℚ) pc.1 * mu pc.2) * baseline pc| ≤
      ((0 : Nat) : ℚ) / ((1 : Nat) : ℚ) +
      ((Q1 : ℚ) * ((28427056 : Nat) + NK.card) / Fintype.card State + (Q1 : ℚ) * NR.card / (2 ^ h : ℚ)) +
      hitE + K*eps + Coll30 := by
  have : Nonempty PC50 := ⟨fun _ => PVSim.Causal.zero⟩
  have c2w0 : ∀ r hs i, ((backbone21 s0).encodeC2 r hs i).length = 128 :=
    fun r hs i => c2width (fun _ => PVSim.Causal.zero) r hs i
  have pre : ∀ x : Space ↥(AD57 s0 store) State PC50 28427056,
      ∀ a ∈ (freshRun (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0)) x).reads,
      ∃ w ∈ windows56 s0.publicInput.pubBytes.length (Subtype.val a),
        (∃ i : Fin 28427056, x.2.2 i = w) ∨ (∃ cn ∈ NK, (_root_.Equiv.refl PC50) x.2.1 cn = w) ∨
          (∃ cn ∈ NR, (_root_.Equiv.refl PC50) x.2.1 cn = w) := by
    intro x a ha
    obtain ⟨w, hw, hc⟩ := preCover57 s0 store (sourceOutput31 publish0) guard c2w0 x a ha
    refine ⟨w, hw, ?_⟩
    rcases hc with hi | ⟨cn, hcn⟩
    · exact Or.inl hi
    · rcases hall cn with h1 | h2
      · exact Or.inr (Or.inl ⟨cn, h1, hcn⟩)
      · exact Or.inr (Or.inr ⟨cn, h2, hcn⟩)
  have hb1 := b1_of_lane58 s0 store publish0 mark det guard hvar c2width lane
  have hlaw := law58 s0 store publish0 guard hvar c2width
  have hnn := v58_nonneg s0 store
  have hali := aliasBound57 s0 store (sourceOutput31 publish0)
  have hcol : ∀ pc : (↥(AD57 s0 store) → State) × PC50, mass (uniform : (Fin 28427056 → State) → ℚ)
      (fun u => AnswerCollision30 (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0) pc.2)
        (sharedContext (S57 s0 store) pc.1)
        (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
          (gameTree57 s0 store (sourceOutput31 publish0) pc.2) (sharedContext (S57 s0 store) pc.1)) u) ≤ Coll30 :=
    fun pc => collisionBound57 s0 store (sourceOutput31 publish0)
      (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
        (gameTree57 s0 store (sourceOutput31 publish0) pc.2) (sharedContext (S57 s0 store) pc.1)) pc
  have key := privacy_final56 (A := ↥(AD57 s0 store)) (Pi := Observation31 Pi0) (R := R) (C := PC50) (Cn := CoinCoord50)
    (Y := Y58 s0 store) (n := 28427056) (Q1 := Q1) (Q2 := Q2) (S57 s0 store)
    (gameTree57 s0 store (sourceOutput31 publish0)) mark det (cf58 s0 store publish0)
    hb1 d (_root_.Equiv.refl PC50) isKey mu h ke NK NR
    hNK hNR Subtype.val s0.publicInput.pubBytes.length pre (v58 s0 store) hnn
    (gm58 s0 store publish0) (badI58 s0 store)
    (fun pc u => AnswerCollision30 (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0) pc.2)
      (sharedContext (S57 s0 store) pc.1)
      (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
        (gameTree57 s0 store (sourceOutput31 publish0) pc.2) (sharedContext (S57 s0 store) pc.1)) u)
    (fun pc u hn => hn) (fun pc => by convert hlaw pc) 0 1 eps baseline hitE
    hali hcol
    hitBound approxUp approxLo
  exact key

/-- `privacy_final58_distinct`: the executed (conditioned) key law, PreAny and Hit terms divided by `delta`. -/
theorem privacy_final58_distinct {R : Type} [Fintype (Observation31 Pi0)] {Q1 Q2 : Nat}
    (guard : sourcePublicCheck s0.publicInput = true) (hvar : s0.variant = 2)
    (c2width : ∀ (pc : PC50) (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 (withCoins50 s0 pc)).encodeC2 r hs i).length = 128)
    (mark : Observation31 Pi0 → ↥(AD57 s0 store) → Prop)
    (det : Observation31 Pi0 → ↥(AD57 s0 store) → Option State)
    (lane : LaneFwd58 s0 store publish0 mark det)
    (d : TwoPhase ↥(AD57 s0 store) State (Observation31 Pi0) R Q1 Q2)
    (isKey : CoinCoord50 → Prop) (mu : PC50 → ℚ) (h : Nat)
    (ke : KeysEntropy51 (_root_.Equiv.refl PC50) isKey mu h) (Dc : PC50 → Prop) (delta : ℚ) (hdelta : 0 < delta)
    (hD : delta ≤ ∑ c, (if Dc c then mu c else 0))
    (NK NR : Finset CoinCoord50) (hNK : ∀ cn ∈ NK, ¬ isKey cn) (hNR : ∀ cn ∈ NR, isKey cn)
    (hall : ∀ cn : CoinCoord50, cn ∈ NK ∨ cn ∈ NR)
    (eps : ℚ) (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ) (hitE : ℚ)
    (hitBound : mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28427056) mu)
      (PrivacyGame.Chain.Hit (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0)) det d) ≤ hitE)
    (approxUp : ∀ pc : (↥(AD57 s0 store) → State) × PC50,
      mass (v58 s0 store pc) (fun y => PrivacyGame.Chain.G4 det d (pc.1, gm58 s0 store publish0 pc y) = true ∧
        ¬badI58 s0 store pc y) ≤ baseline pc + K*eps)
    (approxLo : ∀ pc : (↥(AD57 s0 store) → State) × PC50,
      baseline pc ≤ mass (v58 s0 store pc) (fun y => PrivacyGame.Chain.G4 det d (pc.1, gm58 s0 store publish0 pc y) = true ∧
        ¬badI58 s0 store pc y) + mass (v58 s0 store pc) (badI58 s0 store pc) + K*eps) :
    |mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28427056) (condLaw55 mu Dc))
        (fun x => PrivacyGame.Chain.G0 (gameTree57 s0 store (sourceOutput31 publish0)) d x = true) -
      ∑ pc : (↥(AD57 s0 store) → State) × PC50,
        ((uniform : (↥(AD57 s0 store) → State) → ℚ) pc.1 * condLaw55 mu Dc pc.2) * baseline pc| ≤
      ((0 : Nat) : ℚ) / ((1 : Nat) : ℚ) +
      ((Q1 : ℚ) * ((28427056 : Nat) + NK.card) / Fintype.card State + (Q1 : ℚ) * NR.card / (2 ^ h : ℚ)) / delta +
      hitE / delta + K*eps + Coll30 := by
  have : Nonempty PC50 := ⟨fun _ => PVSim.Causal.zero⟩
  have c2w0 : ∀ r hs i, ((backbone21 s0).encodeC2 r hs i).length = 128 :=
    fun r hs i => c2width (fun _ => PVSim.Causal.zero) r hs i
  have pre : ∀ x : Space ↥(AD57 s0 store) State PC50 28427056,
      ∀ a ∈ (freshRun (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0)) x).reads,
      ∃ w ∈ windows56 s0.publicInput.pubBytes.length (Subtype.val a),
        (∃ i : Fin 28427056, x.2.2 i = w) ∨ (∃ cn ∈ NK, (_root_.Equiv.refl PC50) x.2.1 cn = w) ∨
          (∃ cn ∈ NR, (_root_.Equiv.refl PC50) x.2.1 cn = w) := by
    intro x a ha
    obtain ⟨w, hw, hc⟩ := preCover57 s0 store (sourceOutput31 publish0) guard c2w0 x a ha
    refine ⟨w, hw, ?_⟩
    rcases hc with hi | ⟨cn, hcn⟩
    · exact Or.inl hi
    · rcases hall cn with h1 | h2
      · exact Or.inr (Or.inl ⟨cn, h1, hcn⟩)
      · exact Or.inr (Or.inr ⟨cn, h2, hcn⟩)
  have hb1 := b1_of_lane58 s0 store publish0 mark det guard hvar c2width lane
  have hlaw := law58 s0 store publish0 guard hvar c2width
  have hnn := v58_nonneg s0 store
  have hali := aliasBound57 s0 store (sourceOutput31 publish0)
  have hcol : ∀ pc : (↥(AD57 s0 store) → State) × PC50, mass (uniform : (Fin 28427056 → State) → ℚ)
      (fun u => AnswerCollision30 (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0) pc.2)
        (sharedContext (S57 s0 store) pc.1)
        (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
          (gameTree57 s0 store (sourceOutput31 publish0) pc.2) (sharedContext (S57 s0 store) pc.1)) u) ≤ Coll30 :=
    fun pc => collisionBound57 s0 store (sourceOutput31 publish0)
      (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
        (gameTree57 s0 store (sourceOutput31 publish0) pc.2) (sharedContext (S57 s0 store) pc.1)) pc
  have key := privacy_final56_distinct (A := ↥(AD57 s0 store)) (Pi := Observation31 Pi0) (R := R) (C := PC50)
    (Cn := CoinCoord50) (Y := Y58 s0 store) (n := 28427056) (Q1 := Q1) (Q2 := Q2) (S57 s0 store)
    (gameTree57 s0 store (sourceOutput31 publish0)) mark det (cf58 s0 store publish0)
    hb1 d (_root_.Equiv.refl PC50) isKey mu h ke Dc delta
    hdelta hD NK NR hNK hNR Subtype.val s0.publicInput.pubBytes.length pre (v58 s0 store) hnn
    (gm58 s0 store publish0) (badI58 s0 store)
    (fun pc u => AnswerCollision30 (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0) pc.2)
      (sharedContext (S57 s0 store) pc.1)
      (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
        (gameTree57 s0 store (sourceOutput31 publish0) pc.2) (sharedContext (S57 s0 store) pc.1)) u)
    (fun pc u hn => hn) (fun pc => by convert hlaw pc) 0 1 eps baseline hitE
    hali hcol
    hitBound approxUp approxLo
  exact key

end Final

end PTOP.AspisPrivacyCertificate58eP

#print axioms PTOP.AspisPrivacyCertificate58eP.b1_of_lane58
#print axioms PTOP.AspisPrivacyCertificate58eP.privacy_final58
#print axioms PTOP.AspisPrivacyCertificate58eP.privacy_final58_distinct
