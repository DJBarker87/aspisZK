import AspisPrivacyCertificate57bP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate57c.lean (sha256 8adfb37efb819cf8): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 10, part c (suffix 57): the common address carrier across PC50, the game tree of the real call, and the transfer of its fresh reads to the labelled log. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate57cP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57bP ComposeArithmetic25P
open PTOP.AspisPrivacyCertificate56iP PTOP.AspisPrivacyCertificate56jP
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




section Obs
variable {O Z1 Z2 : Type}

theorem tapeEval_obs57 {A : Type} [Fintype A] (S : Finset A) (encode : Bytes → A)
    (o1 : O → Z1) (c1 : Z1) (o2 : O → Z2) (c2 : Z2) :
    ∀ (n : Nat) (p : Program Bytes State O) (c : Cache A State) (u : Fin n → State) (sigma : ↥S → State),
      (tapeEval29 S encode o1 c1 n p c u sigma).cache = (tapeEval29 S encode o2 c2 n p c u sigma).cache ∧
      (tapeEval29 S encode o1 c1 n p c u sigma).reads = (tapeEval29 S encode o2 c2 n p c u sigma).reads := by
  intro n
  induction n with
  | zero => intro p c u sigma; cases p <;> exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro p c u sigma
    cases p with
    | done o => exact ih (.done o) c (Fin.tail u) sigma
    | ask a k =>
      let b : State := if h : encode a ∈ S then sigma ⟨encode a, h⟩ else (c (encode a)).getD (u 0)
      let c' : Cache A State := Function.update c (encode a) (some b)
      have i := ih (k b) c' (Fin.tail u) sigma
      have e1 : (tapeEval29 S encode o1 c1 (n+1) (.ask a k) c u sigma).cache =
        (tapeEval29 S encode o1 c1 n (k b) c' (Fin.tail u) sigma).cache := rfl
      have e2 : (tapeEval29 S encode o2 c2 (n+1) (.ask a k) c u sigma).cache =
        (tapeEval29 S encode o2 c2 n (k b) c' (Fin.tail u) sigma).cache := rfl
      have r1 : (tapeEval29 S encode o1 c1 (n+1) (.ask a k) c u sigma).reads =
          if encode a ∈ S then (tapeEval29 S encode o1 c1 n (k b) c' (Fin.tail u) sigma).reads
          else insert (encode a) (tapeEval29 S encode o1 c1 n (k b) c' (Fin.tail u) sigma).reads := rfl
      have r2 : (tapeEval29 S encode o2 c2 (n+1) (.ask a k) c u sigma).reads =
          if encode a ∈ S then (tapeEval29 S encode o2 c2 n (k b) c' (Fin.tail u) sigma).reads
          else insert (encode a) (tapeEval29 S encode o2 c2 n (k b) c' (Fin.tail u) sigma).reads := rfl
      rw [e1, e2, r1, r2, i.2]
      exact ⟨i.1, rfl⟩

theorem tapeEval_reads_notS57 {A : Type} [Fintype A] (S : Finset A) (encode : Bytes → A)
    (o1 : O → Z1) (c1 : Z1) :
    ∀ (n : Nat) (p : Program Bytes State O) (c : Cache A State) (u : Fin n → State) (sigma : ↥S → State),
      ∀ a ∈ (tapeEval29 S encode o1 c1 n p c u sigma).reads, a ∉ S := by
  intro n
  induction n with
  | zero => intro p c u sigma a ha; cases p <;> simp [tapeEval29, ComposeP.tapeEval] at ha
  | succ n ih =>
    intro p c u sigma a ha
    cases p with
    | done o => exact ih (.done o) c (Fin.tail u) sigma a ha
    | ask a' k =>
      let b : State := if h : encode a' ∈ S then sigma ⟨encode a', h⟩ else (c (encode a')).getD (u 0)
      let c' : Cache A State := Function.update c (encode a') (some b)
      have r1 : (tapeEval29 S encode o1 c1 (n+1) (.ask a' k) c u sigma).reads =
          if encode a' ∈ S then (tapeEval29 S encode o1 c1 n (k b) c' (Fin.tail u) sigma).reads
          else insert (encode a') (tapeEval29 S encode o1 c1 n (k b) c' (Fin.tail u) sigma).reads := rfl
      rw [r1] at ha
      by_cases hS : encode a' ∈ S
      · rw [if_pos hS] at ha
        exact ih (k b) c' (Fin.tail u) sigma a ha
      · rw [if_neg hS] at ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hS
        · exact ih (k b) c' (Fin.tail u) sigma a ha'

end Obs

section Instance
variable {C0 D0 : Type} (s0 : CallInputs21 C0 D0) (store : Store)

/-- ONE address carrier for every private-coin configuration: the statement address and the all-branch addresses of
the guarded call of every `withCoins50 s0 pc`. -/
def ADrest57 : Finset Bytes :=
  Finset.univ.biUnion fun pc : PC50 => ComposeP.addresses 28423216 (honestCallGuarded21 (withCoins50 s0 pc) store)

def AD57 : Finset Bytes := insert s0.publicInput.pubBytes (ADrest57 s0 store)

attribute [irreducible] AD57 ADrest57

theorem pub_mem57 : s0.publicInput.pubBytes ∈ AD57 s0 store := by
  unfold AD57
  simp

def anchor57 : ↥(AD57 s0 store) := ⟨s0.publicInput.pubBytes, pub_mem57 s0 store⟩

def S57 : Finset ↥(AD57 s0 store) := {anchor57 s0 store}

def enc57 : Bytes → ↥(AD57 s0 store) := ComposeP.recode (AD57 s0 store) (anchor57 s0 store)

/-- The game tree of the real call at coins `pc`, publication `publish`. -/
def gameTree57 {Pi : Type} (publish : CallResult21 → Pi) (pc : PC50) :
    Tree ↥(AD57 s0 store) State Pi 28423216 :=
  observationTree29 (enc57 s0 store) publish (publish ⟨store, .exhausted, []⟩) 28423216
    (honestCallGuarded21 (withCoins50 s0 pc) store)

theorem sourceAddresses_sub57 (pc : PC50) : sourceAddresses35 (withCoins50 s0 pc) store ⊆ AD57 s0 store := by
  intro b hb
  unfold sourceAddresses35 at hb
  unfold AD57
  rcases Finset.mem_insert.mp hb with h | h
  · exact Finset.mem_insert.mpr (Or.inl h)
  · refine Finset.mem_insert.mpr (Or.inr ?_)
    simp only [ADrest57, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨pc, h⟩

theorem recode_val57 (D : Finset Bytes) (anchor : ↥D) (b : Bytes) (h : b ∈ D) :
    (ComposeP.recode D anchor b).val = b := by
  simp [ComposeP.recode, h]


theorem enc57_val (b : Bytes) (h : b ∈ AD57 s0 store) : (enc57 s0 store b).val = b :=
  recode_val57 _ _ b h

theorem enc57_mem_S (b : Bytes) (h : b ∈ AD57 s0 store) :
    enc57 s0 store b ∈ S57 s0 store ↔ b = s0.publicInput.pubBytes := by
  unfold S57
  rw [Finset.mem_singleton, Subtype.ext_iff, enc57_val s0 store b h]
  rfl

theorem firstTouch_props57 {A : Type} [Fintype A] {O : Type} (S : Finset A) (encode : Bytes → A) (n : Nat)
    (p : Program Bytes State O) (cut : O) (u : Fin n → State) (sigma : ↥S → State) :
    (∀ a (ha : a ∈ S), firstTouchHash29 S encode n p cut u sigma a = sigma ⟨a, ha⟩) ∧
    (∀ a b, (tapeEval29 S encode id cut n p (fun _ => none) u sigma).cache a = some b →
      firstTouchHash29 S encode n p cut u sigma a = b) := by
  have hc : SharedCache25 S sigma (tapeEval29 S encode id cut n p (fun _ => none) u sigma).cache := by
    unfold tapeEval29
    rw [← ComposeP.toTree_fresh]
    exact fresh_shared_cache25 S _ _ u sigma (by intro a ha b hb; cases hb)
  constructor
  · intro a ha
    cases he : (tapeEval29 S encode id cut n p (fun _ => none) u sigma).cache a with
    | none => simp [firstTouchHash29, PrivacyGame.Chain.complete, he, ha]
    | some b =>
      simpa only [firstTouchHash29, PrivacyGame.Chain.complete, he, Option.getD_some] using hc a ha b he
  · intro a b hb
    simp only [firstTouchHash29, PrivacyGame.Chain.complete, hb, Option.getD_some]

end Instance

end PTOP.AspisPrivacyCertificate57cP

#print axioms PTOP.AspisPrivacyCertificate57cP.firstTouch_props57
#print axioms PTOP.AspisPrivacyCertificate57cP.tapeEval_obs57
#print axioms PTOP.AspisPrivacyCertificate57cP.tapeEval_reads_notS57
