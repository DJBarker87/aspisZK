import AspisPrivacyCertificate58bP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate58c.lean (sha256 1a3908daecd61294): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 11, part c (suffix 58): THE LAW.  The game's killed output law on the common carrier equals the
composition lane's factor law on its per-call carrier.

CARRIER.  The lane's slice type `Slice38 (withCoins50 s0 pc) store` depends on the coins `pc` through the program
`guarded33 (withCoins50 s0 pc) store`; no equivalence between the types for different `pc` is available.  The common
type is therefore the dependent sum `Y58 = (pc : PC50) x (Fin K -> Slice38 (withCoins50 s0 pc) store)` with the weight
`v58 pc y = 1 / card (fibre of y.1)` on the fibre of `pc` and 0 elsewhere (so the mass of `v58 pc` is the average over the
single fibre of `pc`), `gm58`, `badI58` the lane's model output and bad event at the fibre of `y.1` with the shared
answer `pc.1 anchor`.

STATEMENT (law58).  For every `pc = (table, coins)`: SameLaw of the uniform tape law, killed (Alias or answer collision for
the classifier `wholeClassifier35` of the game tree), against `v58 pc` with the lane's kill-or-model output.  The game's
observation type is `Observation31 Pi0` and its publication is `sourceOutput31 publish0`.
PROOF.  pointwise: the killed game output at `u` is `Phi38 (posRun38 lane u)` (alias empty; game collision <-> lane
collision <-> CollEv38; the game's output is the lane run's output); then factor_core38; then the mass of the sum type.
ADDED premises: guard, `hvar` (the variant, for the Glob38 precheck field), and the C2 width of the call. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate58cP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57bP PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57dP PTOP.AspisPrivacyCertificate58aP PTOP.AspisPrivacyCertificate58bP
open ComposeArithmetic25P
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
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

section Collision
variable {C0 D0 : Type} (s0 : CallInputs21 C0 D0) (store : Store)

/-- A collision of the game's tree is a collision of the lane's tree (the converse of `game_collision_lane58`). -/
theorem lane_collision_game58 {Pi : Type} (publish : CallResult21 → Pi) (pc : PC50)
    (h : ↥(AD57 s0 store) → State) (u : Fin 28423216 → State)
    (hc : AnswerCollision30 (S57 s0 store) (gameTree57 s0 store publish pc) (sharedContext (S57 s0 store) h)
      (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
        (gameTree57 s0 store publish pc) (sharedContext (S57 s0 store) h)) u) :
    sourceBad35 (withCoins50 s0 pc) store (cut38 store) u (fun _ => h (anchor57 s0 store)) := by
  obtain ⟨i, j, a, b, ki, kj, hij, hab, fi, fj, hki, hkj, huv⟩ := hc
  have cp := firstTouches_couple58 (S57 s0 store) (sourceShared35 (withCoins50 s0 pc) store)
    (enc57 s0 store) (enc38 (withCoins50 s0 pc) store) (sourceAddresses35 (withCoins50 s0 pc) store)
    s0.publicInput.pubBytes publish (publish ⟨store, .exhausted, []⟩) id (cut38 store)
    (inj1_58 s0 store pc) (inj2_58 s0 store pc) (mem1_58 s0 store pc) (mem2_58 s0 store pc)
    (sharedContext (S57 s0 store) h) (fun _ => h (anchor57 s0 store)) (sig_58 s0 store pc h)
    28423216 (honestCallGuarded21 (withCoins50 s0 pc) store) (fun _ => none) (fun _ => none) u
    (source_cover35 (withCoins50 s0 pc) store) (fun _ _ => rfl)
  obtain ⟨oi, hoi, gi1, gi2⟩ := cp i
  obtain ⟨oj, hoj, gj1, gj2⟩ := cp j
  have fi' : firstTouches30 (S57 s0 store) (observationTree29 (enc57 s0 store) publish (publish ⟨store, .exhausted, []⟩)
      28423216 (honestCallGuarded21 (withCoins50 s0 pc) store)) (fun _ => none) u
      (sharedContext (S57 s0 store) h) i = some a := fi
  have fj' : firstTouches30 (S57 s0 store) (observationTree29 (enc57 s0 store) publish (publish ⟨store, .exhausted, []⟩)
      28423216 (honestCallGuarded21 (withCoins50 s0 pc) store)) (fun _ => none) u
      (sharedContext (S57 s0 store) h) j = some b := fj
  rw [fi'] at gi1
  rw [fj'] at gj1
  cases oi with
  | none => simp at gi1
  | some bi =>
    cases oj with
    | none => simp at gj1
    | some bj =>
      have hbi : bi ∈ sourceAddresses35 (withCoins50 s0 pc) store := hoi bi rfl
      have hbj : bj ∈ sourceAddresses35 (withCoins50 s0 pc) store := hoj bj rfl
      have ea : a = enc57 s0 store bi := Option.some.inj gi1
      have eb : b = enc57 s0 store bj := Option.some.inj gj1
      have hne : bi ≠ bj := by
        intro hh; apply hab; rw [ea, eb, hh]
      have hne2 : enc38 (withCoins50 s0 pc) store bi ≠ enc38 (withCoins50 s0 pc) store bj :=
        fun hh => hne (inj2_58 s0 store pc bi hbi bj hbj hh)
      have vi1 : (enc57 s0 store bi).val = bi := enc57_val s0 store bi (sourceAddresses_sub57 s0 store pc hbi)
      have vj1 : (enc57 s0 store bj).val = bj := enc57_val s0 store bj (sourceAddresses_sub57 s0 store pc hbj)
      have vi2 : (ComposeP.recode (sourceAddresses35 (withCoins50 s0 pc) store)
          (sourceAnchor35 (withCoins50 s0 pc) store) bi).val = bi := recode_val57 _ _ bi hbi
      have vj2 : (ComposeP.recode (sourceAddresses35 (withCoins50 s0 pc) store)
          (sourceAnchor35 (withCoins50 s0 pc) store) bj).val = bj := recode_val57 _ _ bj hbj
      unfold wholeClassifier35 gameTree57 at hki hkj
      rw [fi'] at hki
      rw [fj'] at hkj
      simp only [Option.bind_some, ea, vi1] at hki
      simp only [Option.bind_some, eb, vj1] at hkj
      have g2i : firstTouches30 (sourceShared35 (withCoins50 s0 pc) store)
          (observationTree29 (enc38 (withCoins50 s0 pc) store) id (cut38 store) 28423216
            (honestCallGuarded21 (withCoins50 s0 pc) store)) (fun _ => none) u (fun _ => h (anchor57 s0 store)) i =
          some (enc38 (withCoins50 s0 pc) store bi) := by simpa using gi2
      have g2j : firstTouches30 (sourceShared35 (withCoins50 s0 pc) store)
          (observationTree29 (enc38 (withCoins50 s0 pc) store) id (cut38 store) 28423216
            (honestCallGuarded21 (withCoins50 s0 pc) store)) (fun _ => none) u (fun _ => h (anchor57 s0 store)) j =
          some (enc38 (withCoins50 s0 pc) store bj) := by simpa using gj2
      unfold sourceBad35
      refine ⟨i, j, enc38 (withCoins50 s0 pc) store bi, enc38 (withCoins50 s0 pc) store bj, ki, kj, hij, hne2,
        g2i, g2j, ?_, ?_, huv⟩
      · unfold wholeClassifier35
        simp only [enc38] at g2i
        rw [g2i]
        simp only [Option.bind_some, vi2]
        exact hki
      · unfold wholeClassifier35
        simp only [enc38] at g2j
        rw [g2j]
        simp only [Option.bind_some, vj2]
        exact hkj

/-- THE POINTWISE LAW: for every tape the killed game output is `Phi38` of the lane's position run. -/
theorem game_kill_eq58 {Pi0 : Type} (publish0 : PVSim.Causal.Publication → Pi0) (pc : (↥(AD57 s0 store) → State) × PC50)
    (u : Fin 28423216 → State) :
    kill30 (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0))
        (pc.1, pc.2, u) ∨
      AnswerCollision30 (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0) pc.2)
        (sharedContext (S57 s0 store) pc.1)
        (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
          (gameTree57 s0 store (sourceOutput31 publish0) pc.2) (sharedContext (S57 s0 store) pc.1)) u)
      (fun u => (fresh (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0) pc.2) (fun _ => none) u
        (sharedContext (S57 s0 store) pc.1)).output) u =
    Phi38 (withCoins50 s0 pc.2) store publish0
      (posRun38 (sourceShared35 (withCoins50 s0 pc.2) store) (enc38 (withCoins50 s0 pc.2) store)
        (fun _ => pc.1 (anchor57 s0 store)) 28423216 (guarded33 (withCoins50 s0 pc.2) store) (fun _ => none) u) := by
  obtain ⟨r, hr⟩ := pos_total38 (s := withCoins50 s0 pc.2) (store := store)
    (sigma := fun _ => pc.1 (anchor57 s0 store)) u
  rw [hr]
  have hna : ¬ PrivacyGame.Chain.Alias (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0)) (pc.1, pc.2, u) :=
    off_Alias29 (S57 s0 store) (enc57 s0 store) (sourceOutput31 publish0)
      (sourceOutput31 publish0 ⟨store, .exhausted, []⟩) 28423216
      (fun c => honestCallGuarded21 (withCoins50 s0 c) store) (pc.1, pc.2, u)
  have hc := coll_events38 (sourceShared35 (withCoins50 s0 pc.2) store) (fun _ => pc.1 (anchor57 s0 store))
    (enc38 (withCoins50 s0 pc.2) store) id (cut38 store) (kfn38 (withCoins50 s0 pc.2) store)
    28423216 (guarded33 (withCoins50 s0 pc.2) store) u r hr
  rw [erase_honest38] at hc
  have hbad : sourceBad35 (withCoins50 s0 pc.2) store (cut38 store) u (fun _ => pc.1 (anchor57 s0 store)) ↔
      CollEv38 (kfn38 (withCoins50 s0 pc.2) store) r.evs := by
    unfold sourceBad35
    simp only [enc38] at hc
    exact hc
  have hcp := tapeEval_posRun_couple58 (S57 s0 store) (sourceShared35 (withCoins50 s0 pc.2) store)
    (enc57 s0 store) (enc38 (withCoins50 s0 pc.2) store) (sourceAddresses35 (withCoins50 s0 pc.2) store)
    s0.publicInput.pubBytes (sourceOutput31 publish0) (sourceOutput31 publish0 ⟨store, .exhausted, []⟩)
    (inj1_58 s0 store pc.2) (inj2_58 s0 store pc.2) (mem1_58 s0 store pc.2) (mem2_58 s0 store pc.2)
    (sharedContext (S57 s0 store) pc.1) (fun _ => pc.1 (anchor57 s0 store)) (sig_58 s0 store pc.2 pc.1)
    28423216 (guarded33 (withCoins50 s0 pc.2) store) (fun _ => none) (fun _ => none) u r
    (by rw [erase_honest38]; exact source_cover35 (withCoins50 s0 pc.2) store) (fun _ _ => rfl) hr
  have f1 : fresh (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0) pc.2) (fun _ => none) u
      (sharedContext (S57 s0 store) pc.1) =
      tapeEval29 (S57 s0 store) (enc57 s0 store) (sourceOutput31 publish0)
        (sourceOutput31 publish0 ⟨store, .exhausted, []⟩) 28423216
        (honestCallGuarded21 (withCoins50 s0 pc.2) store) (fun _ => none) u (sharedContext (S57 s0 store) pc.1) :=
    toTree_fresh29 _ _ _ _ _ _ _ _ _
  simp only [kill30, Phi38]
  rw [f1, ← erase_honest38 (withCoins50 s0 pc.2) store, hcp.1]
  by_cases hk : CollEv38 (kfn38 (withCoins50 s0 pc.2) store) r.evs
  · have hb : AnswerCollision30 (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0) pc.2)
        (sharedContext (S57 s0 store) pc.1)
        (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
          (gameTree57 s0 store (sourceOutput31 publish0) pc.2) (sharedContext (S57 s0 store) pc.1)) u :=
      game_collision_lane58 s0 store (sourceOutput31 publish0) pc.2 pc.1 u (hbad.mpr hk)
    simp [hk, hb]
  · have hb : ¬ AnswerCollision30 (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0) pc.2)
        (sharedContext (S57 s0 store) pc.1)
        (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
          (gameTree57 s0 store (sourceOutput31 publish0) pc.2) (sharedContext (S57 s0 store) pc.1)) u :=
      fun hh => hk (hbad.mp (lane_collision_game58 s0 store (sourceOutput31 publish0) pc.2 pc.1 u hh))
    simp [hk, hb, hna]

end Collision

section Law
variable {C0 D0 Pi0 : Type} (s0 : CallInputs21 C0 D0) (store : Store)
  (publish0 : PVSim.Causal.Publication → Pi0)

attribute [local irreducible] average role_split33 guarded33

/-- The common type of the lane's independent attempt slices across the coins. -/
abbrev Y58 := Σ pc : PC50, (Fin CallLawPivot.K → Slice38 (withCoins50 s0 pc) store)

def v58 (pc : (↥(AD57 s0 store) → State) × PC50) : Y58 s0 store → ℚ :=
  fun y => if y.1 = pc.2 then 1 / (Fintype.card (Fin CallLawPivot.K → Slice38 (withCoins50 s0 y.1) store) : ℚ) else 0

def gm58 (pc : (↥(AD57 s0 store) → State) × PC50) : Y58 s0 store → Observation31 Pi0 := fun y =>
  modelOutput31 (call31 (attemptF38 (withCoins50 s0 y.1) store (fun _ => pc.1 (anchor57 s0 store)) publish0 ())
    retry31 CallLawPivot.K 0 y.2)

def badI58 (pc : (↥(AD57 s0 store) → State) × PC50) : Y58 s0 store → Prop := fun y =>
  BadT38 (withCoins50 s0 y.1) store (fun _ => pc.1 (anchor57 s0 store)) y.2

theorem mass_v58 (pc : (↥(AD57 s0 store) → State) × PC50) (e : Y58 s0 store → Prop) :
    mass (v58 s0 store pc) e =
      average (fun t : Fin CallLawPivot.K → Slice38 (withCoins50 s0 pc.2) store => if e ⟨pc.2, t⟩ then (1 : ℚ) else 0) := by
  unfold mass average
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single pc.2]
  · simp only [v58, if_true, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : e ⟨pc.2, t⟩ <;> simp [h, div_eq_mul_inv]
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro t _
    simp [v58, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem law58 (guard : sourcePublicCheck s0.publicInput = true) (hvar : s0.variant = 2)
    (c2width : ∀ (pc : PC50) (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 (withCoins50 s0 pc)).encodeC2 r hs i).length = 128)
    (pc : (↥(AD57 s0 store) → State) × PC50) :
    SameLaw (uniform : (Fin 28423216 → State) → ℚ)
      (kill30 (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0))
          (pc.1, pc.2, u) ∨
        AnswerCollision30 (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0) pc.2)
          (sharedContext (S57 s0 store) pc.1)
          (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
            (gameTree57 s0 store (sourceOutput31 publish0) pc.2) (sharedContext (S57 s0 store) pc.1)) u)
        (fun u => (fresh (S57 s0 store) (gameTree57 s0 store (sourceOutput31 publish0) pc.2) (fun _ => none) u
          (sharedContext (S57 s0 store) pc.1)).output))
      (v58 s0 store pc)
      (fun y => if badI58 s0 store pc y then none else some (gm58 s0 store publish0 pc y)) := by
  intro z
  have guard' : sourcePublicCheck (withCoins50 s0 pc.2).publicInput = true := guard
  have precheck : publicPrecheck21 (withCoins50 s0 pc.2) = true := by
    simp only [publicPrecheck21, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hvar, guard⟩
  rw [mass_v58, mass_uniform_average]
  have hf := factor_core38 (withCoins50 s0 pc.2) store (fun _ => pc.1 (anchor57 s0 store)) publish0 guard' precheck
    (c2width pc.2) z
  refine Eq.trans ?_ (hf.trans ?_)
  · congr 1
    funext u
    simp only [game_kill_eq58 s0 store publish0 pc u]
    try congr
  · apply congrArg average
    funext t
    simp only [badI58, gm58]
    try congr

end Law

end PTOP.AspisPrivacyCertificate58cP

#print axioms PTOP.AspisPrivacyCertificate58cP.lane_collision_game58
#print axioms PTOP.AspisPrivacyCertificate58cP.game_kill_eq58
#print axioms PTOP.AspisPrivacyCertificate58cP.mass_v58
#print axioms PTOP.AspisPrivacyCertificate58cP.law58
