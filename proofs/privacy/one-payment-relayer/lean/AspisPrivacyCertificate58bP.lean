import AspisPrivacyCertificate58aP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate58b.lean (sha256 7508a59c566e380d): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 11, part b (suffix 58): the game's collision-free tape gives the lane's `Glob38`.

For the real call (carrier `AD57`, coins `pc`, shared table `h`, tape `u`):
  * tapeEval_posRun_couple58: the game's fresh run (any observation) has output `observe r2.out` and cache equal to the
    cache of the lane's position run `r2` on every address of `D`;
  * game_collision_lane58: a collision of the lane's tree (`sourceBad35`) is a collision of the game's tree for the
    classifier `wholeClassifier35` of the game tree;
  * glob_of_game_tape58: if the game tape `u` is collision-free (for that classifier) then there are a role tape `rho` and
    a `Glob38` of the lane at the shared answer `h anchor`, whose global run IS the position run of `u`; the lane's hash of
    the replay tape equals the lane's hash of `u`; the game's output is `publish G.g.out`; the game's cache is the run's
    cache on every address of the lane's address set.
Properties of `u` used: ONLY the absence of a whole-kind answer collision for the game tree's classifier.  Premises of the
call: the public check, the C2 width (both already premises of privacy_final57) and `hvar : s0.variant = 2` (ADDED: the
`publicPrecheck21` field of Glob38; `sourcePublicCheck` is the guard already in force). -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate58bP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57bP PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57dP PTOP.AspisPrivacyCertificate58aP ComposeArithmetic25P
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
set_option linter.deprecated false

section Couple
variable {O Z1 : Type}

/-- The game's fresh run against the lane's position run: output and cache. -/
theorem tapeEval_posRun_couple58 {A1 A2 : Type} [Fintype A1] [Fintype A2]
    (S1 : Finset A1) (S2 : Finset A2) (e1 : Bytes → A1) (e2 : Bytes → A2) (D : Finset Bytes) (pub : Bytes)
    (o1 : O → Z1) (cut1 : Z1)
    (inj1 : ∀ b ∈ D, ∀ b' ∈ D, e1 b = e1 b' → b = b')
    (inj2 : ∀ b ∈ D, ∀ b' ∈ D, e2 b = e2 b' → b = b')
    (mem1 : ∀ b ∈ D, (e1 b ∈ S1 ↔ b = pub)) (mem2 : ∀ b ∈ D, (e2 b ∈ S2 ↔ b = pub))
    (sigma1 : ↥S1 → State) (sigma2 : ↥S2 → State)
    (sig : ∀ b ∈ D, ∀ (h1 : e1 b ∈ S1) (h2 : e2 b ∈ S2), sigma1 ⟨e1 b, h1⟩ = sigma2 ⟨e2 b, h2⟩) :
    ∀ (n : Nat) (p : Code33 O) (c1 : Cache A1 State) (c2 : Cache A2 State) (u : Fin n → State) (r2 : Res38 A2 O),
      ComposeP.addresses n (erase33 p) ⊆ D → (∀ b ∈ D, c1 (e1 b) = c2 (e2 b)) →
      posRun38 S2 e2 sigma2 n p c2 u = some r2 →
      (tapeEval29 S1 e1 o1 cut1 n (erase33 p) c1 u sigma1).output = o1 r2.out ∧
      ∀ b ∈ D, (tapeEval29 S1 e1 o1 cut1 n (erase33 p) c1 u sigma1).cache (e1 b) = r2.cache (e2 b) := by
  intro n
  induction n with
  | zero =>
    intro p c1 c2 u r2 hD hR h
    cases p with
    | done o =>
      simp only [posRun38, Option.some.injEq] at h
      subst h
      exact ⟨by simp [erase33, tapeEval29, ComposeP.tapeEval], fun b hb => by
        simpa [erase33, tapeEval29, ComposeP.tapeEval] using hR b hb⟩
    | ask ra k => simp [posRun38] at h
  | succ n ih =>
    intro p c1 c2 u r2 hD hR h
    cases p with
    | done o =>
      simp only [posRun38, Option.some.injEq] at h
      subst h
      have e0 : ComposeP.addresses n (erase33 (Program.done o : Code33 O)) ⊆ D := by
        cases n <;> simp [ComposeP.addresses, erase33]
      have := ih (.done o) c1 c2 (Fin.tail u) ⟨o, c2, []⟩ e0 hR (by simp only [posRun38])
      simpa [erase33, tapeEval29, ComposeP.tapeEval] using this
    | ask ra k =>
      obtain ⟨r2', hr2', rfl⟩ := pos_ask_some38 S2 e2 sigma2 h
      have haD : ra.2 ∈ D := hD (by simp [ComposeP.addresses, erase33])
      have hk : ∀ x, ComposeP.addresses n (erase33 (k x)) ⊆ D := fun x y hy =>
        hD (by simp only [ComposeP.addresses, erase33, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
               exact Or.inr ⟨x, hy⟩)
      let x1 : State := if h : e1 ra.2 ∈ S1 then sigma1 ⟨e1 ra.2, h⟩ else (c1 (e1 ra.2)).getD (u 0)
      have hx : x1 = read33 S2 c2 sigma2 (e2 ra.2) (u 0) := by
        unfold read33
        by_cases hp : ra.2 = pub
        · have h1 : e1 ra.2 ∈ S1 := (mem1 ra.2 haD).2 hp
          have h2 : e2 ra.2 ∈ S2 := (mem2 ra.2 haD).2 hp
          simp only [x1, dif_pos h1, dif_pos h2]
          exact sig ra.2 haD h1 h2
        · have h1 : e1 ra.2 ∉ S1 := fun h => hp ((mem1 ra.2 haD).1 h)
          have h2 : e2 ra.2 ∉ S2 := fun h => hp ((mem2 ra.2 haD).1 h)
          simp only [x1, dif_neg h1, dif_neg h2, hR ra.2 haD]
      have hout1 : (tapeEval29 S1 e1 o1 cut1 (n+1) (erase33 (Program.ask ra k : Code33 O)) c1 u sigma1).output =
          (tapeEval29 S1 e1 o1 cut1 n (erase33 (k x1)) (Function.update c1 (e1 ra.2) (some x1))
            (Fin.tail u) sigma1).output := rfl
      have hcache1 : (tapeEval29 S1 e1 o1 cut1 (n+1) (erase33 (Program.ask ra k : Code33 O)) c1 u sigma1).cache =
          (tapeEval29 S1 e1 o1 cut1 n (erase33 (k x1)) (Function.update c1 (e1 ra.2) (some x1))
            (Fin.tail u) sigma1).cache := rfl
      have hR' : ∀ b ∈ D, (Function.update c1 (e1 ra.2) (some x1)) (e1 b) =
          (Function.update c2 (e2 ra.2) (some x1)) (e2 b) := by
        intro b' hb'
        by_cases hba : b' = ra.2
        · subst hba; simp
        · have n1 : e1 b' ≠ e1 ra.2 := fun h => hba (inj1 b' hb' ra.2 haD h)
          have n2 : e2 b' ≠ e2 ra.2 := fun h => hba (inj2 b' hb' ra.2 haD h)
          simp [Function.update_of_ne n1, Function.update_of_ne n2, hR b' hb']
      rw [← hx] at hr2'
      have := ih (k x1) (Function.update c1 (e1 ra.2) (some x1)) (Function.update c2 (e2 ra.2) (some x1))
        (Fin.tail u) r2' (hk x1) hR' hr2'
      exact ⟨by rw [hout1]; exact this.1, fun b hb => by rw [hcache1]; exact this.2 b hb⟩

end Couple

section Game
variable {C0 D0 : Type} (s0 : CallInputs21 C0 D0) (store : Store)

theorem inj1_58 (pc : PC50) : ∀ b ∈ sourceAddresses35 (withCoins50 s0 pc) store,
    ∀ b' ∈ sourceAddresses35 (withCoins50 s0 pc) store, enc57 s0 store b = enc57 s0 store b' → b = b' := by
  intro b hb b' hb' he
  have := congrArg Subtype.val he
  rwa [enc57_val s0 store b (sourceAddresses_sub57 s0 store pc hb),
    enc57_val s0 store b' (sourceAddresses_sub57 s0 store pc hb')] at this

theorem inj2_58 (pc : PC50) : ∀ b ∈ sourceAddresses35 (withCoins50 s0 pc) store,
    ∀ b' ∈ sourceAddresses35 (withCoins50 s0 pc) store,
    enc38 (withCoins50 s0 pc) store b = enc38 (withCoins50 s0 pc) store b' → b = b' :=
  fun b hb b' hb' he => enc_inj38 (withCoins50 s0 pc) store b b' hb hb' he

theorem mem1_58 (pc : PC50) : ∀ b ∈ sourceAddresses35 (withCoins50 s0 pc) store,
    (enc57 s0 store b ∈ S57 s0 store ↔ b = s0.publicInput.pubBytes) :=
  fun b hb => enc57_mem_S s0 store b (sourceAddresses_sub57 s0 store pc hb)

theorem mem2_58 (pc : PC50) : ∀ b ∈ sourceAddresses35 (withCoins50 s0 pc) store,
    (enc38 (withCoins50 s0 pc) store b ∈ sourceShared35 (withCoins50 s0 pc) store ↔ b = s0.publicInput.pubBytes) := by
  intro b hb
  unfold sourceShared35 enc38
  rw [Finset.mem_singleton, Subtype.ext_iff, recode_val57 _ _ b hb]
  rfl

theorem sig_58 (pc : PC50) (h : ↥(AD57 s0 store) → State) :
    ∀ b ∈ sourceAddresses35 (withCoins50 s0 pc) store,
      ∀ (h1 : enc57 s0 store b ∈ S57 s0 store)
        (h2 : enc38 (withCoins50 s0 pc) store b ∈ sourceShared35 (withCoins50 s0 pc) store),
      sharedContext (S57 s0 store) h ⟨enc57 s0 store b, h1⟩ =
        (fun _ : ↥(sourceShared35 (withCoins50 s0 pc) store) => h (anchor57 s0 store)) ⟨enc38 (withCoins50 s0 pc) store b, h2⟩ := by
  intro b hb h1 h2
  have e1 : enc57 s0 store b = anchor57 s0 store := by
    unfold S57 at h1
    exact Finset.mem_singleton.mp h1
  show h (enc57 s0 store b) = h (anchor57 s0 store)
  rw [e1]

/-- A collision of the lane's tree is a collision of the game's tree (classifier `wholeClassifier35` of the game tree). -/
theorem game_collision_lane58 {Pi : Type} (publish : CallResult21 → Pi) (pc : PC50)
    (h : ↥(AD57 s0 store) → State) (u : Fin 28423216 → State)
    (hbad : sourceBad35 (withCoins50 s0 pc) store (cut38 store) u (fun _ => h (anchor57 s0 store))) :
    AnswerCollision30 (S57 s0 store) (gameTree57 s0 store publish pc) (sharedContext (S57 s0 store) h)
      (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
        (gameTree57 s0 store publish pc) (sharedContext (S57 s0 store) h)) u := by
  obtain ⟨i, j, a, b, ki, kj, hij, hab, fi, fj, hki, hkj, huv⟩ := hbad
  have cp := firstTouches_couple58 (S57 s0 store) (sourceShared35 (withCoins50 s0 pc) store)
    (enc57 s0 store) (enc38 (withCoins50 s0 pc) store) (sourceAddresses35 (withCoins50 s0 pc) store)
    s0.publicInput.pubBytes publish (publish ⟨store, .exhausted, []⟩) id (cut38 store)
    (inj1_58 s0 store pc) (inj2_58 s0 store pc) (mem1_58 s0 store pc) (mem2_58 s0 store pc)
    (sharedContext (S57 s0 store) h) (fun _ => h (anchor57 s0 store)) (sig_58 s0 store pc h)
    28423216 (honestCallGuarded21 (withCoins50 s0 pc) store) (fun _ => none) (fun _ => none) u
    (source_cover35 (withCoins50 s0 pc) store) (fun _ _ => rfl)
  obtain ⟨oi, hoi, gi1, gi2⟩ := cp i
  obtain ⟨oj, hoj, gj1, gj2⟩ := cp j
  have fi' : firstTouches30 (sourceShared35 (withCoins50 s0 pc) store)
      (observationTree29 (enc38 (withCoins50 s0 pc) store) id (cut38 store) 28423216
        (honestCallGuarded21 (withCoins50 s0 pc) store)) (fun _ => none) u (fun _ => h (anchor57 s0 store)) i = some a := fi
  have fj' : firstTouches30 (sourceShared35 (withCoins50 s0 pc) store)
      (observationTree29 (enc38 (withCoins50 s0 pc) store) id (cut38 store) 28423216
        (honestCallGuarded21 (withCoins50 s0 pc) store)) (fun _ => none) u (fun _ => h (anchor57 s0 store)) j = some b := fj
  rw [fi'] at gi2
  rw [fj'] at gj2
  cases oi with
  | none => simp at gi2
  | some bi =>
    cases oj with
    | none => simp at gj2
    | some bj =>
      have hbi : bi ∈ sourceAddresses35 (withCoins50 s0 pc) store := hoi bi rfl
      have hbj : bj ∈ sourceAddresses35 (withCoins50 s0 pc) store := hoj bj rfl
      have ea : a = enc38 (withCoins50 s0 pc) store bi := Option.some.inj gi2
      have eb : b = enc38 (withCoins50 s0 pc) store bj := Option.some.inj gj2
      have hne : bi ≠ bj := by
        intro hh; apply hab; rw [ea, eb, hh]
      have hne1 : enc57 s0 store bi ≠ enc57 s0 store bj := fun hh => hne (inj1_58 s0 store pc bi hbi bj hbj hh)
      have vi1 : (enc57 s0 store bi).val = bi := enc57_val s0 store bi (sourceAddresses_sub57 s0 store pc hbi)
      have vj1 : (enc57 s0 store bj).val = bj := enc57_val s0 store bj (sourceAddresses_sub57 s0 store pc hbj)
      have vi2 : (enc38 (withCoins50 s0 pc) store bi).val = bi := recode_val57 _ _ bi hbi
      have vj2 : (enc38 (withCoins50 s0 pc) store bj).val = bj := recode_val57 _ _ bj hbj
      unfold wholeClassifier35 at hki hkj
      rw [fi] at hki
      rw [fj] at hkj
      simp only [Option.bind_some, ea, vi2] at hki
      simp only [Option.bind_some, eb, vj2] at hkj
      refine ⟨i, j, enc57 s0 store bi, enc57 s0 store bj, ki, kj, hij, hne1, ?_, ?_, ?_, ?_, huv⟩
      · have : firstTouches30 (S57 s0 store) (observationTree29 (enc57 s0 store) publish (publish ⟨store, .exhausted, []⟩)
            28423216 (honestCallGuarded21 (withCoins50 s0 pc) store)) (fun _ => none) u
            (sharedContext (S57 s0 store) h) i = some (enc57 s0 store bi) := by simpa using gi1
        exact this
      · have : firstTouches30 (S57 s0 store) (observationTree29 (enc57 s0 store) publish (publish ⟨store, .exhausted, []⟩)
            28423216 (honestCallGuarded21 (withCoins50 s0 pc) store)) (fun _ => none) u
            (sharedContext (S57 s0 store) h) j = some (enc57 s0 store bj) := by simpa using gj1
        exact this
      · unfold wholeClassifier35 gameTree57
        have : firstTouches30 (S57 s0 store) (observationTree29 (enc57 s0 store) publish (publish ⟨store, .exhausted, []⟩)
            28423216 (honestCallGuarded21 (withCoins50 s0 pc) store)) (fun _ => none) u
            (sharedContext (S57 s0 store) h) i = some (enc57 s0 store bi) := by simpa using gi1
        rw [this]
        simp only [Option.bind_some, vi1]
        exact hki
      · unfold wholeClassifier35 gameTree57
        have : firstTouches30 (S57 s0 store) (observationTree29 (enc57 s0 store) publish (publish ⟨store, .exhausted, []⟩)
            28423216 (honestCallGuarded21 (withCoins50 s0 pc) store)) (fun _ => none) u
            (sharedContext (S57 s0 store) h) j = some (enc57 s0 store bj) := by simpa using gj1
        rw [this]
        simp only [Option.bind_some, vj1]
        exact hkj

/-- THE GLOB FROM AN ARBITRARY COLLISION-FREE GAME TAPE. -/
theorem glob_of_game_tape58 {Pi : Type} (publish : CallResult21 → Pi) (pc : PC50)
    (h : ↥(AD57 s0 store) → State) (u : Fin 28423216 → State)
    (guard : sourcePublicCheck s0.publicInput = true) (hvar : s0.variant = 2)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 (withCoins50 s0 pc)).encodeC2 r hs i).length = 128)
    (hcf : ¬ AnswerCollision30 (S57 s0 store) (gameTree57 s0 store publish pc) (sharedContext (S57 s0 store) h)
      (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
        (gameTree57 s0 store publish pc) (sharedContext (S57 s0 store) h)) u) :
    ∃ (rho : Occurrence33 → State)
      (G : Glob38 (withCoins50 s0 pc) store (fun _ => h (anchor57 s0 store)) rho),
      posRun38 (sourceShared35 (withCoins50 s0 pc) store) (enc38 (withCoins50 s0 pc) store)
        (fun _ => h (anchor57 s0 store)) 28423216 (guarded33 (withCoins50 s0 pc) store) (fun _ => none) u = some G.g ∧
      sourceHash35 (withCoins50 s0 pc) store (cut38 store) (replay38 (withCoins50 s0 pc) store G.g)
        (fun _ => h (anchor57 s0 store)) =
        sourceHash35 (withCoins50 s0 pc) store (cut38 store) u (fun _ => h (anchor57 s0 store)) ∧
      (fresh (S57 s0 store) (gameTree57 s0 store publish pc) (fun _ => none) u (sharedContext (S57 s0 store) h)).output =
        publish G.g.out ∧
      ∀ b ∈ sourceAddresses35 (withCoins50 s0 pc) store,
        (fresh (S57 s0 store) (gameTree57 s0 store publish pc) (fun _ => none) u
          (sharedContext (S57 s0 store) h)).cache (enc57 s0 store b) = G.g.cache (enc38 (withCoins50 s0 pc) store b) := by
  have guard' : sourcePublicCheck (withCoins50 s0 pc).publicInput = true := guard
  have precheck : publicPrecheck21 (withCoins50 s0 pc) = true := by
    simp only [publicPrecheck21, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hvar, guard⟩
  obtain ⟨rho, G, hG, hh⟩ := glob_of_tape58 (withCoins50 s0 pc) store (fun _ => h (anchor57 s0 store))
    guard' precheck c2width u (fun hb => hcf (game_collision_lane58 s0 store publish pc h u hb))
  refine ⟨rho, G, hG, hh, ?_⟩
  have cp := tapeEval_posRun_couple58 (S57 s0 store) (sourceShared35 (withCoins50 s0 pc) store)
    (enc57 s0 store) (enc38 (withCoins50 s0 pc) store) (sourceAddresses35 (withCoins50 s0 pc) store)
    s0.publicInput.pubBytes publish (publish ⟨store, .exhausted, []⟩)
    (inj1_58 s0 store pc) (inj2_58 s0 store pc) (mem1_58 s0 store pc) (mem2_58 s0 store pc)
    (sharedContext (S57 s0 store) h) (fun _ => h (anchor57 s0 store)) (sig_58 s0 store pc h)
    28423216 (guarded33 (withCoins50 s0 pc) store) (fun _ => none) (fun _ => none) u G.g
    (by rw [erase_honest38]; exact source_cover35 (withCoins50 s0 pc) store) (fun _ _ => rfl) hG
  have f1 : fresh (S57 s0 store) (gameTree57 s0 store publish pc) (fun _ => none) u (sharedContext (S57 s0 store) h) =
      tapeEval29 (S57 s0 store) (enc57 s0 store) publish (publish ⟨store, .exhausted, []⟩) 28423216
        (honestCallGuarded21 (withCoins50 s0 pc) store) (fun _ => none) u (sharedContext (S57 s0 store) h) :=
    toTree_fresh29 _ _ _ _ _ _ _ _ _
  rw [f1, ← erase_honest38 (withCoins50 s0 pc) store]
  exact ⟨cp.1, cp.2⟩

end Game

end PTOP.AspisPrivacyCertificate58bP

#print axioms PTOP.AspisPrivacyCertificate58bP.tapeEval_posRun_couple58
#print axioms PTOP.AspisPrivacyCertificate58bP.game_collision_lane58
#print axioms PTOP.AspisPrivacyCertificate58bP.glob_of_game_tape58
