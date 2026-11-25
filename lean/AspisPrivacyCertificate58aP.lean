import AspisPrivacyCertificate57fP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate58a.lean (sha256 e1af50b63c3bf11f): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 11, part a (suffix 58): the role run of an ARBITRARY position tape, first-touch coupling between
carriers, and the `Glob38` witness of a collision-free game tape.

(1) pos_role58: for a linear program every position-tape run is a role-tape run (the role tape is the labelled
    recoding of the position tape: the answer of the unique ask of each occurrence).  Uses only `Linear33`.
(2) firstTouches_couple58 / lane_collision_game58: a collision of the lane's per-call tree gives a collision of the
    game's tree (two encodings injective on the program's address set; same shared answer).
(3) glob_of_tape58 (lane carrier) and glob_of_game_tape58 (game carrier): from a position tape `u` that is
    collision-free for the lane's classifier (equivalently for the game's, `game_collision_lane58`), a role tape `rho`
    and a `Glob38`, with the run of `rho` equal to the position run of `u`, and the lane's hash of the replay tape
    equal to the lane's hash of `u`.
Properties of `u` used: ONLY that no whole-kind answer collision occurs (`sourceBad35` false); no other property. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate58aP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57bP PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57dP ComposeArithmetic25P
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

section PosRole
variable {Addr O : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr) (sigma : ↥S → State)

/-- A position-tape run of a linear program is a role-tape run: the role tape answers each occurrence with the
position-tape value at the (unique) position where it is asked. -/
theorem pos_role58 : ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State) (u : Fin n → State) (r : Res38 Addr O),
    Linear33 p → posRun38 S ad sigma n p c u = some r →
    ∃ rho : Occurrence33 → State, run38 S ad (fun _ ra => rho ra) sigma n i p c = some r := by
  intro n
  induction n with
  | zero =>
    intro i p c u r _ h
    cases p with
    | done o =>
      simp only [posRun38, Option.some.injEq] at h
      subst h
      exact ⟨fun _ => zero, run_done38 _ _ _ _ _ _ _ _⟩
    | ask ra k => simp [posRun38] at h
  | succ n ih =>
    intro i p c u r lin h
    cases p with
    | done o =>
      simp only [posRun38, Option.some.injEq] at h
      subst h
      exact ⟨fun _ => zero, run_done38 _ _ _ _ _ _ _ _⟩
    | ask ra k =>
      obtain ⟨r', hr', rfl⟩ := pos_ask_some38 S ad sigma h
      obtain ⟨rho', hrho'⟩ := ih (i+1) _ _ _ r' (lin _).2 hr'
      refine ⟨@Function.update Occurrence33 (fun _ => State) (Classical.decEq _) rho' ra.1 (u 0), ?_⟩
      have hb : bAt38 S ad (fun _ o => (@Function.update Occurrence33 (fun _ => State) (Classical.decEq _) rho' ra.1 (u 0)) o) sigma i c ra =
          read33 S c sigma (ad ra.2) (u 0) := by
        simp [bAt38]
      have e : run38 S ad (fun _ o => (@Function.update Occurrence33 (fun _ => State) (Classical.decEq _) rho' ra.1 (u 0)) o) sigma n (i+1)
          (k (read33 S c sigma (ad ra.2) (u 0)))
          (Function.update c (ad ra.2) (some (read33 S c sigma (ad ra.2) (u 0)))) =
          run38 S ad (fun _ o => rho' o) sigma n (i+1)
          (k (read33 S c sigma (ad ra.2) (u 0)))
          (Function.update c (ad ra.2) (some (read33 S c sigma (ad ra.2) (u 0)))) :=
        run_update_unused38 S ad id sigma ra.1 (u 0) n (i+1) _ _ rho' (lin _).1
      rw [run_ask38]
      simp only [cAt38, evAt38, hb]
      rw [e, hrho']
      rfl

end PosRole

section Couple
variable {O Z1 Z2 : Type}

/-- First-touch coupling between two carriers: with encodings injective on the address set `D`, the same shared
statement address and the same shared answer, the first touches of the two observation trees at every position are
the encodings of the same byte address of `D` (or both absent). -/
theorem firstTouches_couple58 {A1 A2 : Type} [Fintype A1] [Fintype A2]
    (S1 : Finset A1) (S2 : Finset A2) (e1 : Bytes → A1) (e2 : Bytes → A2) (D : Finset Bytes) (pub : Bytes)
    (o1 : O → Z1) (cut1 : Z1) (o2 : O → Z2) (cut2 : Z2)
    (inj1 : ∀ b ∈ D, ∀ b' ∈ D, e1 b = e1 b' → b = b')
    (inj2 : ∀ b ∈ D, ∀ b' ∈ D, e2 b = e2 b' → b = b')
    (mem1 : ∀ b ∈ D, (e1 b ∈ S1 ↔ b = pub)) (mem2 : ∀ b ∈ D, (e2 b ∈ S2 ↔ b = pub))
    (sigma1 : ↥S1 → State) (sigma2 : ↥S2 → State)
    (sig : ∀ b ∈ D, ∀ (h1 : e1 b ∈ S1) (h2 : e2 b ∈ S2), sigma1 ⟨e1 b, h1⟩ = sigma2 ⟨e2 b, h2⟩) :
    ∀ (n : Nat) (p : Program Bytes State O) (c1 : Cache A1 State) (c2 : Cache A2 State) (u : Fin n → State),
      ComposeP.addresses n p ⊆ D → (∀ b ∈ D, c1 (e1 b) = c2 (e2 b)) →
      ∀ i : Fin n, ∃ o : Option Bytes, (∀ b, o = some b → b ∈ D) ∧
        firstTouches30 S1 (observationTree29 e1 o1 cut1 n p) c1 u sigma1 i = o.map e1 ∧
        firstTouches30 S2 (observationTree29 e2 o2 cut2 n p) c2 u sigma2 i = o.map e2 := by
  intro n
  induction n with
  | zero => intro p c1 c2 u hD hR i; exact Fin.elim0 i
  | succ n ih =>
    intro p c1 c2 u hD hR i
    cases p with
    | done o =>
      have e0 : ComposeP.addresses n (Program.done o : Program Bytes State O) ⊆ D := by
        cases n <;> simp [ComposeP.addresses]
      have st1 : firstTouches30 S1 (observationTree29 e1 o1 cut1 (n+1) (.done o)) c1 u sigma1 =
          Fin.cons none (firstTouches30 S1 (observationTree29 e1 o1 cut1 n (.done o)) c1 (Fin.tail u) sigma1) := rfl
      have st2 : firstTouches30 S2 (observationTree29 e2 o2 cut2 (n+1) (.done o)) c2 u sigma2 =
          Fin.cons none (firstTouches30 S2 (observationTree29 e2 o2 cut2 n (.done o)) c2 (Fin.tail u) sigma2) := rfl
      rw [st1, st2]
      cases i using Fin.cases with
      | zero => exact ⟨none, by simp, by simp, by simp⟩
      | succ j =>
        obtain ⟨o', ho', h1, h2⟩ := ih (.done o) c1 c2 (Fin.tail u) e0 hR j
        exact ⟨o', ho', by simpa using h1, by simpa using h2⟩
    | ask a k =>
      have haD : a ∈ D := hD (by simp [ComposeP.addresses])
      have hk : ∀ x, ComposeP.addresses n (k x) ⊆ D := fun x y hy =>
        hD (by simp only [ComposeP.addresses, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
               exact Or.inr ⟨x, hy⟩)
      let x1 : State := if h : e1 a ∈ S1 then sigma1 ⟨e1 a, h⟩ else (c1 (e1 a)).getD (u 0)
      let x2 : State := if h : e2 a ∈ S2 then sigma2 ⟨e2 a, h⟩ else (c2 (e2 a)).getD (u 0)
      have hx : x1 = x2 := by
        by_cases hp : a = pub
        · have h1 : e1 a ∈ S1 := (mem1 a haD).2 hp
          have h2 : e2 a ∈ S2 := (mem2 a haD).2 hp
          simp only [x1, x2, dif_pos h1, dif_pos h2]
          exact sig a haD h1 h2
        · have h1 : e1 a ∉ S1 := fun h => hp ((mem1 a haD).1 h)
          have h2 : e2 a ∉ S2 := fun h => hp ((mem2 a haD).1 h)
          simp only [x1, x2, dif_neg h1, dif_neg h2, hR a haD]
      have flag : (e1 a ∉ S1 ∧ c1 (e1 a) = none) ↔ (e2 a ∉ S2 ∧ c2 (e2 a) = none) := by
        rw [hR a haD]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (by rwa [mem1 a haD, ← mem2 a haD]), h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (by rwa [mem2 a haD, ← mem1 a haD]), h2⟩
      have hR' : ∀ b ∈ D, (Function.update c1 (e1 a) (some x1)) (e1 b) =
          (Function.update c2 (e2 a) (some x1)) (e2 b) := by
        intro b' hb'
        by_cases hba : b' = a
        · subst hba; simp
        · have n1 : e1 b' ≠ e1 a := fun h => hba (inj1 b' hb' a haD h)
          have n2 : e2 b' ≠ e2 a := fun h => hba (inj2 b' hb' a haD h)
          simp [Function.update_of_ne n1, Function.update_of_ne n2, hR b' hb']
      have st1 : firstTouches30 S1 (observationTree29 e1 o1 cut1 (n+1) (.ask a k)) c1 u sigma1 =
          Fin.cons (if e1 a ∉ S1 ∧ c1 (e1 a) = none then some (e1 a) else none)
            (firstTouches30 S1 (observationTree29 e1 o1 cut1 n (k x1)) (Function.update c1 (e1 a) (some x1))
              (Fin.tail u) sigma1) := rfl
      have st2 : firstTouches30 S2 (observationTree29 e2 o2 cut2 (n+1) (.ask a k)) c2 u sigma2 =
          Fin.cons (if e2 a ∉ S2 ∧ c2 (e2 a) = none then some (e2 a) else none)
            (firstTouches30 S2 (observationTree29 e2 o2 cut2 n (k x2)) (Function.update c2 (e2 a) (some x2))
              (Fin.tail u) sigma2) := rfl
      rw [st1, st2, ← hx]
      cases i using Fin.cases with
      | zero =>
        by_cases hf : e1 a ∉ S1 ∧ c1 (e1 a) = none
        · have hf2 := flag.mp hf
          exact ⟨some a, by intro b hb; cases hb; exact haD, by simp [hf], by simp [hf2]⟩
        · have hf2 : ¬ (e2 a ∉ S2 ∧ c2 (e2 a) = none) := fun h => hf (flag.mpr h)
          exact ⟨none, by simp, by simp [hf], by simp [hf2]⟩
      | succ j =>
        obtain ⟨o', ho', h1, h2⟩ := ih (k x1) (Function.update c1 (e1 a) (some x1))
          (Function.update c2 (e2 a) (some x1)) (Fin.tail u) (hk x1) hR' j
        exact ⟨o', ho', by simpa using h1, by simpa using h2⟩

end Couple

section Lane
variable {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State)

/-- The `Glob38` witness of a collision-free position tape of the lane's own carrier. -/
theorem glob_of_tape58
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (u : Fin 28427056 → State) (hcf : ¬ sourceBad35 s store (cut38 store) u sigma) :
    ∃ (rho : Occurrence33 → State) (G : Glob38 s store sigma rho),
      posRun38 (sourceShared35 s store) (enc38 s store) sigma 28427056 (guarded33 s store) (fun _ => none) u =
        some G.g ∧
      sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma = sourceHash35 s store (cut38 store) u sigma := by
  obtain ⟨r, hr⟩ := pos_total38 (s := s) (store := store) (sigma := sigma) u
  obtain ⟨rho, hrho⟩ := pos_role58 (sourceShared35 s store) (enc38 s store) sigma 28427056 0
    (guarded33 s store) (fun _ => none) u r (guarded_range33 s store).2 hr
  have hc := coll_events38 (sourceShared35 s store) sigma (enc38 s store) id (cut38 store) (kfn38 s store)
    28427056 (guarded33 s store) u r hr
  rw [erase_honest38] at hc
  have safe : ¬ CollEv38 (kfn38 s store) r.evs := by
    intro hcoll
    apply hcf
    unfold sourceBad35
    simp only [enc38] at hc
    exact hc.mpr hcoll
  refine ⟨rho, ⟨r, hrho, guard, precheck, c2width, safe⟩, hr, ?_⟩
  have e1 := hash_cache38 s store sigma u r hr
  have e2 := hash_cache38 s store sigma (replay38 s store r) r
    (replay_pos38 s store sigma (fun _ ra => rho ra) r hrho)
  funext b
  rw [e1 b, e2 b]

end Lane

end PTOP.AspisPrivacyCertificate58aP

#print axioms PTOP.AspisPrivacyCertificate58aP.pos_role58
#print axioms PTOP.AspisPrivacyCertificate58aP.firstTouches_couple58
#print axioms PTOP.AspisPrivacyCertificate58aP.glob_of_tape58
