import AspisPrivacyCertificate58cP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate58d.lean (sha256 1f444fb6e300d92a): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 11, part d (suffix 58): `logRead` for the Round147 instantiation.

The simulator `sim58 s0 store` is `Round147.run` of the real program: shared set `{pubBytes}`, shared table `x`, tape
`tapeOf58 v` read off the joint coordinate vector `v`, program `toCode16 id (honestCallGuarded21 (withCoins50 s0 coins) store)`
(every ask in MEMO mode, addresses literally the bytes).  This is the simulator run on the call (observation `CallResult21`);
the replay extension only adds asks AFTER this run and does not change its log.

THEOREMS.
 * run_posRun58: Round146.run (false, no prefix table) of `toCode16 id (erase33 p)` equals the (address, answer) log of the
   lane's position run (any carrier injective on the program's address set).  No collision hypothesis.
 * labelled_pos58: for EVERY tape the labelled evaluation of the guarded call under the lane's first-touch hash is the
   position run's event log (no collision hypothesis: the hash agrees with every event).
 * logRead58: every non-statement address in the fresh cache of the simulator run is the address of a read of the labelled
   log at the coins and tape of `v`, with the shared answer `x pubBytes`.  ADDED premises: none beyond the sources' own
   (`logRead` was a premise of wholeCallCover57; it is proved here for THIS simulator).
 * wholeCallCover58: wholeCallCover57 with `logRead` discharged. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate58dP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57bP PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57dP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate58aP PTOP.AspisPrivacyCertificate58bP PTOP.AspisPrivacyCertificate58cP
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

/-- Every ask in MEMO mode, addresses literally the bytes (the definition of `toCode16`, restated: that file is not in
this import closure). -/
def toCode58 {O : Type} : Program Bytes State O → AspisRR.Round146.Code Bytes State O
  | .done o => .done o
  | .ask a k => .ask .memo a (fun b => toCode58 (k b))

section RunPos
variable {A O : Type} [Fintype A]

/-- Round146's direct memo semantics against the lane's position run. -/
theorem run_posRun58 (S2 : Finset A) (e2 : Bytes → A) (D : Finset Bytes) (pub : Bytes) (H : Bytes → State)
    (inj2 : ∀ b ∈ D, ∀ b' ∈ D, e2 b = e2 b' → b = b')
    (mem2 : ∀ b ∈ D, (e2 b ∈ S2 ↔ b = pub)) (sigma2 : ↥S2 → State)
    (hs : ∀ b ∈ D, ∀ (h2 : e2 b ∈ S2), sigma2 ⟨e2 b, h2⟩ = H b) (U : Nat → State) :
    ∀ (n j : Nat) (p : Code33 O) (own : AspisV8PairedCommitment.Table Bytes State) (c : Cache A State)
      (r : Res38 A O),
      ComposeP.addresses n (erase33 p) ⊆ D → (∀ b ∈ D, own b = c (e2 b)) →
      (own pub = none ∨ own pub = some (H pub)) →
      posRun38 S2 e2 sigma2 n p c (fun t : Fin n => U (j + t.val)) = some r →
      AspisRR.Round146.run false (fun b => b = pub) H (fun _ => none) U
        (toCode58 (erase33 p)) own j =
        (r.evs.map (fun e => (e.ra.2, e.val)), some r.out) := by
  intro n
  induction n with
  | zero =>
    intro j p own c r hD hR hp h
    cases p with
    | done o =>
      simp only [posRun38, Option.some.injEq] at h
      subst h
      simp [toCode58, erase33, AspisRR.Round146.run]
    | ask ra k => simp [posRun38] at h
  | succ n ih =>
    intro j p own c r hD hR hp h
    cases p with
    | done o =>
      simp only [posRun38, Option.some.injEq] at h
      subst h
      simp [toCode58, erase33, AspisRR.Round146.run]
    | ask ra k =>
      obtain ⟨r', hr', rfl⟩ := pos_ask_some38 S2 e2 sigma2 h
      have haD : ra.2 ∈ D := hD (by simp [ComposeP.addresses, erase33])
      have hk : ∀ x, ComposeP.addresses n (erase33 (k x)) ⊆ D := fun x y hy =>
        hD (by simp only [ComposeP.addresses, erase33, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
               exact Or.inr ⟨x, hy⟩)
      have ht : Fin.tail (fun t : Fin (n+1) => U (j + t.val)) = (fun t : Fin n => U ((j+1) + t.val)) := by
        funext t; simp only [Fin.tail, Fin.val_succ]; congr 1; omega
      have h0 : (fun t : Fin (n+1) => U (j + t.val)) 0 = U j := by simp
      rw [ht] at hr'
      simp only [Fin.val_zero, Nat.add_zero] at hr'
      have hcacheR := hR ra.2 haD
      simp only [toCode58, erase33]
      simp only [AspisRR.Round146.run, Bool.false_eq_true, ↓reduceIte]
      cases hown : own ra.2 with
      | some x =>
        have hc : c (e2 ra.2) = some x := by rw [← hcacheR, hown]
        have hx : read33 S2 c sigma2 (e2 ra.2) (U j) = x := by
          unfold read33
          by_cases hpub : ra.2 = pub
          · have h2 : e2 ra.2 ∈ S2 := (mem2 ra.2 haD).2 hpub
            rw [dif_pos h2, hs ra.2 haD h2]
            subst hpub
            rcases hp with hp | hp
            · rw [hown] at hp; cases hp
            · rw [hown] at hp; exact (Option.some.inj hp).symm
          · have h2 : e2 ra.2 ∉ S2 := fun h => hpub ((mem2 ra.2 haD).1 h)
            rw [dif_neg h2, hc]; rfl
        rw [hx] at hr'
        have hupd : Function.update c (e2 ra.2) (some x) = c := by
          funext a'; by_cases ha : a' = e2 ra.2
          · subst ha; simp [hc]
          · simp [Function.update_of_ne ha]
        rw [hupd] at hr'
        have := ih (j+1) (k x) own c r' (hk x) hR hp hr'
        simp only [hown]
        rw [this]
        simp [cons38, hx, h0]
      | none =>
        have hc : c (e2 ra.2) = none := by rw [← hcacheR, hown]
        set x : State := if ra.2 = pub then H ra.2 else U j with hxdef
        have hx : read33 S2 c sigma2 (e2 ra.2) (U j) = x := by
          unfold read33
          by_cases hpub : ra.2 = pub
          · have h2 : e2 ra.2 ∈ S2 := (mem2 ra.2 haD).2 hpub
            rw [dif_pos h2, hs ra.2 haD h2, hxdef, if_pos hpub]
          · have h2 : e2 ra.2 ∉ S2 := fun h => hpub ((mem2 ra.2 haD).1 h)
            rw [dif_neg h2, hc, hxdef, if_neg hpub]; rfl
        rw [hx] at hr'
        have hR' : ∀ b ∈ D, (AspisV8PairedCommitment.put own ra.2 x) b =
            (Function.update c (e2 ra.2) (some x)) (e2 b) := by
          intro b hb
          by_cases hba : b = ra.2
          · subst hba; simp [AspisV8PairedCommitment.put]
          · have n2 : e2 b ≠ e2 ra.2 := fun h => hba (inj2 b hb ra.2 haD h)
            simp [AspisV8PairedCommitment.put, hba, Function.update_of_ne n2, hR b hb]
        have hp' : (AspisV8PairedCommitment.put own ra.2 x) pub = none ∨
            (AspisV8PairedCommitment.put own ra.2 x) pub = some (H pub) := by
          by_cases hpub : ra.2 = pub
          · right; subst hpub; simp [AspisV8PairedCommitment.put, hxdef]
          · rcases hp with hp | hp
            · left; simp [AspisV8PairedCommitment.put, Ne.symm hpub, hp]
            · right; simp [AspisV8PairedCommitment.put, Ne.symm hpub, hp]
        have := ih (j+1) (k x) (AspisV8PairedCommitment.put own ra.2 x) (Function.update c (e2 ra.2) (some x)) r'
          (hk x) hR' hp' hr'
        simp only [hown]
        rw [this]
        simp [cons38, hx, h0, hxdef]

end RunPos

section LogRead
variable {C0 D0 : Type} (s0 : CallInputs21 C0 D0) (store : Store)

/-- The tape of the simulator: the joint coordinates at the positions. -/
def tapeOf58 (v : J57 → State) : Nat → State := fun j => if h : j < 28427056 then v (Sum.inl ⟨j, h⟩) else zero

/-- The simulator run: `Round147.run` of the real program at the coins and tape of `v`, shared table `x`. -/
def sim58 (x : Bytes → State) (v : J57 → State) : List (Bytes × State) × Option CallResult21 :=
  AspisRR.Round147.run (fun b => b = s0.publicInput.pubBytes) x (tapeOf58 v)
    (toCode58 (honestCallGuarded21 (withCoins50 s0 (fun cn => v (Sum.inr cn))) store))

theorem cache_log58 (log : List (Bytes × State)) :
    ∀ (t : AspisV8PairedCommitment.Table Bytes State) (i : Bytes),
      (log.foldl (fun t r => AspisV8PairedCommitment.put t r.1 r.2) t) i ≠ none →
      t i ≠ none ∨ ∃ a, (i, a) ∈ log := by
  induction log with
  | nil => intro t i h; exact Or.inl h
  | cons r rest ih =>
    intro t i h
    simp only [List.foldl_cons] at h
    rcases ih _ i h with h1 | ⟨a, ha⟩
    · by_cases hi : i = r.1
      · exact Or.inr ⟨r.2, by subst hi; simp⟩
      · left; simpa [AspisV8PairedCommitment.put, hi] using h1
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha⟩

variable {s0 store}

theorem logRead58 (x : Bytes → State) (v : J57 → State) (i : Bytes) (hne : i ≠ s0.publicInput.pubBytes)
    (hc : AspisRR.Round139.freshCache (fun b => b = s0.publicInput.pubBytes) (sim58 s0 store x v).1 i ≠ none) :
    ∃ (sigma : ↥(sourceShared35 (withCoins50 s0 (fun cn => v (Sum.inr cn))) store) → State)
      (e : (Occurrence33 × Bytes) × State),
      e ∈ (eval (nativeLabelHash36s (sourceHash35 (withCoins50 s0 (fun cn => v (Sum.inr cn))) store
        ⟨store, .exhausted, []⟩ (fun t => v (Sum.inl t)) sigma))
        (guarded33 (withCoins50 s0 (fun cn => v (Sum.inr cn))) store)).1 ∧ e.1.2 = i := by
  let s := withCoins50 s0 (fun cn => v (Sum.inr cn))
  let sg : ↥(sourceShared35 s store) → State := fun _ => x s0.publicInput.pubBytes
  let U := tapeOf58 v
  have hu : (fun t : Fin 28427056 => v (Sum.inl t)) = fun t : Fin 28427056 => U (0 + t.val) := by
    funext t; simp [U, tapeOf58, t.isLt]
  obtain ⟨r, hr0⟩ := pos_total38 (s := s) (store := store) (sigma := sg) (fun t : Fin 28427056 => v (Sum.inl t))
  have hr1 : posRun38 (sourceShared35 s store) (enc38 s store) sg 28427056 (guarded33 s store) (fun _ => none)
      (fun t : Fin 28427056 => U (0 + t.val)) = some r := by rw [← hu]; exact hr0
  have hrun := (pos_run38 (sourceShared35 s store) (enc38 s store) sg U 28427056 0 (guarded33 s store)
    (fun _ => none))
  rw [hr1] at hrun
  -- the simulator's log is the event log
  have hsim := run_posRun58 (sourceShared35 s store) (enc38 s store) (sourceAddresses35 s store)
    s0.publicInput.pubBytes x (inj2_58 s0 store (fun cn => v (Sum.inr cn))) (mem2_58 s0 store (fun cn => v (Sum.inr cn)))
    sg (by intro b hb h2; have hb2 := (mem2_58 s0 store (fun cn => v (Sum.inr cn)) b hb).1 h2; simp only [sg]; rw [hb2]) U 28427056 0 (guarded33 s store) (fun _ => none) (fun _ => none) r
    (by rw [erase_honest38]; exact source_cover35 s store) (fun _ _ => rfl) (Or.inl rfl) hr1
  have hlog : (sim58 s0 store x v).1 = r.evs.map (fun e => (e.ra.2, e.val)) := by
    unfold sim58
    unfold AspisRR.Round147.run
    rw [AspisRR.Round146.direct_fresh]
    have := hsim
    rw [erase_honest38] at this
    rw [this]
  -- the freshCache entry is a log entry
  unfold AspisRR.Round139.freshCache at hc
  have hnsh : ¬ (i = s0.publicInput.pubBytes) := hne
  simp only [hnsh, if_false] at hc
  unfold AspisRR.Round139.cache at hc
  rcases cache_log58 _ (fun _ => none) i hc with h1 | ⟨a, ha⟩
  · exact absurd rfl h1
  · rw [hlog] at ha
    obtain ⟨e0, he0, he0eq⟩ := List.mem_map.mp ha
    have hi : e0.ra.2 = i := congrArg Prod.fst he0eq
    refine ⟨sg, (e0.ra, e0.val), ?_, hi⟩
    -- the labelled evaluation under the lane's first-touch hash
    have hhash : ∀ e ∈ r.evs, sourceHash35 s store ⟨store, .exhausted, []⟩ (fun t => v (Sum.inl t)) sg e.ra.2 = e.val := by
      intro e he
      refine (hash_cache38 s store sg (fun t : Fin 28427056 => v (Sum.inl t)) r hr0 e.ra.2).trans ?_
      have ev := cache_events38 (sourceShared35 s store) (enc38 s store) (fun t _ => U t) sg _ _ _ _ r
        (by intro a ha b hb; cases hb) hrun.symm e he
      have ad := evs_addr38 (sourceShared35 s store) (enc38 s store) (fun t _ => U t) sg _ _ _ _ r hrun.symm e he
      rw [← ad, ev]
      rfl
    have lab := eval_run38 (sourceShared35 s store) (enc38 s store) (fun t _ => U t) sg
      (sourceHash35 s store ⟨store, .exhausted, []⟩ (fun t => v (Sum.inl t)) sg) 28427056 0 (guarded33 s store)
      (fun _ => none) r hrun.symm hhash
    rw [lab]
    exact List.mem_map.mpr ⟨e0, he0, rfl⟩

/-- `wholeCallCover57` with `logRead` discharged, for the simulator `sim58`. -/
theorem wholeCallCover58 (guard : sourcePublicCheck s0.publicInput = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s0).encodeC2 r hs i).length = 128)
    (reads : CallResult21 → List (Bytes × State)) :
    WholeCallCover39 (fun b => b = s0.publicInput.pubBytes) reads (sim58 s0 store)
      (fun _ _ => (Finset.univ : Finset J57)) (fun j i => windows57 s0.publicInput.pubBytes.length j i) :=
  wholeCallCover57 s0 store guard c2width reads (sim58 s0 store)
    (fun x v i hne hc _ => logRead58 x v i hne hc)

end LogRead

end PTOP.AspisPrivacyCertificate58dP

#print axioms PTOP.AspisPrivacyCertificate58dP.run_posRun58
#print axioms PTOP.AspisPrivacyCertificate58dP.logRead58
#print axioms PTOP.AspisPrivacyCertificate58dP.wholeCallCover58
