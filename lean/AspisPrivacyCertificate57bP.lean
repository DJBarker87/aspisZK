import AspisPrivacyCertificate57aP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate57b.lean (sha256 72fa772162592679): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 10, part b (suffix 57): generic walk lemmas for the transfer from the game's fresh run to the log of the program. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate57bP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate57aP ComposeArithmetic25P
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



section Walk
variable {O : Type}

/-- Every address of the walk of a program under any oracle lies in the all-branch address set of the fuel. -/
theorem eval_reads_addresses57 (H : Hash) : ∀ (n : Nat) (p : Program Bytes State O),
    (eval H p).1.length ≤ n → ∀ q ∈ (eval H p).1, q.1 ∈ ComposeP.addresses n p := by
  intro n p
  induction p generalizing n with
  | done o => intro _ q hq; simp [eval] at hq
  | ask a k ih =>
    intro h q hq
    cases n with
    | zero => simp [eval] at h
    | succ n =>
      simp only [eval, List.length_cons, Nat.succ_le_succ_iff, List.mem_cons] at h hq
      simp only [ComposeP.addresses, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
      rcases hq with rfl | hq
      · exact Or.inl rfl
      · exact Or.inr ⟨H a, ih (H a) n h q hq⟩

/-- Two oracles that agree on the walk of the first give the same evaluation. -/
theorem eval_congr57 (H1 H2 : Hash) : ∀ (p : Program Bytes State O),
    (∀ q ∈ (eval H1 p).1, H1 q.1 = H2 q.1) → eval H1 p = eval H2 p := by
  intro p
  induction p with
  | done o => intro _; rfl
  | ask a k ih =>
    intro h
    have h1 : H1 a = H2 a := h (a, H1 a) (by simp [eval])
    have h2 := ih (H1 a) (fun q hq => h q (by simp [eval]; exact Or.inr hq))
    simp only [eval, ← h1, h2]

/-- The reads of the fresh/tape run are the encodings of reads of the walk under a consistent oracle. -/
theorem tapeEval_reads57 {A : Type} [Fintype A] (S : Finset A) (encode : Bytes → A) (cut : O) :
    ∀ (n : Nat) (p : Program Bytes State O) (c : Cache A State) (u : Fin n → State) (sigma : ↥S → State)
      (H : A → State), SharedCache25 S sigma c →
      (∀ a (ha : a ∈ S), H a = sigma ⟨a, ha⟩) →
      (∀ a b, (tapeEval29 S encode id cut n p c u sigma).cache a = some b → H a = b) →
      (eval (fun a => H (encode a)) p).1.length ≤ n →
      ∀ a ∈ (tapeEval29 S encode id cut n p c u sigma).reads,
        ∃ q ∈ (eval (fun a => H (encode a)) p).1, encode q.1 = a := by
  intro n
  induction n with
  | zero =>
    intro p c u sigma H hc shared agrees bound a ha
    cases p with
    | done o => simp [tapeEval29, ComposeP.tapeEval] at ha
    | ask a' k => simp [tapeEval29, ComposeP.tapeEval] at ha
  | succ n ih =>
    intro p c u sigma H hc shared agrees bound a ha
    cases p with
    | done o =>
      have := ih (.done o) c (Fin.tail u) sigma H hc shared agrees (by simp [eval]) a ha
      simpa [eval] using this
    | ask a' k =>
      let b : State := if h : encode a' ∈ S then sigma ⟨encode a', h⟩ else (c (encode a')).getD (u 0)
      let c' : Cache A State := Function.update c (encode a') (some b)
      have hb : ∀ h : encode a' ∈ S, b = sigma ⟨encode a', h⟩ := by intro h; simp [b, h]
      have compat : SharedCache25 S sigma c' := shared_cache_update25 S sigma c hc (encode a') b hb
      let r := tapeEval29 S encode id cut n (k b) c' (Fin.tail u) sigma
      have hcache : (tapeEval29 S encode id cut (n+1) (.ask a' k) c u sigma).cache = r.cache := rfl
      have hreads : (tapeEval29 S encode id cut (n+1) (.ask a' k) c u sigma).reads =
          if encode a' ∈ S then r.reads else insert (encode a') r.reads := rfl
      have hpres : r.cache (encode a') = some b := by
        have h0 := fresh_preserves25 S (observationTree29 encode id cut n (k b)) c' (Fin.tail u) sigma compat
          (by rw [toTree_fresh29]; exact never_alias29 S encode id cut n (k b) c' (Fin.tail u) sigma)
          (encode a') b (by simp [c'])
        rwa [toTree_fresh29] at h0
      have hab : H (encode a') = b := agrees (encode a') b (by rw [hcache]; exact hpres)
      have ev : (eval (fun a => H (encode a)) (.ask a' k)).1 =
          (a', H (encode a')) :: (eval (fun a => H (encode a)) (k b)).1 := by
        simp only [eval, hab]
      have bound' : (eval (fun a => H (encode a)) (k b)).1.length ≤ n := by
        rw [ev] at bound
        simpa using bound
      have ih' := ih (k b) c' (Fin.tail u) sigma H compat shared
        (fun a0 b0 h => agrees a0 b0 (by rw [hcache]; exact h)) bound'
      rw [hreads] at ha
      by_cases hS : encode a' ∈ S
      · rw [if_pos hS] at ha
        obtain ⟨q, hq, e⟩ := ih' a ha
        exact ⟨q, by rw [ev]; exact List.mem_cons_of_mem _ hq, e⟩
      · rw [if_neg hS] at ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact ⟨(a', H (encode a')), by rw [ev]; exact List.mem_cons_self, rfl⟩
        · obtain ⟨q, hq, e⟩ := ih' a ha'
          exact ⟨q, by rw [ev]; exact List.mem_cons_of_mem _ hq, e⟩

end Walk

section Couple
variable {O : Type}

/-- Carrier change: two encodings of the same program that are injective on the program's address set `D`, agree on
which addresses are shared, and agree on the shared answer, produce related caches. -/
theorem tapeEval_couple57 {A1 A2 : Type} [Fintype A1] [Fintype A2]
    (S1 : Finset A1) (S2 : Finset A2) (e1 : Bytes → A1) (e2 : Bytes → A2) (D : Finset Bytes) (pub : Bytes)
    (cut1 cut2 : O)
    (inj1 : ∀ b ∈ D, ∀ b' ∈ D, e1 b = e1 b' → b = b')
    (inj2 : ∀ b ∈ D, ∀ b' ∈ D, e2 b = e2 b' → b = b')
    (mem1 : ∀ b ∈ D, (e1 b ∈ S1 ↔ b = pub)) (mem2 : ∀ b ∈ D, (e2 b ∈ S2 ↔ b = pub))
    (sigma1 : ↥S1 → State) (sigma2 : ↥S2 → State)
    (sig : ∀ b ∈ D, ∀ (h1 : e1 b ∈ S1) (h2 : e2 b ∈ S2), sigma1 ⟨e1 b, h1⟩ = sigma2 ⟨e2 b, h2⟩) :
    ∀ (n : Nat) (p : Program Bytes State O) (c1 : Cache A1 State) (c2 : Cache A2 State) (u : Fin n → State),
      ComposeP.addresses n p ⊆ D → (∀ b ∈ D, c1 (e1 b) = c2 (e2 b)) →
      ∀ b ∈ D, (tapeEval29 S1 e1 id cut1 n p c1 u sigma1).cache (e1 b) =
        (tapeEval29 S2 e2 id cut2 n p c2 u sigma2).cache (e2 b) := by
  intro n
  induction n with
  | zero =>
    intro p c1 c2 u hD hR b hb
    cases p <;> simpa [tapeEval29, ComposeP.tapeEval] using hR b hb
  | succ n ih =>
    intro p c1 c2 u hD hR b hb
    cases p with
    | done o =>
      have e0 : ComposeP.addresses n (Program.done o : Program Bytes State O) ⊆ D := by
        cases n <;> simp [ComposeP.addresses]
      simpa [tapeEval29, ComposeP.tapeEval] using ih (.done o) c1 c2 (Fin.tail u) e0 hR b hb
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
      have step1 : (tapeEval29 S1 e1 id cut1 (n+1) (.ask a k) c1 u sigma1).cache =
          (tapeEval29 S1 e1 id cut1 n (k x1) (Function.update c1 (e1 a) (some x1)) (Fin.tail u) sigma1).cache := rfl
      have step2 : (tapeEval29 S2 e2 id cut2 (n+1) (.ask a k) c2 u sigma2).cache =
          (tapeEval29 S2 e2 id cut2 n (k x2) (Function.update c2 (e2 a) (some x2)) (Fin.tail u) sigma2).cache := rfl
      rw [step1, step2, ← hx]
      refine ih (k x1) _ _ (Fin.tail u) (hk x1) ?_ b hb
      intro b' hb'
      by_cases hba : b' = a
      · subst hba; simp
      · have n1 : e1 b' ≠ e1 a := fun h => hba (inj1 b' hb' a haD h)
        have n2 : e2 b' ≠ e2 a := fun h => hba (inj2 b' hb' a haD h)
        simp [Function.update_of_ne n1, Function.update_of_ne n2, hR b' hb']

end Couple

end PTOP.AspisPrivacyCertificate57bP

#print axioms PTOP.AspisPrivacyCertificate57bP.eval_reads_addresses57
#print axioms PTOP.AspisPrivacyCertificate57bP.eval_congr57
#print axioms PTOP.AspisPrivacyCertificate57bP.tapeEval_reads57
#print axioms PTOP.AspisPrivacyCertificate57bP.tapeEval_couple57
