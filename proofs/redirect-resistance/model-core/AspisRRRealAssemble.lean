import AspisRRRealCoupling
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-! Statement repairs D1-D3 of the generic redirect chain (RR-REAL-ASSEMBLE-RECORD.md),
generic over an arbitrary `ProgProvider`. This file does NOT import the KS bridge.

R1 (D1, `LookupDetermined`). The simulated-world extraction event now feeds the
extractor the COUPLED run's own table at the submission, read off the programmed
simulated journal (`cTbl J n`: the table of the coupled log emitted by the first
`n` marked journal entries, `coupled_log`). At every submission whose verifier
read no patched point, that table is EQUAL, as a list, to the coupled run's
table up to the same submission (`coupled_submission_exact`), so the soundness
premise applies with no transfer lemma (`vpfC_cfail`). The split, the witness
reduction (the explicit adversary recomputes `cTbl` from its own journal,
`winAnyC_reduction`) and the composition are re-proved for this table.

R2 (D2, one law for all campaigns). Everything is stated for ONE campaign `C` and
ONE law: `VisibleTransportFor`, `SimDeliveredAlignedFor`, and the soundness
premise only on the coupled programs of `C` on the law's support. A product law
(`prodLaw`) satisfies `OracleResample` for any oracle law (`prodLaw_resample`).

R3 (D3, extractor coins). The extractor is a family `extract : Coins → Extractor`
over a finite nonempty coin type; the bound averages (uniformly, `cmean`, which is
`AspisV8R19.OracleResampling.mean` by definition) the soundness branch, the two
patch branches and the witness advantage. The coins never depend on the draw.

No existing file is edited. No premise is discharged for any real provider. -/
set_option autoImplicit false
namespace AspisRR.RealAssemble
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier W' : Type}

/-! ## 0. Uniform average over a finite coin type -/
section CMean

/-- The uniform coin average (same definition as `OracleResampling.mean`). -/
noncomputable def cmean {X : Type} [Fintype X] (f : X → ℚ) : ℚ := (∑ x, f x) / (Fintype.card X : ℚ)

theorem cmean_congr {X : Type} [Fintype X] {f g : X → ℚ} (h : ∀ x, f x = g x) : cmean f = cmean g := by
  unfold cmean
  congr 1
  exact Finset.sum_congr rfl (fun x _ => h x)

theorem cmean_mono {X : Type} [Fintype X] {f g : X → ℚ} (h : ∀ x, f x ≤ g x) : cmean f ≤ cmean g := by
  unfold cmean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem cmean_add {X : Type} [Fintype X] (f g : X → ℚ) :
    cmean (fun x => f x + g x) = cmean f + cmean g := by
  unfold cmean; rw [Finset.sum_add_distrib, add_div]

theorem cmean_const {X : Type} [Fintype X] [Nonempty X] (c : ℚ) : cmean (fun _ : X => c) = c := by
  have hn : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [cmean, hn]

theorem cmean_const_mul {X : Type} [Fintype X] (a : ℚ) (f : X → ℚ) :
    cmean (fun x => a * f x) = a * cmean f := by
  unfold cmean; rw [← Finset.mul_sum, mul_div_assoc]

theorem cmean_wsum {X T : Type} [Fintype X] (g : X → T → ℚ) : ∀ l : List (T × ℚ),
    cmean (fun x => (l.map fun z => z.2 * g x z.1).sum) = (l.map fun z => z.2 * cmean (fun x => g x z.1)).sum
  | [] => by unfold cmean; simp
  | z :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [cmean_add, cmean_const_mul, cmean_wsum g l]

theorem cmean_add5 {X : Type} [Fintype X] [Nonempty X] (a b e w : X → ℚ) (k : ℚ) :
    cmean (fun x => a x + b x + e x + k + w x) = cmean a + cmean b + cmean e + k + cmean w := by
  rw [cmean_add, cmean_add, cmean_add, cmean_add, cmean_const]

end CMean

/-! ## 1. R1: the coupled table, read off the journal -/
section CTable

/-- R1. The extractor input at entry position `n` of a programmed journal: the
oracle table of the coupled log emitted by the first `n` marked entries. A
function of the journal only (no oracle, no family). -/
def cTbl (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (n : Nat) : List (Q × A) :=
  ctable (cjour emitC ((marked J).take n) [] []).1

/-- Exact form of `cjour_submission`: the coupled log up to the submission IS the
coupled log of the journal prefix (list equality, no lookup argument). -/
theorem cjour_submission_exact (M : List (Entry Public Request Publication Q A Ctx × Option Nat))
    (pos j : Nat) (pub : Publication) (v : Bool) (k : Option Nat)
    (hk : M[pos]? = some (Entry.event (.submitted j pub v), k))
    (hnohit : ¬ ∃ q a k', (Entry.read (.verifier j) q a, some k') ∈ M) :
    ∃ pos', ((cjour emitC M [] []).1)[pos']? = some (.submitted pub v) ∧
      ((cjour emitC M [] []).1).take (pos'+1) = (cjour emitC (M.take (pos+1)) [] []).1 := by
  have hs := split_at M pos _ hk
  rw [take_succ_some M pos _ hk]
  generalize M.take pos = M1 at hs ⊢
  generalize M.drop (pos+1) = M2 at hs
  subst hs
  have hj : j ∉ (cjour emitC M1 [] []).2.1 := by
    intro hm
    rcases hits_sub emitC M1 [] [] j hm with h1 | ⟨q, a, k', h1⟩
    · simp at h1
    · exact hnohit ⟨q, a, k', List.mem_append_left _ h1⟩
  rw [cjour_append, cjour_append]
  generalize cjour emitC M1 [] [] = c0 at hj ⊢
  obtain ⟨out, h1, cur1⟩ := c0
  dsimp only at hj ⊢
  simp only [cjour, cpEv, hj, ↓reduceIte, List.append_nil]
  generalize (cjour emitC M2 h1 []).1 = R
  have hr : out ++ (emitC pub v cur1 ++ R) =
      (out ++ cur1.map fun z => (CEntry.read .verifier z.1 z.2 : CEntry Publication Q A)) ++
        (CEntry.submitted pub v :: R) := by
    simp [emitC]
  refine ⟨(out ++ cur1.map fun z => (CEntry.read .verifier z.1 z.2 : CEntry Publication Q A)).length, ?_, ?_⟩
  · rw [hr]; exact getElem?_mid _ _ _
  · rw [hr, take_mid]; simp [emitC]

/-- `scrub` changes only request and refused-check events; the coupled emission
ignores both. -/
theorem cpEv_scrub (x0 : Public) (emit : Emit Publication Q A) (ev : Event Public Request Publication Ctx)
    (h : List Nat) (cur : List (Q × A)) :
    ∃ ev', scrub x0 (Entry.event ev : Entry Public Request Publication Q A Ctx) = Entry.event ev' ∧
      cpEv emit ev' h cur = cpEv emit ev h cur := by
  cases ev <;> first | exact ⟨_, rfl, rfl⟩ | (rename_i b; cases b <;> exact ⟨_, rfl, rfl⟩)

theorem cjour_scrub (x0 : Public) (emit : Emit Publication Q A) :
    ∀ (M : List (Entry Public Request Publication Q A Ctx × Option Nat)) (h : List Nat) (cur : List (Q × A)),
      cjour emit (M.map fun z => (scrub x0 z.1, z.2)) h cur = cjour emit M h cur
  | [], _, _ => rfl
  | (.read o q a, none) :: M, h, cur => by
    show cjour emit ((Entry.read o q a, none) :: M.map fun z => (scrub x0 z.1, z.2)) h cur = _
    simp only [cjour, cjour_scrub x0 emit M]
  | (.read o q a, some k) :: M, h, cur => by
    show cjour emit ((Entry.read o q a, some k) :: M.map fun z => (scrub x0 z.1, z.2)) h cur = _
    simp only [cjour, cjour_scrub x0 emit M]
  | (.event ev, k) :: M, h, cur => by
    obtain ⟨ev', he, hc⟩ := cpEv_scrub x0 emit ev h cur
    rw [List.map_cons]
    dsimp only
    rw [he]
    simp only [cjour, hc, cjour_scrub x0 emit M]

theorem cTbl_scrubJ (x0 : Public) (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    cTbl (J.map (scrubJ x0)) = cTbl J := by
  funext n
  unfold cTbl
  rw [marked_scrubJ, take_map_comm, cjour_scrub]

end CTable

/-! ## 2. R1: events with the coupled table -/
section Events
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier) (Rel : Public → W' → Prop)
variable (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))

/-- The simulated-world extraction event with the coupled table. -/
def FreshFailureC (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  FreshExtractionFailureG RP.base V Rel extract (entries J) (cTbl J)

def FailAtC (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (pos j : Nat) (pub : Publication) :
    Prop :=
  (entries J)[pos]? = some (.event (.submitted j pub true)) ∧
  ∃ s, V.parse (RP.base.publicationStatement pub) = some s ∧
    s ∉ deliveredBook RP.base V (visible (entries J)) ∧ s ∉ ownBook RP.base V ((entries J).take pos) ∧
    ¬ ∃ w, extract (cTbl J (pos+1)) pub = some w ∧ Rel (RP.base.publicationStatement pub) w

/-- Branch 1 (soundness branch): this submission's verifier read no patched point. -/
def VPFailC (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ pos j pub, FailAtC RP V Rel extract J pos j pub ∧ ¬ VerifierMeetsPatch J j

/-- Branch 2 (B2): this submission's verifier read a SHOWN patched point. -/
def ShownReuseFailureC (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ pos j pub, FailAtC RP V Rel extract J pos j pub ∧ VerifierMeetsShownPatch RP J j

/-- Branch 3 (B3): this submission's verifier read a HIDDEN patched point. -/
def HiddenPatchFailureC (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ pos j pub, FailAtC RP V Rel extract J pos j pub ∧ VerifierMeetsHiddenPatch RP J j

theorem split3C (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    FreshFailureC RP V Rel extract J →
      VPFailC RP V Rel extract J ∨ ShownReuseFailureC RP V Rel extract J ∨ HiddenPatchFailureC RP V Rel extract J := by
  rintro ⟨pos, j, pub, s, h1, h2, h3, h4, h5⟩
  have hat : FailAtC RP V Rel extract J pos j pub := ⟨h1, s, h2, h3, h4, h5⟩
  by_cases hv : VerifierMeetsPatch J j
  · obtain ⟨q, k, hm⟩ := hv
    by_cases hs : ShownBy RP J k q
    · exact Or.inr (Or.inl ⟨pos, j, pub, hat, q, k, hm, hs⟩)
    · exact Or.inr (Or.inr ⟨pos, j, pub, hat, q, k, hm, hs⟩)
  · exact Or.inl ⟨pos, j, pub, hat, hv⟩

theorem split3C_mass {T : Type} (law : Law T) (jour : T → List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    law.mass (fun t => FreshFailureC RP V Rel extract (jour t)) ≤
      law.mass (fun t => VPFailC RP V Rel extract (jour t)) +
      law.mass (fun t => ShownReuseFailureC RP V Rel extract (jour t)) +
      law.mass (fun t => HiddenPatchFailureC RP V Rel extract (jour t)) := by
  have h0 := mass_mono law _ _ (fun t h => split3C RP V Rel extract (jour t) h)
  have h1 := mass_or_le law (fun t => VPFailC RP V Rel extract (jour t))
    (fun t => ShownReuseFailureC RP V Rel extract (jour t) ∨ HiddenPatchFailureC RP V Rel extract (jour t))
  have h2 := mass_or_le law (fun t => ShownReuseFailureC RP V Rel extract (jour t))
    (fun t => HiddenPatchFailureC RP V Rel extract (jour t))
  linarith

end Events

/-! ## 3. R1: the soundness branch on the coupled run, with no transfer lemma -/
section Sound
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (V : PublicParser Public Statement Nullifier)
variable (ctx : Ctx) (Rel : Public → W' → Prop)

/-- At every submission whose verifier met no patch, the coupled run has the same
submission with the same verdict, and its table up to it EQUALS `cTbl` of the
programmed simulated journal at that submission. -/
theorem coupled_submission_exact (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) (pos j : Nat) (pub : Publication) (v : Bool)
    (hat : (entries (simJournal RP E ctx C d))[pos]? = some (.event (.submitted j pub v)))
    (hnv : ¬ VerifierMeetsPatch (simJournal RP E ctx C d) j) :
    ∃ pos', ((coupledOf RP E ctx C d).run E.verify d.oracle)[pos']? = some (.submitted pub v) ∧
      ctable (((coupledOf RP E ctx C d).run E.verify d.oracle).take (pos'+1)) =
        cTbl (simJournal RP E ctx C d) (pos+1) := by
  obtain ⟨k, hk⟩ := marked_get _ pos _ hat
  rw [coupled_log]
  obtain ⟨pos', h1, h2⟩ := cjour_submission_exact (marked (simJournal RP E ctx C d)) pos j pub v k hk
    (fun ⟨q, a, k', hm⟩ => hnv ⟨q, k', marked_aux d.oracle
      (pscheduled RP E (fun _ => .simulated) d C ctx RP.base.initial RP.base.simInitial 0 0 0)
      OracleState.empty (.verifier j) q a k' hm⟩)
  exact ⟨pos', h1, by rw [h2]; rfl⟩

/-- Branch 1 implies the call-free failure of the coupled run. No
`LookupDetermined`: the extractor reads the same list in both. -/
theorem vpfC_cfail (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed)
    (h : VPFailC RP V Rel extract (simJournal RP E ctx C d)) :
    CFail RP.base.publicationStatement Rel extract ((coupledOf RP E ctx C d).run E.verify d.oracle) := by
  obtain ⟨pos, j, pub, ⟨hat, _, _, _, _, hno⟩, hnv⟩ := h
  obtain ⟨pos', hp', htab⟩ := coupled_submission_exact RP E ctx C d pos j pub true hat hnv
  refine ⟨pos', pub, hp', fun ⟨w, hw, hr⟩ => hno ⟨w, ?_, hr⟩⟩
  rw [← htab]
  exact hw

/-- R1+R2+R3 for branch 1: the coin-averaged branch-1 mass of ONE campaign is at
most `K1` if the coin-averaged call-free failure of each of ITS coupled programs
(one per support draw) is at most `K1`. -/
theorem vpfC_avg_le {Coins : Type} [Fintype Coins]
    (extract : Coins → Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (law : Law (Draw Secrets Q A Seed)) (olaw : Law (Q → A)) (hI : OracleResample law olaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (K1 : ℚ)
    (hK : ∀ d ∈ law.weights.map Prod.fst, cmean (fun c => olaw.mass (fun H =>
      CFail RP.base.publicationStatement Rel (extract c) ((coupledOf RP E ctx C d).run E.verify H))) ≤ K1) :
    cmean (fun c => law.mass (fun d => VPFailC RP V Rel (extract c) (simJournal RP E ctx C d))) ≤ K1 := by
  have inner : ∀ z ∈ law.weights, cmean (fun c => olaw.mass (fun H =>
      VPFailC RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H }))) ≤ K1 := by
    intro z hz
    refine le_trans (cmean_mono (fun c => ?_)) (hK z.1 (List.mem_map.mpr ⟨z, hz, rfl⟩))
    apply mass_mono
    intro H hpf
    have h1 := vpfC_cfail RP E V ctx Rel (extract c) C { z.1 with oracle := H } hpf
    rw [coupledOf_oracle] at h1
    exact h1
  have step : ∀ c, law.mass (fun d => VPFailC RP V Rel (extract c) (simJournal RP E ctx C d)) =
      (law.weights.map fun z => z.2 * olaw.mass (fun H =>
        VPFailC RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H }))).sum :=
    fun c => hI _
  rw [cmean_congr step, cmean_wsum (fun c (d : Draw Secrets Q A Seed) => olaw.mass (fun H =>
        VPFailC RP V Rel (extract c) (simJournal RP E ctx C { d with oracle := H })))]
  have h1 := wsum_le K1 law.weights
    (fun d => cmean (fun c => olaw.mass (fun H =>
      VPFailC RP V Rel (extract c) (simJournal RP E ctx C { d with oracle := H }))))
    law.nonnegative (fun z hz => inner z hz)
  rw [law.normalized, one_mul] at h1
  exact h1

end Sound

/-! ## 4. R1: the witness adversary recomputes the coupled table -/
section Witness
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable (V : PublicParser Public Statement Nullifier) (ctx : Ctx) (Rel : Public → W' → Prop)

/-- The witness adversary for the coupled-table extractor input: the fused
interpreter `qrunJ` (which keeps the `patchedRead` marks), then `cTbl` of its own
journal (`cjour emitC` needs neither the oracle nor the family). -/
noncomputable def witnessAdversaryC (x0 : Public) (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) :
    WAdversary Ctx Request Public W' Q A Seed := fun v =>
  (qrunJ RP E v x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty).bind fun z =>
    .done (candidatesG RP.base V extract (entries z.journal) (cTbl z.journal))

theorem winAnyC_reduction (d : Draw Secrets Q A Seed) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) :
    WitnessWinAnyX V Rel (honestStatements (simLog RP E ctx C d))
        (candidatesG RP.base V extract (simLog RP E ctx C d) (cTbl (simJournal RP E ctx C d))) ↔
      WitnessGameAnyX RP.base V Rel (witnessAdversaryC RP E V ctx x0 C extract) d := by
  obtain ⟨h3, h4⟩ := qrunJ_sim RP E d x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
  have hq : qeval (pubOracle RP.base d.family) (witnessAdversaryC RP E V ctx x0 C extract (wview d)) =
      (candidatesG RP.base V extract (entries (qeval (pubOracle RP.base d.family)
        (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal)
        (cTbl (qeval (pubOracle RP.base d.family)
        (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal),
       (qeval (pubOracle RP.base d.family)
        (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).2) :=
    qeval_bind_done _ _ _
  unfold WitnessGameAnyX
  rw [hq]
  dsimp only
  rw [h4]
  apply winAnyX_congr
  intro x w
  have e1 : cTbl (qeval (pubOracle RP.base d.family)
      (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal =
      cTbl (simJournal RP E ctx C d) := by
    rw [← cTbl_scrubJ x0, h3, cTbl_scrubJ]
    all_goals rfl
  have e2 : (entries (qeval (pubOracle RP.base d.family)
      (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal).map
        (scrub x0) = (simLog RP E ctx C d).map (scrub x0) := by
    rw [← entries_scrubJ, h3, entries_scrubJ]
    all_goals rfl
  rw [e1, ← mem_candidatesG_scrub RP.base V x0 extract (entries (qeval (pubOracle RP.base d.family)
      (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal),
    e2, mem_candidatesG_scrub]

end Witness

/-! ## 5. R2: premises for ONE campaign and ONE law -/
section PerCampaign
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable (V : PublicParser Public Statement Nullifier) (ctx : Ctx) (Rel : Public → W' → Prop)
variable (law : Law (Draw Secrets Q A Seed))

/-- Privacy lane, ONE campaign: real and programmed-simulated observations of `C`
are within `eps0` for every test (only the redirect test is used below). -/
noncomputable def VisibleTransportFor (C : Campaign Public Witness Request Publication Q A Ctx) (eps0 : ℚ) : Prop :=
  ∀ test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop,
    distributionDistance (law.mass (fun d => test (observation (execution RP.base E .real ctx C d))))
      (law.mass (fun d => test (pobservation (pexecution RP E .simulated ctx C d)))) ≤ eps0

/-- System description, ONE campaign: delivered statements of `C`'s simulated run
are honest statements of that run, on the law's support. -/
def SimDeliveredAlignedFor (C : Campaign Public Witness Request Publication Q A Ctx) : Prop :=
  ∀ d, d ∈ law.weights.map Prod.fst → DeliveredAligned RP.base V (simLog RP E ctx C d)

/-- The global premises imply the per-campaign ones for every budgeted campaign. -/
theorem transportFor_of_global (b : Budget) (eps : PrivacyTerms)
    (hT : VisibleTransportPendingPrivacy RP E ctx law b eps) (C : Campaign Public Witness Request Publication Q A Ctx)
    (hr : CampaignBudget RP.base E ctx law b .real C) (hs : PCampaignBudget RP E ctx law b .simulated C) :
    VisibleTransportFor RP E ctx law C (eps.bound b) :=
  hT C hr hs

theorem alignedFor_of_global (b : Budget) (hA : SimDeliveredAligned RP E V ctx law b)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hr : CampaignBudget RP.base E ctx law b .real C) (hs : PCampaignBudget RP E ctx law b .simulated C) :
    SimDeliveredAlignedFor RP E V ctx law C :=
  hA C hr hs

/-- `delivered_composition_core` for ONE campaign with per-campaign premises. -/
theorem core_for (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (C : Campaign Public Witness Request Publication Q A Ctx) (eps0 : ℚ)
    (tblOf : Draw Secrets Q A Seed → Nat → List (Q × A))
    (adv : WAdversary Ctx Request Public W' Q A Seed)
    (hT : VisibleTransportFor RP E ctx law C eps0) (hA : SimDeliveredAlignedFor RP E V ctx law C)
    (hred : ∀ d, WitnessWinAnyX V Rel (honestStatements (simLog RP E ctx C d))
        (candidatesG RP.base V extract (simLog RP E ctx C d) (tblOf d)) → WitnessGameAnyX RP.base V Rel adv d) :
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d) (tblOf d)) +
        eps0 + witnessAdvantageAnyX RP.base V Rel law adv := by
  have h1 := hT (fun z => RedirectDelivered RP.base V z.2)
  have hd : law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) -
      law.mass (fun d => RedirectDelivered RP.base V (visible (simLog RP E ctx C d))) ≤ eps0 :=
    le_trans (le_max_left _ _) h1
  have hsplit : law.mass (fun d => RedirectDelivered RP.base V (visible (simLog RP E ctx C d))) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d) (tblOf d)) +
      law.mass (WitnessGameAnyX RP.base V Rel adv) := by
    refine le_trans (mass_mono_support law _
      (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d) (tblOf d) ∨
        WitnessGameAnyX RP.base V Rel adv d) ?_)
      (mass_or_le law _ _)
    intro d hd hR
    rcases delivered_splitG RP.base V Rel extract (simLog RP E ctx C d) (tblOf d) (hA d hd) hR with h | h
    · exact Or.inl h
    · exact Or.inr (hred d h)
  unfold witnessAdvantageAnyX
  linarith

/-- R1+R2, one coin value: the composition for ONE campaign with the coupled table. -/
theorem redirect_le_C (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (x0 : Public) (C : Campaign Public Witness Request Publication Q A Ctx) (eps0 : ℚ)
    (hT : VisibleTransportFor RP E ctx law C eps0) (hA : SimDeliveredAlignedFor RP E V ctx law C) :
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      law.mass (fun d => VPFailC RP V Rel extract (simJournal RP E ctx C d)) +
      law.mass (fun d => ShownReuseFailureC RP V Rel extract (simJournal RP E ctx C d)) +
      law.mass (fun d => HiddenPatchFailureC RP V Rel extract (simJournal RP E ctx C d)) +
        eps0 + witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryC RP E V ctx x0 C extract) := by
  have a : law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      law.mass (fun d => FreshFailureC RP V Rel extract (simJournal RP E ctx C d)) + eps0 +
        witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryC RP E V ctx x0 C extract) :=
    core_for RP E V ctx Rel law extract C eps0 (fun d => cTbl (simJournal RP E ctx C d))
      (witnessAdversaryC RP E V ctx x0 C extract) hT hA
      (fun d h => (winAnyC_reduction RP E V ctx Rel d x0 C extract).mp h)
  have b := split3C_mass RP V Rel extract law (simJournal RP E ctx C)
  linarith

/-- R1+R2+R3: THE AVERAGED GENERIC COMPOSITION for one campaign `C` and one law.
`K1` bounds each coupled program's coin-averaged call-free failure (soundness
lane), `B2`/`B3` the coin-averaged patch branches, `eps0` the transport. -/
theorem rr_delivered_avg {Coins : Type} [Fintype Coins] [Nonempty Coins]
    (extract : Coins → Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (x0 : Public) (olaw : Law (Q → A)) (C : Campaign Public Witness Request Publication Q A Ctx)
    (eps0 K1 B2 B3 : ℚ)
    (hT : VisibleTransportFor RP E ctx law C eps0) (hA : SimDeliveredAlignedFor RP E V ctx law C)
    (hI : OracleResample law olaw)
    (hK : ∀ d ∈ law.weights.map Prod.fst, cmean (fun c => olaw.mass (fun H =>
      CFail RP.base.publicationStatement Rel (extract c) ((coupledOf RP E ctx C d).run E.verify H))) ≤ K1)
    (h2 : cmean (fun c => law.mass (fun d => ShownReuseFailureC RP V Rel (extract c) (simJournal RP E ctx C d))) ≤ B2)
    (h3 : cmean (fun c => law.mass (fun d => HiddenPatchFailureC RP V Rel (extract c) (simJournal RP E ctx C d))) ≤ B3) :
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      K1 + B2 + B3 + eps0 +
        cmean (fun c => witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryC RP E V ctx x0 C (extract c))) := by
  have hv := vpfC_avg_le RP E V ctx Rel extract law olaw hI C K1 hK
  have hc : ∀ c, law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      law.mass (fun d => VPFailC RP V Rel (extract c) (simJournal RP E ctx C d)) +
      law.mass (fun d => ShownReuseFailureC RP V Rel (extract c) (simJournal RP E ctx C d)) +
      law.mass (fun d => HiddenPatchFailureC RP V Rel (extract c) (simJournal RP E ctx C d)) + eps0 +
      witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryC RP E V ctx x0 C (extract c)) :=
    fun c => redirect_le_C RP E V ctx Rel law (extract c) x0 C eps0 hT hA
  have hm := cmean_mono hc
  rw [cmean_const, cmean_add5
    (fun c => law.mass (fun d => VPFailC RP V Rel (extract c) (simJournal RP E ctx C d)))
    (fun c => law.mass (fun d => ShownReuseFailureC RP V Rel (extract c) (simJournal RP E ctx C d)))
    (fun c => law.mass (fun d => HiddenPatchFailureC RP V Rel (extract c) (simJournal RP E ctx C d)))
    (fun c => witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryC RP E V ctx x0 C (extract c))) eps0] at hm
  linarith

end PerCampaign

/-! ## 6. R2: a law satisfying `OracleResample` for any oracle law (product) -/
section Product

/-- Product weights: every draw of `l` (its oracle ignored) with every oracle of `ol`. -/
def prodW (ol : List ((Q → A) × ℚ)) : List (Draw Secrets Q A Seed × ℚ) → List (Draw Secrets Q A Seed × ℚ)
  | [] => []
  | z :: l => ol.map (fun u => (({ z.1 with oracle := u.1 } : Draw Secrets Q A Seed), z.2 * u.2)) ++ prodW ol l

theorem inner_sum (ψ : Draw Secrets Q A Seed → ℚ → ℚ) (hψ : ∀ d a b, ψ d (a * b) = a * ψ d b)
    (d : Draw Secrets Q A Seed) (a : ℚ) : ∀ ol : List ((Q → A) × ℚ),
    ((ol.map fun u => (({ d with oracle := u.1 } : Draw Secrets Q A Seed), a * u.2)).map fun w => ψ w.1 w.2).sum =
      a * (ol.map fun u => ψ { d with oracle := u.1 } u.2).sum
  | [] => by simp
  | u :: ol => by
    simp only [List.map_cons, List.sum_cons, inner_sum ψ hψ d a ol, mul_add, hψ]

theorem prodW_sum (ψ : Draw Secrets Q A Seed → ℚ → ℚ) (hψ : ∀ d a b, ψ d (a * b) = a * ψ d b)
    (ol : List ((Q → A) × ℚ)) : ∀ l : List (Draw Secrets Q A Seed × ℚ),
    ((prodW ol l).map fun w => ψ w.1 w.2).sum =
      (l.map fun z => z.2 * (ol.map fun u => ψ { z.1 with oracle := u.1 } u.2).sum).sum
  | [] => rfl
  | z :: l => by
    simp only [prodW, List.map_append, List.sum_append, inner_sum ψ hψ, prodW_sum ψ hψ ol l, List.map_cons,
      List.sum_cons]

theorem mem_prodW (ol : List ((Q → A) × ℚ)) : ∀ (l : List (Draw Secrets Q A Seed × ℚ)) (w : Draw Secrets Q A Seed × ℚ),
    w ∈ prodW ol l → ∃ z ∈ l, ∃ H : Q → A, w.1 = { z.1 with oracle := H }
  | [], w, h => by simp [prodW] at h
  | z :: l, w, h => by
    simp only [prodW, List.mem_append, List.mem_map] at h
    rcases h with ⟨u, _, rfl⟩ | h
    · exact ⟨z, List.mem_cons_self .., u.1, rfl⟩
    · obtain ⟨z', hz', H, he⟩ := mem_prodW ol l w h
      exact ⟨z', List.mem_cons_of_mem _ hz', H, he⟩

theorem prodW_nonneg (ol : List ((Q → A) × ℚ)) (hol : ∀ u ∈ ol, 0 ≤ u.2) :
    ∀ l : List (Draw Secrets Q A Seed × ℚ), (∀ z ∈ l, 0 ≤ z.2) → ∀ w ∈ prodW ol l, 0 ≤ w.2
  | [], _, w, hw => by simp [prodW] at hw
  | z :: l, h, w, hw => by
    simp only [prodW, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩ | hw
    · exact mul_nonneg (h z (List.mem_cons_self ..)) (hol u hu)
    · exact prodW_nonneg ol hol l (fun y hy => h y (List.mem_cons_of_mem _ hy)) w hw

/-- The product law: draws of `claw` with their oracle replaced by an
independent `olaw` sample. -/
noncomputable def prodLaw (claw : Law (Draw Secrets Q A Seed)) (olaw : Law (Q → A)) : Law (Draw Secrets Q A Seed) where
  weights := prodW olaw.weights claw.weights
  nonnegative := prodW_nonneg olaw.weights olaw.nonnegative claw.weights claw.nonnegative
  normalized := by
    have h := prodW_sum (fun (_ : Draw Secrets Q A Seed) (x : ℚ) => x) (fun _ _ _ => rfl) olaw.weights claw.weights
    have hin : ∀ z ∈ claw.weights,
        z.2 * (olaw.weights.map fun u => (fun (_ : Draw Secrets Q A Seed) (x : ℚ) => x) { z.1 with oracle := u.1 } u.2).sum =
          z.2 := by
      intro z _
      show z.2 * (olaw.weights.map Prod.snd).sum = z.2
      rw [olaw.normalized, mul_one]
    rw [List.map_congr_left hin] at h
    exact h.trans claw.normalized

theorem sum_mul_const (c : ℚ) : ∀ ol : List ((Q → A) × ℚ), (ol.map fun u => u.2 * c).sum = (ol.map Prod.snd).sum * c
  | [] => by simp
  | u :: ol => by simp only [List.map_cons, List.sum_cons, sum_mul_const c ol, add_mul]

/-- R2: the product law satisfies `OracleResample` with its own oracle law. -/
theorem prodLaw_resample (claw : Law (Draw Secrets Q A Seed)) (olaw : Law (Q → A)) :
    OracleResample (prodLaw claw olaw) olaw := by
  intro ev
  have h1 := prodW_sum (fun d x => @ite ℚ (ev d) (Classical.propDecidable _) x 0)
    (fun d a b => by
      by_cases h : ev d
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, mul_zero]) olaw.weights claw.weights
  have h2 := prodW_sum (fun d x => x * olaw.mass (fun H => ev { d with oracle := H })) (fun d a b => mul_assoc a b _)
    olaw.weights claw.weights
  show ((prodW olaw.weights claw.weights).map fun w => @ite ℚ (ev w.1) (Classical.propDecidable _) w.2 0).sum =
    ((prodW olaw.weights claw.weights).map fun w => w.2 * olaw.mass (fun H => ev { w.1 with oracle := H })).sum
  rw [h1, h2]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  dsimp only
  congr 1
  show olaw.mass (fun H => ev { z.1 with oracle := H }) =
    (olaw.weights.map fun u => u.2 * olaw.mass (fun H => ev { z.1 with oracle := H })).sum
  rw [sum_mul_const, olaw.normalized, one_mul]

/-- A support draw of the product law is a support draw of `claw` with some oracle. -/
theorem mem_prodLaw (claw : Law (Draw Secrets Q A Seed)) (olaw : Law (Q → A)) (d : Draw Secrets Q A Seed)
    (hd : d ∈ (prodLaw claw olaw).weights.map Prod.fst) :
    ∃ z ∈ claw.weights, ∃ H : Q → A, d = { z.1 with oracle := H } := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
  exact mem_prodW olaw.weights claw.weights w hw

end Product

#check @cjour_submission_exact
#check @coupled_submission_exact
#check @vpfC_cfail
#check @vpfC_avg_le
#check @split3C
#check @winAnyC_reduction
#check @core_for
#check @redirect_le_C
#check @rr_delivered_avg
#check @prodLaw_resample
#check @mem_prodLaw
#print axioms cmean_add5
#print axioms cjour_submission_exact
#print axioms cTbl_scrubJ
#print axioms coupled_submission_exact
#print axioms vpfC_cfail
#print axioms vpfC_avg_le
#print axioms split3C
#print axioms split3C_mass
#print axioms winAnyC_reduction
#print axioms transportFor_of_global
#print axioms alignedFor_of_global
#print axioms core_for
#print axioms redirect_le_C
#print axioms rr_delivered_avg
#print axioms prodLaw_resample
#print axioms mem_prodLaw
end AspisRR.RealAssemble
