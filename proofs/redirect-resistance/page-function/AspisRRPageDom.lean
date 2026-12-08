import AspisRRPageHop

/-!
# AspisRRPageDom — Abstract-Table Page Theorem (`redirect_resistance_page_table_of_dom`)

Split from `AspisRRPageHop` so `redirect_resistance_page_table_of_dom` compiles in its own
small module within the host memory cap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPage

open Classical
open scoped BigOperators
open V1Close
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling (mean)
open PVSim PVSim.Prelude PVSim.Causal
open CompPoly CompPoly.GuruswamiSudan
open AspisWideTower
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure
open PTOP.Satisfier PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.Quick PTOP.QuickObligations
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PTOP.PrivacyGame (average)
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RplPrem
open ManySpend.PrefixCandidates ManySpend.CampaignSplice ManySpend.TraceFold
open ManySpend.RrFinalM2 ManySpend.RrFix
open ManySpend.Capacity (providerReadCap native_read_envelope)
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.TableRoot AspisRR.TableGlue AspisRREnv
open AspisRR.TableEnv (modelEnvT modelEnvT_hver)
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRRRustMass AspisWX
open AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit
open AspisRRAvgDom AspisRRFastDec
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK)
open AspisRREnv (verifyI_reads_le_1111 progReadsBounded_le)

attribute [-instance] Subtype.instDecidableEq
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication Finset.univ Fintype.card


/-! ## 5. Abstract-Table Page Theorem (`redirect_resistance_page_table_of_dom`) -/

private theorem law_mass_or_le {T : Type} (L : HonestCall.Law T) (P Q : T → Prop) :
    L.mass (fun x => P x ∨ Q x) ≤ L.mass P + L.mass Q := by
  rw [mass_expectation, mass_expectation, mass_expectation]
  have h1 : ∀ x, PTOP.T1AssemblyPivot.indicator (P x ∨ Q x) ≤
      PTOP.T1AssemblyPivot.indicator (P x) + PTOP.T1AssemblyPivot.indicator (Q x) := by
    intro x
    unfold PTOP.T1AssemblyPivot.indicator
    by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]
  exact (expectation_mono L _ _ h1).trans (le_of_eq (expectation_add L _ _))

private theorem law_mass_or3_le {T : Type} (L : HonestCall.Law T) (P Q R : T → Prop) :
    L.mass (fun x => P x ∨ Q x ∨ R x) ≤ L.mass P + L.mass Q + L.mass R := by
  have h1 := law_mass_or_le L P (fun x => Q x ∨ R x)
  have h2 := law_mass_or_le L Q R
  linarith

private theorem law_mass_mono {T : Type} (L : HonestCall.Law T) (P Q : T → Prop)
    (h : ∀ x, P x → Q x) : L.mass P ≤ L.mass Q := by
  rw [mass_expectation, mass_expectation]
  exact expectation_mono L _ _ (fun x => by
    unfold PTOP.T1AssemblyPivot.indicator
    by_cases hp : P x
    · simp [hp, h x hp]
    · by_cases hq : Q x <;> simp [hp, hq])

private theorem law_mass_nonneg {T : Type} (L : HonestCall.Law T) (P : T → Prop) :
    (0 : ℚ) ≤ L.mass P := by
  rw [mass_expectation]
  calc (0 : ℚ) = expectation L (fun _ => 0) := (expectation_const L 0).symm
    _ ≤ expectation L (fun x => PTOP.T1AssemblyPivot.indicator (P x)) :=
      expectation_mono L _ _ (fun x => by
        unfold PTOP.T1AssemblyPivot.indicator
        by_cases hp : P x <;> simp [hp])

private theorem rat_combine_3 {x a b c u1 u0 v p m : ℚ}
    (h0 : x ≤ a + b + c) (ha : a ≤ (u1 + m) + v) (hb : b ≤ u1) (hc : c ≤ p) (hu : u1 + u1 = u0) :
    x ≤ u0 + v + p + m := by
  linarith

private theorem not_idxRedirectContract_fnLog_of_false
    {W : Type}
    (publicOf : Unit → Unit → ManySpend.Request → AspisRR.Public)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    {Seed Store : Type}
    (realCoins : Seed → PC50)
    (F : ManySpend.Request → (Bytes → State) → PC50 → Store → Reply WireI × Store)
    (pubOf : EntryContext → WireI)
    (verdict : (Bytes → State) → EntryContext → Bool)
    (hfalse : ∀ H c, verdict H c = false)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (initial : Store)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (d : HonestCall.Draw Unit Bytes State Seed) :
    ¬ IdxRedirectContract realSourceParser
      (fnLog publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own initial () A d) := by
  have hno : ∀ (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
      (st : Store) (i j o : Nat) (pub : WireI),
      (.verdict pub true) ∉ visible
        ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d C () st i j o).run d.oracle).2 := by
    intro C
    induction C with
    | stop _ => intro _ _ _ _ _ h; exact List.not_mem_nil h
    | ask qry next ih =>
      intro st i j o pub h
      simp only [fnGame, HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry,
        List.mem_cons] at h
      rcases h with h1 | h2
      · cases h1
      · exact ih (d.oracle qry) st i j o pub h2
    | call r deliver next ih =>
      intro st i j o pub h
      dsimp only [fnGame] at h
      by_cases hallow : allowed () r
      · have hdec : @decide (allowed () r) (allowedDec () r) = true :=
          @decide_eq_true _ (allowedDec () r) hallow
        rw [if_pos hdec] at h
        simp only [HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry] at h
        cases deliver <;> simp only [List.mem_cons] at h
        · rcases h with h1 | h2
          · cases h1
          · exact ih _ _ (i + 1) j o pub h2
        · rcases h with h1 | h2 | h3
          · cases h1
          · cases h2
          · exact ih _ _ (i + 1) j o pub h3
      · have hdec : ¬ @decide (allowed () r) (allowedDec () r) = true := by
          intro hd; exact hallow (@of_decide_eq_true _ (allowedDec () r) hd)
        rw [if_neg hdec] at h
        simp only [HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry] at h
        cases deliver <;> simp only [List.mem_cons] at h
        · rcases h with h1 | h2
          · cases h1
          · exact ih _ st (i + 1) j o pub h2
        · rcases h with h1 | h2 | h3
          · cases h1
          · cases h2
          · exact ih _ st (i + 1) j o pub h3
    | prove x w next ih =>
      intro st i j o pub h
      dsimp only [fnGame] at h
      rw [trace_bind_run] at h
      have hl := trace_lift_run_fst_snd (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := WireI) (Ctx := Unit) (.ownProver o) d.oracle (own o () x w)
      dsimp only [HonestCall.Trace.run] at h
      rw [hl.1, hl.2] at h
      unfold visible at h
      rw [List.filterMap_append] at h
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_filterMap.mp h1 with ⟨e, he, hv⟩
        rcases List.mem_map.mp he with ⟨qa, _, rfl⟩
        simp [visibleEntry] at hv
      · simp only [List.filterMap_cons, visibleEntry, List.mem_cons] at h2
        rcases h2 with h2a | h2b
        · cases h2a
        · exact ih _ st i j (o + 1) pub h2b
    | submit code next ih =>
      intro st i j o pub h
      dsimp only [fnGame] at h
      rw [trace_bind_run] at h
      have hl := trace_lift_run_fst_snd (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := WireI) (Ctx := Unit) .requester d.oracle code
      dsimp only [HonestCall.Trace.run] at h
      rw [hl.1, hl.2, hfalse] at h
      unfold visible at h
      rw [List.filterMap_append] at h
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_filterMap.mp h1 with ⟨e, he, hv⟩
        rcases List.mem_map.mp he with ⟨qa, _, rfl⟩
        simp [visibleEntry] at hv
      · simp only [List.filterMap_cons, visibleEntry, List.mem_cons] at h2
        rcases h2 with h2a | h2b
        · cases h2a
        · exact ih _ st i (j + 1) o pub h2b
    | advance _ next ih =>
      intro st i j o pub h
      simp only [fnGame, HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry,
        List.mem_cons] at h
      rcases h with h1 | h2
      · cases h1
      · exact ih st i j o pub h2
  rintro ⟨k, pub, s, hk, _, _, _, _, _⟩
  exact hno A initial 0 0 0 pub (List.mem_iff_getElem?.mpr ⟨k, hk⟩)

/-- Pure pointwise implication (no `lawB_s`, no `Equiv.Perm State`, no `sideTag`):
for any `tagFn : State → Nat` and any `side_s`, if `d` satisfies `PureModelBad` and its
real coins are tagged by `tagFn`, then `d` satisfies `E_m ∨ E_r ∨ E_p`. -/
private theorem page_pmb_imp_union {W : Type} {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu mu_s : PC50 → ℚ} {nu nu_s : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (side_s : Multi.ScheduleSide rows fallback entry mu_s nu_s 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget)
    (A' : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hA' : OwnInClass own b A')
    (tagFn : State → Nat)
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows))
    (hPMBd : PureModelBad rows fallback entry side initial simInitial cost charges serialize exposed
      D d0 own b A' d)
    (htag : ∀ i < b.calls, TaggedCoins tagFn (d.samplerCoins i).realCoins) :
    let RP_s := MultiTable.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let A_s := untag (W' := Unit) tagFn (fun _ _ => ()) own () A'
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
    RedirectContract RP_s.base realSourceParser (realLog RP_s Env () Cmod_s d) ∨
    (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b)
      (logReads (realLog RP_s Env () Cmod_s d), ()) ∨
     CircleStepHit (logReads (realLog RP_s Env () Cmod_s d))) ∨
    ∃ kF : Fin b.calls,
      TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
        Env Cmod_s kF d := by
  intro RP_s Env A_s Cctx_s Cmod_s
  have hInert := multiTable_observeInert rows fallback entry side_s initial simInitial
    cost charges serialize exposed
  have hCctxEq : Cctx_s = untagCtx tagFn (inlineFree (fun _ _ => ()) own A' () 0) :=
    inlineFree_ctxToOwn_local (fun _ _ => ()) ownTriv _ () 0
  have hbr := fnModel_reads_and_pole_tagged rows fallback entry side_s initial simInitial
    cost charges serialize exposed D d0 own tagFn d A'
    initial.nonces initial simInitial 0 0 0 0 b.work b.submissions b.calls OracleState.empty
    rfl rfl hA' (by intro t ht; simpa only [Nat.zero_add] using htag t ht)
  rcases hPMBd with hRedM | hPoleM | hCollM | hCircM
  · left
    have hOwn : RedirectContract RP_s.base realSourceParser
        (ownRealLog RP_s.base (fun _ _ => ()) (pubOf d0) (modelVerdict D d0) ownTriv () A_s d) :=
      (fnGame_redirectContract_iff_ownRealLog_untag rows fallback entry side_s initial simInitial
        cost charges serialize exposed realSourceParser tagFn (fun _ _ => ())
        (pubOfIdx d0) (modelVerdict D d0) own ownTriv b A' hA' d htag).mp hRedM
    have hCtx : RedirectContract RP_s.base realSourceParser
        (ctxRealLog RP_s.base (fun _ _ => ()) (pubOf d0) (modelVerdict D d0) () Cctx_s d) := by
      have hOwnCtx :
          ownRealLog RP_s.base (fun _ _ => ()) (pubOf d0) (modelVerdict D d0) ownTriv () A_s d =
          ctxRealLog RP_s.base (fun _ _ => ()) (pubOf d0) (modelVerdict D d0) () Cctx_s d := by
        dsimp only [ownRealLog, ctxRealLog, A_s, Cctx_s, untag]
        rw [inlineFree_ctxToOwn_local]
        exact congrArg (fun t => (t.run d.oracle).2)
          (ownGame_ctxToOwn RP_s.base (fun _ _ => ()) (pubOf d0) (modelVerdict D d0) ownTriv d _ () initial 0 0 0)
      rw [← hOwnCtx]; exact hOwn
    rcases redirectContract_ctx_imp_model_or_disagreeSym RP_s.base hInert Env realSourceParser
        (pubOf d0) adm (modelVerdict D d0) () Cctx_s d hCtx with hM | hD
    · exact hM
    · exact absurd hD (not_disagreeSym_modelVerdict rows fallback entry side_s initial simInitial
        cost charges serialize exposed D d0 Cctx_s d)
  · right; right
    rcases hbr.2 hPoleM with ⟨kSel, _, hklt, r', del', nxt', st', ss', j', o'', hsel, hall', htr'⟩
    refine ⟨⟨kSel, by omega⟩, r', del', nxt', st', ss', j', o'', ?_, hall', htr'⟩
    dsimp only [Cmod_s]
    rw [hCctxEq]
    exact hsel
  · right; left; left
    have hreq : fnModelReadPairs rows fallback entry serialize D d0 own d A' initial.nonces 0 0 =
        logReads (realLog RP_s Env () Cmod_s d) := by
      dsimp only [Cmod_s, realLog]
      rw [hCctxEq]
      exact hbr.1
    rw [← hreq]; exact hCollM
  · right; left; right
    have hreq : fnModelReadPairs rows fallback entry serialize D d0 own d A' initial.nonces 0 0 =
        logReads (realLog RP_s Env () Cmod_s d) := by
      dsimp only [Cmod_s, realLog]
      rw [hCctxEq]
      exact hbr.1
    rw [← hreq]; exact hCircM

/-- Pointwise tagged-draw reduction: on `lawB_s`, `PureModelBad` implies the 3-way union
`E_m ∨ E_r ∨ E_p`. -/
private theorem page_pmb_le_union {W : Type} {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (side : Multi.ScheduleSide rows fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (A' : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hA' : OwnInClass own b A')
    (s : Equiv.Perm State) :
    let side_s := sideTag side s
    let RP_s := MultiTable.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
    let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
    let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
    let PMB : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows) → Prop :=
      PureModelBad rows fallback entry side initial simInitial cost charges serialize exposed
        D d0 own b A'
    lawB_s.mass PMB ≤ lawB_s.mass (fun d =>
      RedirectContract RP_s.base realSourceParser (realLog RP_s Env () Cmod_s d) ∨
      (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b)
        (logReads (realLog RP_s Env () Cmod_s d), ()) ∨
       CircleStepHit (logReads (realLog RP_s Env () Cmod_s d))) ∨
      ∃ kF : Fin b.calls,
        TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
          Env Cmod_s kF d) := by
  intro side_s RP_s Env A_s Cctx_s Cmod_s wallet_s lawB_s PMB
  have hEqTag :
      lawB_s.mass (fun d => PMB d ∧ ∀ i < b.calls,
        TaggedCoins (fun x => (tag s x).val) (d.samplerCoins i).realCoins) =
      lawB_s.mass PMB :=
    (lawInd_mass_eq_of_tagged (MultiTable.protocols rows) dom b.calls rest s wallet_product
      PMB (fun d => PMB d ∧ ∀ i < b.calls,
        TaggedCoins (fun x => (tag s x).val) (d.samplerCoins i).realCoins)
      (fun d htag => ⟨fun h => ⟨h, htag⟩, fun h => h.1⟩)).symm
  rw [← hEqTag]
  refine law_mass_mono lawB_s _ _ (fun d ⟨hPMBd, htag⟩ =>
    page_pmb_imp_union rows fallback entry side side_s initial simInitial cost charges
      serialize exposed D d0 own b A' hA' (fun x => (tag s x).val) d hPMBd htag)

/-- Per-permutation bound on `PureModelBad` under the tagged ideal law `lawB_s`,
combining `page_pmb_le_union`, `redirect_resistance_table_of_avgDom_first`,
`real_rare_union_mass_toModel`, and `tablePole_union_mass_le`. -/
private theorem page_per_perm_bound {W : Type} {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (side : Multi.ScheduleSide rows fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (A' : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20) (hm : m ≤ 2 ^ 20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2 ^ 32)
    (hA' : OwnInClass own b A')
    (hdom : idxTableCarrier rows fallback entry side initial simInitial
      cost charges serialize exposed D d0 pad rest own b A' ⊆ dom)
    (s : Equiv.Perm State) :
    let PMB : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows) → Prop :=
      PureModelBad rows fallback entry side initial simInitial cost charges serialize exposed
        D d0 own b A'
    (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
      (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass PMB ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ) ^ 100 + 1 / (2 : ℚ) ^ 126 +
    (b.calls : ℚ) * Kpole b +
    (let side_s := sideTag side s
     let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
     let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
     let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
     let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
     let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
     let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
     let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
     mean (fun c' : Bank.Coins =>
       witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
         (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
           (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
  intro PMB
  let side_s := sideTag side s
  let RP_s := MultiTable.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
  let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
  let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
  let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
  let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
  let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
  let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
  have hdom_s :
      rrTableCarrier rows fallback entry side_s initial simInitial cost charges serialize exposed
        D rustParser pad rest b Cmod_s ⊆ dom := fun x hx =>
    hdom (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩)
  have hCctx_s : CtxInClass b Cctx_s :=
    ctxCampBounded_inlineFree (fun _ _ => ()) ownTriv A_s b.work b.submissions b.calls () 0
      (untag_inClass (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own ownTriv b () A' hA')
  have hCmod_s : InClass b Cmod_s := inClass_toModel (pubOf d0) adm b Cctx_s hCctx_s
  have hPMB_le := page_pmb_le_union rows fallback entry side initial simInitial cost charges
    serialize exposed D d0 rest own b dom A' hA' s
  have hunion := law_mass_or3_le lawB_s
    (fun d => RedirectContract RP_s.base realSourceParser (realLog RP_s Env () Cmod_s d))
    (fun d =>
      BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b)
        (logReads (realLog RP_s Env () Cmod_s d), ()) ∨
      CircleStepHit (logReads (realLog RP_s Env () Cmod_s d)))
    (fun d => ∃ kF : Fin b.calls,
      TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
        Env Cmod_s kF d)
  have hModel := redirect_resistance_table_of_avgDom_first rows fallback entry side_s
    initial simInitial cost charges serialize exposed D rustParser pad x0
    (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok)
    (1 / (2 : ℚ) ^ 126) (by positivity)
    (extFast_avgDominates (ManySpend.RplPrem.toInput rustParser) D interp hok)
    rest b dom Cmod_s
    distinct hrowsTag hpos hw hs hc hm hinit hCmod_s hdom_s
  have hRare := real_rare_union_mass_toModel rows fallback entry side_s initial simInitial
    cost charges serialize exposed D rustParser pad rest b dom (pubOf d0) adm Cctx_s
    hw hs hc hCctx_s hdom_s
  have hPole := tablePole_union_mass_le rows fallback entry distinct side_s initial simInitial
    cost charges serialize exposed D rustParser pad rest b dom Cmod_s hCmod_s hdom_s
  have hHalf :
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ) ^ 101 +
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ) ^ 101 =
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ) ^ 100 := by ring
  exact rat_combine_3 (hPMB_le.trans hunion) hModel hRare hPole hHalf

/-- **Abstract-Table Page Redirect-Resistance Theorem (`_of_dom`)**:
Honest call = `Fpage` (`client-quick` emitted Rust prover over any store `(S, s0, stStore, seen, ioOk)`
with `WalletStoreContract`, `callLive`, `dupAbort`, and `FixClosure.Stage4AllocSuccess`);
key law = `uploadLawInd` (real `upload.rs` SHA-256 `create_with_seed` keys in the shared ROM);
verifier = `rustVerdict`.
Total error = exact `AspisRREmit` bound + `pageKeyHopBound b` (`Q_cws ≤ realNtot b`) +
`pageStoreFreshBound b (seen s0).card`, all as SEPARATE terms. -/
theorem redirect_resistance_page_table_of_dom {S W : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State) (ioOk : Bool)
    (wc : WalletStoreContract stStore seen ioOk)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    -- Platform (forwarded only; never unfolded)
    (platform : I1.PlatformWord64)
    -- Adopted prover stdlib contracts
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    
    
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hmapQ : ArrayMapQueryWords8)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    -- Per-call availability, liveness, RNG failure, and upload.rs:66 duplicate-key abort
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ idx, callLive idx = true → ∀ (j : Fin schedule.length) (k : Fin 8),
      ((schedule[j.val]'j.isLt).effects.data k.val).available = avail idx k)
    (havDead : ∀ idx, callLive idx = false → avail idx ⟨0, Nat.zero_lt_succ 7⟩ = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    -- Schedule / verifier / campaign parameters
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Fin b.calls → State)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    -- Adopted verifier stdlib contracts
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    -- Schedule tags & guards & budget bounds
    (hrowsTag : ∀ j : Fin schedule.length, (compiledRows schedule j).publicInput.tag = 2)
    (hearly : ∀ j : Fin schedule.length, (compiledRows schedule j).protocol.earlyGuard = realModelEarlyGuard)
    (hsuff : ∀ (j : Fin schedule.length) (ch : PublicChallenges7),
      (compiledRows schedule j).protocol.traceGuard ch = true →
      (compiledRows schedule j).protocol.guard4 ch = true →
      (ManySpend.input Compile.maskPivot (compiledRows schedule j).protocol.g (compiledRows schedule j).protocol.base
        (protocolLayout (compiledRows schedule j).protocol) (compiledRows schedule j).protocol.words
        (compiledRows schedule j).protocol.tower (compiledRows schedule j).protocol.ext
        (compiledRows schedule j).protocol.terminal (compiledRows schedule j).protocol.domain
        (compiledRows schedule j).protocol.queryPoint (compiledRows schedule j).protocol.foldPoint
        (compiledRows schedule j).protocol.earlyGuard (compiledRows schedule j).protocol.traceGuard
        (compiledRows schedule j).protocol.guard4 (compiledRows schedule j).aw (compiledRows schedule j).ae
        (compiledRows schedule j).witness (compiledRows schedule j).publicInput
        (compiledRows schedule j).wallet.history).publicCheck ch = true)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20) (hm : schedule.length ≤ 2 ^ 20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2 ^ 32)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier (compiledRows schedule) fallback entry side initial simInitial
      cost charges (payloadSerializer compactProofVecOfPublication) exposed D d0 pad rest own b
      (withholdDeadOwn
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowed
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowedDecidable
        (fun idx => callLive idx && ioOk) A 0) ⊆ dom) :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let effLive := fun idx => callLive idx && ioOk
    let A' := withholdDeadOwn RP.base.allowed RP.base.allowedDecidable effLive A 0
    let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls rest base program
    lawPage.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fpage schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ) ^ 100 +
      1 / (2 : ℚ) ^ 126 + errIdx b.calls + (b.calls : ℚ) * Kpole b +
      pageKeyHopBound b + pageStoreFreshBound b (seen s0).card +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
            (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
  intro rows serialize RP effLive A' lawPage
  have hA' : OwnInClass own b A' :=
    withholdDeadOwn_inClass RP.base.allowed RP.base.allowedDecidable effLive own b A hA
  by_cases hBox : ClaimsBoxOK
  · let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
    let PageBad : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows) → Prop :=
      fun d => IdxRedirectContract realSourceParser
        (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fpage schedule fallback stStore avail failure dupAbort)
          (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)
    let PMB : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows) → Prop :=
      PureModelBad rows fallback entry side initial simInitial cost charges serialize exposed
        D d0 own b A'
    let CombEv : (Bytes → State) × (Fin b.calls → Fin 8 → State) × (Fin b.calls → PC50) → Prop :=
      fun x => ¬ KeysFresh (seen s0) x.2.1 ∨
        PMB (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest x.1 x.2.1 x.2.2)
    -- Step 1: Pointwise implication on uploadRealLaw
    have hstep1 : lawPage.mass PageBad ≤
        (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv := by
      unfold lawPage uploadLawInd
      rw [mass_expectation, mass_expectation, expectation_push]
      refine expectation_mono _ _ _ (fun (x : (Bytes → State) × (Fin b.calls → Fin 8 → State) × (Fin b.calls → PC50)) => ?_)
      rcases x with ⟨H, K, rc⟩
      unfold PTOP.T1AssemblyPivot.indicator
      by_cases hbad : PageBad (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc)
      · have hcomb : CombEv (H, K, rc) := by
          by_cases hkf : KeysFresh (seen s0) K
          · right
            have hall := (fnLog_page_redirect_iff_allSlots_of_keysFresh schedule fallback entry distinct
              stStore seen ioOk wc platform   mapRow  contents_exact reserve72
               hco htz    hrange hpair  sortTotal sortAdopted
              dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow hrev  htry_arr
               hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec  wrap32 wrap64
              row32 row64 hasref32 hAlloc57 halloc havail8 haw hae returned htg hg4 callLive avail
              havLive havDead failure dupAbort side initial simInitial hinitEmpty cost charges exposed
              d0 rustVerdict own dom b rest s0 A hA H K rc hkf).mp hbad
            exact fnLog_allSlots_rust_imp_pureModelBad rows fallback entry distinct side initial simInitial
              cost charges serialize exposed D d0 own ContractNe ContractMap ContractAny ContractUnwrap
              ContractReserve ContractClone hBox hearly hsuff b A' hA'
              (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc) hall
          · exact Or.inl hkf
        simp [hbad, hcomb]
      · simp only [hbad, ↓reduceIte]
        split_ifs <;> norm_num
    -- Step 2: Key hop via FixKeys.rom_upload_keys_game_hop_total (Q_tot = realNtot b)
    let Fcomb : (Bytes → State) → (Fin b.calls → Fin 8 → State) → (Fin b.calls → PC50) → Bool :=
      fun H K rc => decide (CombEv (H, K, rc))
    let Qcomb : (Bytes → State) → (Fin b.calls → Fin 8 → State) → (Fin b.calls → PC50) → List Bytes :=
      fun H K rc =>
        (fnModelReadPairs rows fallback entry serialize D d0 own
          (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc)
          A' initial.nonces 0 0).map Prod.fst
    have hhop_dist := FixKeys.rom_upload_keys_game_hop_total
      dom rest.outside base program (tapeLaw wallet b.calls)
      Fcomb Fcomb Qcomb (realNtot b)
      (fun _ _ _ _ => rfl)
      (fun H1 H2 K rc hagree => by
        have hcongr := fnModel_congr_reads rows fallback entry side initial simInitial
          cost charges serialize exposed D d0 own
          (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H1 K rc)
          (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H2 K rc)
          A' b.work b.submissions b.calls initial.nonces 0 0 0 hA'
          (fun t ht => by
            rw [Nat.zero_add]
            rw [drawWithUploadKeys_samplerCoins_realCoins _ _ _ _ _ _ _ t ht,
                drawWithUploadKeys_samplerCoins_realCoins _ _ _ _ _ _ _ t ht])
          hagree
        have hlogEq :
            fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (Fmodel rows fallback entry serialize)
              (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own initial.nonces () A'
              (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H1 K rc) =
            fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (Fmodel rows fallback entry serialize)
              (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own initial.nonces () A'
              (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H2 K rc) :=
          congrArg Prod.snd hcongr.2.2
        have hiff : CombEv (H1, K, rc) ↔ CombEv (H2, K, rc) := by
          dsimp only [CombEv, PMB, PureModelBad]
          rw [hlogEq, hcongr.1, hcongr.2.1]
        exact decide_eq_decide.mpr hiff)
      (fun H K rc => by
        dsimp only [Qcomb]
        rw [List.length_map]
        exact fnModelReadPairs_length_le rows fallback entry serialize D d0 own _ A'
          b.work b.submissions b.calls initial.nonces 0 0 hA')
      (fun b => b = true)
    have hstep2 :
        (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv ≤
        (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv +
          pageKeyHopBound b := by
      have hrealEq :
          (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass
            (fun x => Fcomb x.1 x.2.1 x.2.2 = true) =
          (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv :=
        congrArg _ (funext fun x => propext (decide_eq_true_iff))
      have hidealEq :
          (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass
            (fun x => Fcomb x.1 x.2.1 x.2.2 = true) =
          (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv :=
        congrArg _ (funext fun x => propext (decide_eq_true_iff))
      rw [hrealEq, hidealEq] at hhop_dist
      have hhop_dist' :
          max
            (((FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv) -
              ((FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv))
            (((FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv) -
              ((FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv)) ≤
          pageKeyHopBound b := by
        unfold distributionDistance at hhop_dist
        unfold pageKeyHopBound
        exact hhop_dist
      have habs :
          (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv -
          (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv ≤
          pageKeyHopBound b :=
        (le_max_left _ _).trans hhop_dist'
      linarith
    have hPMB_rc : ∀ d1 d2 : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows),
        d1.oracle = d2.oracle →
        d1.ownCoins = d2.ownCoins →
        (∀ i : Fin b.calls, (d1.samplerCoins i.val).realCoins = (d2.samplerCoins i.val).realCoins) →
        (∀ i : Fin b.calls, (d1.codeCoins i.val).realCoins = (d2.codeCoins i.val).realCoins) →
        (PMB d1 ↔ PMB d2) := by
      intro d1 d2 hor_eq _ hrc _
      have hcongr := fnModel_congr_reads rows fallback entry side initial simInitial
        cost charges serialize exposed D d0 own d1 d2 A' b.work b.submissions b.calls
        initial.nonces 0 0 0 hA'
        (fun t ht => by simpa only [Nat.zero_add] using hrc ⟨t, ht⟩)
        (fun qry _ => by rw [hor_eq])
      have hlogEq :
          fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fmodel rows fallback entry serialize)
            (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own initial.nonces () A' d1 =
          fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fmodel rows fallback entry serialize)
            (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own initial.nonces () A' d2 :=
        congrArg Prod.snd hcongr.2.2
      dsimp only [PMB, PureModelBad]
      rw [hlogEq, hcongr.1, hcongr.2.1]
    -- Step 3: Split uploadIdealLaw.mass CombEv into freshness term + MultiRpl.lawInd.mass PMB
    have hstep3 :
        (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv ≤
        pageStoreFreshBound b (seen s0).card +
        (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet).mass PMB := by
      have hor := law_mass_or_le
        (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls))
        (fun x => ¬ KeysFresh (seen s0) x.2.1)
        (fun x => PMB (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest x.1 x.2.1 x.2.2))
      have hfresh_le := not_keysFresh_uploadIdealLaw_le (n := b.calls) dom rest.outside
        (tapeLaw wallet b.calls) (seen s0)
      have hideal_law := uploadIdealLaw_mass_eq_lawInd (MultiTable.protocols rows) dom b.calls rest
        PMB hPMB_rc
      unfold pageStoreFreshBound
      linarith
    -- Step 4: Bound MultiRpl.lawInd.mass PMB via permMean_tag + hModel + real_rare + tablePole
    have hperm := lawInd_mass_wallet_le_permMean_tag (MultiTable.protocols rows) dom b.calls rest PMB hPMB_rc
    have hper_s := page_per_perm_bound rows fallback entry distinct side initial simInitial
      cost charges serialize exposed D d0 pad x0 interp hok rest own b dom A'
      hrowsTag hpos hw hs hc hm hinit hA' hdom
    have hmean :
        permMean (fun s : Equiv.Perm State =>
          (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
            (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass PMB) ≤
        ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ) ^ 100 + 1 / (2 : ℚ) ^ 126 +
        (b.calls : ℚ) * Kpole b +
        permMean (fun s : Equiv.Perm State =>
          let side_s := sideTag side s
          let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
          let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
          let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
          let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
          let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
          let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
          let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
          mean (fun c' : Bank.Coins =>
            witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
              (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
                (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
      have h1 := permMean_mono hper_s
      rw [permMean_add, permMean_const] at h1
      exact h1
    linarith
  · -- ¬ ClaimsBoxOK: rustVerdict is identically false, so redirect probability is 0.
    have hzero : lawPage.mass (fun d => IdxRedirectContract realSourceParser
        (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fpage schedule fallback stStore avail failure dupAbort)
          (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) = 0 := by
      rw [mass_expectation]
      have h0 : ∀ d, PTOP.T1AssemblyPivot.indicator (IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fpage schedule fallback stStore avail failure dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) = 0 := by
        intro d
        unfold PTOP.T1AssemblyPivot.indicator
        rw [if_neg (not_idxRedirectContract_fnLog_of_false RP.base.publicOf RP.base.allowed
          RP.base.allowedDecidable (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fpage schedule fallback stStore avail failure dupAbort) (pubOfIdx d0) rustVerdict
          (fun H c => rustVerdict_false_of_not_claimsBoxOK ContractNe hBox c H)
          own (0, s0) A d)]
      simp_rw [h0]
      exact expectation_const lawPage 0
    rw [hzero]
    have hnn_err : (0 : ℚ) ≤ errIdx b.calls := by unfold errIdx; positivity
    have hnn_pole : (0 : ℚ) ≤ (b.calls : ℚ) * Kpole b :=
      mul_nonneg (Nat.cast_nonneg _) (Kpole_nonneg b)
    have hnn_hop : (0 : ℚ) ≤ pageKeyHopBound b := by
      unfold pageKeyHopBound
      refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> positivity
    have hnn_fresh : (0 : ℚ) ≤ pageStoreFreshBound b (seen s0).card := by
      unfold pageStoreFreshBound; positivity
    have hnn_mean : (0 : ℚ) ≤ permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
            (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
      calc (0 : ℚ) = permMean (fun _ : Equiv.Perm State => (0 : ℚ)) := (permMean_const 0).symm
        _ ≤ _ := permMean_mono (fun s => by
            unfold mean
            exact div_nonneg (Finset.sum_nonneg (fun c' _ => by
              unfold witnessAdvantageAnyX; exact law_mass_nonneg _ _))
              (by positivity))
    positivity

end AspisRRPage
end
