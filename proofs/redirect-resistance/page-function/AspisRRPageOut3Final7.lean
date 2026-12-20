import AspisRRPageOut3Final
import AspisRRPageOut3Sim7Inv
import AspisRRPfMassBound
import F2MorningPageOutModel

/-!
# AspisRRPageOut3Final7 — Complete `kLive = 7` Wallet Headlines over `emittedWrapDCall`
# with Explicit Separate `ProgrammingFailure` Term

Instantiates the three redirect-resistance headlines for `Fwallet` (`emittedWrapDCall`,
no `AtomicCounter*`, no `ProgressSink*`) at `kLive = 7`:
1. `redirect_resistance_wallet7_table_raw`: abstract-table headline with the `ProgrammingFailure`
   term `((35 * b.calls : Nat) : ℚ) * capMax * lawB_s.mass (fun d => ProgrammingFailure ...)`
   kept as its OWN separate summand summed under `permMean`.
2. `redirect_resistance_wallet7_table`: abstract-table headline taking ONE named averaged hypothesis
   `hPF` bounding `lawB_s.mass (fun d => ProgrammingFailure (simJournal RPL_s Env () Cmod_s d)) ≤ AspisRR.PfMass.pfMass (pageOutBudget b)`
   with total additive error `walletExplicitError7 b ... + ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b)`.
3. `redirect_resistance_wallet7_compiled`: compiled-schedule headline at `kLive = 7` with `hPF`.
4. `redirect_resistance_wallet7_averaged_public_aux`: averaged-public headline at `kLive = 7` with `hPF`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut3Final7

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
open PTOP.R2L.FixWrap PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.Satisfier PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.QuickObligations
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RplPrem
open ManySpend.RrFinalM2 ManySpend.RrFix ManySpend.Quick.AllSlots
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.TableRoot AspisRR.TableGlue AspisRREnv
open AspisRR.TableEnv (modelEnvT)
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRRRustMass AspisWX
open AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage
open AspisRRAvgDom AspisRRFastDec AspisRRAux
open AspisRRPageOut
open AspisRRPageOut2 (real_rare_union_mass_pageout2)
open AspisRRPageOut2Sim (B_pageout2_base B_pageout2_explicit)
open AspisRRPageOut2Call (pageOutMaskWrap2 pageOutMaskWrap2_inClass)
open AspisRRPageOut3Call (Fwallet walletPostReply walletPostProg
  evalProgram_walletPostProg queries_walletPostProg_le
  fnLog_wallet_redirect_iff_allSlots_of_keysFresh_nz
  freshNonDeadPairs)
open AspisRRPageOut3FreshSim (callerFreshLiveBelow_pageOutMaskWrap2)
open AspisRRPageOut3PrepProg (walletPostProg7 evalProgram_walletPostProg7 queries_walletPostProg7_le)
open AspisRRPageOut3Sim7 (redirect_resistance_table_wallet_7_of_pf)
open AspisRRPageOut3Sim7Inv (walletPostProg7_freshNonDead_le_42 callerFreshLive_pageOutMaskWrap2_7_of_no_pf)
open AspisRRPageOut3Final (walletRareEventBound walletExplicitError)
open AspisPerStep.RowStarts (capMax capMax_nonneg)
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK)
open AspisBlitzRustBad (circleCeiling)

attribute [-instance] Subtype.instDecidableEq
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication Finset.univ Fintype.card

/-- Exact un-loosened non-witness additive error for `Fwallet` (`emittedWrapDCall`) at `kLive = 7`
(excluding the separate `ProgrammingFailure` summand `((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b)`). -/
abbrev walletExplicitError7 (b : HonestCall.Budget) (m initLen seenCard : Nat) : ℚ :=
  walletExplicitError b m initLen seenCard 7

/-- The `kLive = 7` post-retry program parameterized by `harrayMap`. -/
abbrev walletPostProg7Map 
    (c : CompiledPayment) (w : WireI) :
    HonestCall.Program Bytes State (Reply WireI) :=
  walletPostProg7 c.payment c.compiled w

private theorem real_rare_union_mass_wallet {F E Sub : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (pad : Input) (rest : ManySpend.MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (pubOf : Sub → ManySpend2.AspisPublication.Publication) (adm : Sub → Bool)
    (C : CtxCampaign AspisRR.Public ManySpend.Request ManySpend2.AspisPublication.Publication Sub Bytes State Unit)
    (hC : CtxInClass (pageOutBudget b) C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest (pageOutBudget b) (toModel (Witness := ManySpend.Witness F) pubOf adm C) ⊆ dom) :
    let b' := pageOutBudget b
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    let C' := toModel (Witness := ManySpend.Witness F) pubOf adm C
    lawB.mass (fun d =>
      BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
        (realNtot b') (logReads (realLog RP Env () C' d), ()) ∨
      CircleStepHit (logReads (realLog RP Env () C' d))) ≤
      walletRareEventBound b := by
  dsimp only
  let b' := pageOutBudget b
  have hC' : InClass b' (toModel (Witness := ManySpend.Witness F) pubOf adm C) :=
    inClass_toModel pubOf adm b' C hC
  exact real_rare_union_mass_sq rows fallback entry side initial simInitial cost charges
    serialize exposed D parse pad rest b' dom (toModel (Witness := ManySpend.Witness F) pubOf adm C)
    hC' hdom (realNsq b')
    (fun d _ H => realLog_squeeze_le rows fallback entry side initial simInitial cost charges
      serialize exposed D parse b' (toModel (Witness := ManySpend.Witness F) pubOf adm C) hC' d H)

/-! ## 2. Local Combiners & Per-Permutation Bound -/

private theorem law_mass_or_le_local {T : Type} (L : HonestCall.Law T) (P Q : T → Prop) :
    L.mass (fun x => P x ∨ Q x) ≤ L.mass P + L.mass Q := by
  rw [mass_expectation, mass_expectation, mass_expectation, ← expectation_add]
  refine expectation_mono L _ _ (fun x => ?_)
  unfold PTOP.T1AssemblyPivot.indicator
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

private theorem law_mass_or3_le_local {T : Type} (L : HonestCall.Law T) (P Q R : T → Prop) :
    L.mass (fun x => P x ∨ Q x ∨ R x) ≤ L.mass P + L.mass Q + L.mass R := by
  have h1 := law_mass_or_le_local L P (fun x => Q x ∨ R x)
  have h2 := law_mass_or_le_local L Q R
  linarith

private theorem law_mass_mono_local {T : Type} (L : HonestCall.Law T) (P Q : T → Prop)
    (h : ∀ x, P x → Q x) : L.mass P ≤ L.mass Q := by
  rw [mass_expectation, mass_expectation]
  refine expectation_mono L _ _ (fun x => ?_)
  unfold PTOP.T1AssemblyPivot.indicator
  by_cases hp : P x
  · simp [hp, h x hp]
  · simp only [hp, ↓reduceIte]; split_ifs <;> norm_num

private theorem law_mass_nonneg_local {T : Type} (L : HonestCall.Law T) (P : T → Prop) :
    0 ≤ L.mass P := by
  rw [mass_expectation, ← expectation_const L 0]
  refine expectation_mono L _ _ (fun x => ?_)
  unfold PTOP.T1AssemblyPivot.indicator; split_ifs <;> norm_num

private theorem mean_mul_local {α : Type} [Fintype α] [Nonempty α] (w : ℚ) (f : α → ℚ) :
    mean (fun a => w * f a) = w * mean f := by
  unfold mean; rw [← Finset.mul_sum, mul_div_assoc]

private theorem mean_add_local {α : Type} [Fintype α] [Nonempty α] (f g : α → ℚ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  unfold mean; rw [Finset.sum_add_distrib, add_div]

private theorem mean_zero_local {α : Type} [Fintype α] [Nonempty α] :
    mean (fun _ : α => (0 : ℚ)) = 0 := by
  unfold mean; simp

private theorem list_sum_map_mean_local {T α : Type} [Fintype α] [Nonempty α] :
    ∀ (l : List (T × ℚ)) (f : T → α → ℚ),
      (l.map fun p => p.2 * mean (f p.1)).sum =
        mean (fun a => (l.map fun p => p.2 * f p.1 a).sum)
  | [], _ => by simp [mean_zero_local]
  | (x, w) :: rest, f => by
      simp only [List.map_cons, List.sum_cons]
      rw [list_sum_map_mean_local rest f, ← mean_mul_local, ← mean_add_local]

private theorem tableLawExp_mean_comm_local {T α : Type} [Fintype α] [Nonempty α]
    (L : HonestCall.Law T) (f : T → α → ℚ) :
    tableLawExp L (fun x => mean (f x)) = mean (fun a => tableLawExp L (fun x => f x a)) :=
  list_sum_map_mean_local L.weights f

private theorem list_sum_map_add_local {T : Type} :
    ∀ (l : List (T × ℚ)) (f g : T → ℚ),
      (l.map fun p => p.2 * (f p.1 + g p.1)).sum =
        (l.map fun p => p.2 * f p.1).sum + (l.map fun p => p.2 * g p.1).sum
  | [], _, _ => by simp
  | (x, w) :: rest, f, g => by
      simp only [List.map_cons, List.sum_cons]
      rw [list_sum_map_add_local rest f g]
      ring

private theorem tableLawExp_add_local {T : Type} (L : HonestCall.Law T) (f g : T → ℚ) :
    tableLawExp L (fun x => f x + g x) = tableLawExp L f + tableLawExp L g :=
  list_sum_map_add_local L.weights f g

private theorem inlineFree_ctxToOwn_local {Public W Request Publication Sub Q A Ctx : Type}
    (contextStep : Ctx → Ctx → Ctx)
    (own : Nat → Ctx → Public → W → HonestCall.Program Q A (Reply Publication)) :
    ∀ (C : CtxCampaign Public Request Publication Sub Q A Ctx) (c : Ctx) (o : Nat),
      inlineFree contextStep own (ctxToOwn C) c o = C
  | .stop _, _, _ => rfl
  | .ask q next, c, o => by
      simp only [ctxToOwn, inlineFree]; congr 1; funext a
      exact inlineFree_ctxToOwn_local contextStep own (next a) c o
  | .call r deliver next, c, o => by
      simp only [ctxToOwn, inlineFree]; congr 1; funext y
      exact inlineFree_ctxToOwn_local contextStep own (next y) c o
  | .submit code next, c, o => by
      simp only [ctxToOwn, inlineFree]; congr 1; funext v
      exact inlineFree_ctxToOwn_local contextStep own (next v) c o
  | .advance prop next, c, o => by
      simp only [ctxToOwn, inlineFree]; congr 1
      exact inlineFree_ctxToOwn_local contextStep own next (contextStep c prop) o

private theorem not_idxRedirectContract_fnLog_of_false_local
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
    (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (d : HonestCall.Draw Unit Bytes State Seed) :
    ¬ IdxRedirectContract realSourceParser
        (fnLog publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own initial () C d) := by
  have hno : ∀ (C0 : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
      (st : Store) (i j o : Nat) (pub : WireI),
      (.verdict pub true) ∉ visible
        ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d
          C0 () st i j o).run d.oracle).2 := by
    intro C0
    induction C0 with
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
  exact hno C initial 0 0 0 pub (List.mem_iff_getElem?.mpr ⟨k, hk⟩)

private theorem pageout2_pmb_imp_union {W : Type} {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu mu_s : PC50 → ℚ} {nu nu_s : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (side_s : Multi.ScheduleSide rows fallback entry mu_s nu_s 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : AspisRRPage.RplWire → List Bytes)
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
    dsimp only [Cmod_s]; rw [hCctxEq]; exact hsel
  · right; left; left
    have hreq : fnModelReadPairs rows fallback entry serialize D d0 own d A' initial.nonces 0 0 =
        logReads (realLog RP_s Env () Cmod_s d) := by
      dsimp only [Cmod_s, realLog]; rw [hCctxEq]; exact hbr.1
    rw [← hreq]; exact hCollM
  · right; left; right
    have hreq : fnModelReadPairs rows fallback entry serialize D d0 own d A' initial.nonces 0 0 =
        logReads (realLog RP_s Env () Cmod_s d) := by
      dsimp only [Cmod_s, realLog]; rw [hCctxEq]; exact hbr.1
    rw [← hreq]; exact hCircM


private theorem pageout2_per_perm_bound_7 (shared : Bool) {W UA : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length) (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input) (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u0 : UA)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hrowsTag : ∀ j : Fin schedule.length, (compiledRows schedule j).publicInput.tag = 2)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100) (hc : b.calls ≤ 2 ^ 20)
    (hA : OwnInClass own b A)
    (hdom :
      let rows := compiledRows schedule
      let serialize := payloadSerializer compactProofVecOfPublication
      let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
      let A' := pageOutMaskWrap2 (walletPostProg7Map) schedule fallback RP.base.allowed RP.base.allowedDecidable
        rngCap aC ioOk ioNext A 0 u0
      idxTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
        D d0 pad rest own (pageOutBudget b) A' ⊆ dom)
    (s : Equiv.Perm State) :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let A' := pageOutMaskWrap2 (walletPostProg7Map) schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap aC ioOk ioNext A 0 u0
    let PMB := PureModelBad rows fallback entry side initial simInitial cost charges serialize exposed
      D d0 own (pageOutBudget b) A'
    (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
      (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass PMB ≤
    B_pageout2_base b (if shared then 1 else schedule.length) (initial.nonces.length + simInitial.nonces.length) +
    ((7 * b.calls : Nat) : ℚ) * capMax +
    walletRareEventBound b +
    1 / (2 : ℚ) ^ 126 +
    (b.calls : ℚ) * KpolePageOut b +
    (let side_s := sideTag side s
     let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
     let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
     let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
     let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
     let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
     let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
     let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
     ((35 * b.calls : Nat) : ℚ) * capMax *
       lawB_s.mass (fun d => ProgrammingFailure (simJournal RPL_s Env () Cmod_s d)) +
     mean (fun c' : Bank.Coins =>
       witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
         (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
           (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
  intro rows serialize RP A' PMB
  let b' := pageOutBudget b
  let side_s := sideTag side s
  let RP_s := MultiTable.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
  let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
  let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
  let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
  let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
  let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
  let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
  have hA' : OwnInClass own b' A' :=
    pageOutMaskWrap2_inClass (walletPostProg7Map) schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap aC ioOk ioNext own b A 0 u0 hA
  have hdom_s :
      rrTableCarrier rows fallback entry side_s initial simInitial cost charges serialize exposed
        D rustParser pad rest b' Cmod_s ⊆ dom := fun x hx =>
    hdom (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩)
  have hCctx_s : CtxInClass b' Cctx_s :=
    ctxCampBounded_inlineFree (fun _ _ => ()) ownTriv A_s b'.work b'.submissions b'.calls () 0
      (untag_inClass (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own ownTriv b' () A' hA')
  have hCmod_s : InClass b' Cmod_s := inClass_toModel (pubOf d0) adm b' Cctx_s hCctx_s
  have hEqTag :
      lawB_s.mass (fun d => PMB d ∧ ∀ i < b.calls,
        TaggedCoins (fun x => (tag s x).val) (d.samplerCoins i).realCoins) =
      lawB_s.mass PMB :=
    (lawInd_mass_eq_of_tagged (MultiTable.protocols rows) dom b.calls rest s wallet_product
      PMB (fun d => PMB d ∧ ∀ i < b.calls,
        TaggedCoins (fun x => (tag s x).val) (d.samplerCoins i).realCoins)
      (fun d htag => ⟨fun h => ⟨h, htag⟩, fun h => h.1⟩)).symm
  have hPMB_le : lawB_s.mass PMB ≤ lawB_s.mass (fun d =>
      RedirectContract RP_s.base realSourceParser (realLog RP_s Env () Cmod_s d) ∨
      (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b')
        (logReads (realLog RP_s Env () Cmod_s d), ()) ∨
       CircleStepHit (logReads (realLog RP_s Env () Cmod_s d))) ∨
      ∃ kF : Fin b.calls,
        TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
          Env Cmod_s kF d) := by
    rw [← hEqTag]
    refine law_mass_mono_local lawB_s _ _ (fun d ⟨hPMBd, htag⟩ =>
      pageout2_pmb_imp_union rows fallback entry side side_s initial simInitial cost charges
        serialize exposed D d0 own b' A' hA' (fun x => (tag s x).val) d hPMBd htag)
  have hunion := law_mass_or3_le_local lawB_s
    (fun d => RedirectContract RP_s.base realSourceParser (realLog RP_s Env () Cmod_s d))
    (fun d =>
      BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b')
        (logReads (realLog RP_s Env () Cmod_s d), ()) ∨
      CircleStepHit (logReads (realLog RP_s Env () Cmod_s d)))
    (fun d => ∃ kF : Fin b.calls,
      TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
        Env Cmod_s kF d)
  have hModel := AspisE2E.F2Morning.redirect_resistance_table_wallet_7_route shared rows fallback entry side_s
    initial simInitial cost charges serialize exposed D rustParser pad x0
    (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok)
    (1 / (2 : ℚ) ^ 126) (by positivity)
    (extFast_avgDominates (ManySpend.RplPrem.toInput rustParser) D interp hok)
    rest b dom Cmod_s
    distinct hrowsTag hw hs hc hCmod_s
    (fun d _ => callerFreshLiveBelow_pageOutMaskWrap2 rows fallback entry side_s initial simInitial
      cost charges serialize exposed D rustParser (walletPostProg7Map) 42
      (fun c w H S => walletPostProg7_freshNonDead_le_42 c.payment c.compiled w H S)
      schedule fallback RP.base.allowed RP.base.allowedDecidable rngCap aC ioOk ioNext own
      (fun x => (tag s x).val) (pubOf d0) adm b u0 A hA d)
    (fun d _ H hNoPF => callerFreshLive_pageOutMaskWrap2_7_of_no_pf
      schedule fallback entry distinct side_s initial simInitial cost charges exposed D rustParser
      rngCap aC ioOk ioNext own (fun x => (tag s x).val) (pubOf d0) adm b u0 A hA d H hNoPF)
    hdom_s
  have hRare := real_rare_union_mass_wallet rows fallback entry side_s initial simInitial
    cost charges serialize exposed D rustParser pad rest b dom (pubOf d0) adm Cctx_s
    hCctx_s hdom_s
  have hPole := tablePole_union_mass_le rows fallback entry distinct side_s initial simInitial
    cost charges serialize exposed D rustParser pad rest b' dom Cmod_s hCmod_s hdom_s
  unfold B_pageout2_explicit at hModel
  have hPole' :
      lawB_s.mass (fun d => ∃ kF : Fin b.calls,
        TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
          Env Cmod_s kF d) ≤ (b.calls : ℚ) * KpolePageOut b := hPole
  have hsum := le_trans hPMB_le (le_trans hunion (add_le_add (add_le_add hModel hRare) hPole'))
  linarith
private theorem pageout2_compiledRows_hsuff
    (schedule : List CompiledPayment)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch) :
    ∀ (j : Fin schedule.length) (ch : PublicChallenges7),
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
        (compiledRows schedule j).wallet.history).publicCheck ch = true := by
  intro j ch htgCh hg4Ch
  have htg' : realModelTraceGuard ch = true := by
    have hEq : (compiledRows schedule j).protocol.traceGuard = realModelTraceGuard := htg j
    simpa [hEq] using htgCh
  have hg4' : realModelGuard4 ch = true ∧ realModelNonDegenerateCheck ch = true := by
    have hEq : (compiledRows schedule j).protocol.guard4 =
        fun c => realModelGuard4 c && realModelNonDegenerateCheck c := hg4 j
    have hboth : (realModelGuard4 ch && realModelNonDegenerateCheck ch) = true := by
      simpa [hEq] using hg4Ch
    exact Bool.and_eq_true_iff.mp hboth
  exact quickSufficient_real_uncond schedule (schedule[j.val]'j.isLt) (List.getElem_mem j.isLt)
    (compiledRows schedule j).witness (compiledRows schedule j).publicInput
    (compiledRows schedule j).wallet.history ch htg' hg4'.1 hg4'.2

/-! ## 3. Parameterized `kLive` Headlines (`*_of_kLive`) -/


theorem redirect_resistance_wallet7_table_raw_route (shared : Bool) {S UA W : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    -- Prover stdlib rows (no PlatformWord64; no AtomicCounter*; no ProgressSink*; no mapId/mapRow/hmapQ/hmap)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A_avail k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A_avail k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Fin b.calls → State)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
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
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier (compiledRows schedule) fallback entry side initial simInitial
      cost charges (payloadSerializer compactProofVecOfPublication) exposed D d0 pad rest own
      (pageOutBudget b)
      (pageOutMaskWrap2 (walletPostProg7Map) schedule fallback
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowed
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowedDecidable
        rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)) ⊆ dom) :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let A' := pageOutMaskWrap2 (walletPostProg7Map) schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)
    let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls rest base program
    lawPage.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fwallet schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
      walletExplicitError7 b (if shared then 1 else schedule.length) (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        ((35 * b.calls : Nat) : ℚ) * capMax *
          lawB_s.mass (fun d => ProgrammingFailure (simJournal RPL_s Env () Cmod_s d))) +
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
  intro rows serialize RP A' lawPage
  let b' := pageOutBudget b
  let wallet := PublicCampaign.walletLaw walletMu walletNu side.keys
  let PMB := PureModelBad rows fallback entry side initial simInitial cost charges serialize exposed
    D d0 own b' A'
  have hA' : OwnInClass own b' A' :=
    pageOutMaskWrap2_inClass (walletPostProg7Map) schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext own b A 0 (availState s0) hA
  have hPMB_rc : ∀ d1 d2 : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows),
      d1.oracle = d2.oracle →
      d1.ownCoins = d2.ownCoins →
      (∀ i : Fin b.calls, (d1.samplerCoins i.val).realCoins = (d2.samplerCoins i.val).realCoins) →
      (∀ i : Fin b.calls, (d1.codeCoins i.val).realCoins = (d2.codeCoins i.val).realCoins) →
      (PMB d1 ↔ PMB d2) := by
    intro d1 d2 hor_eq _ hrc _
    have hcongr := fnModel_congr_reads rows fallback entry side initial simInitial
      cost charges serialize exposed D d0 own d1 d2 A' b'.work b'.submissions b'.calls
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
  have hperm := lawInd_mass_wallet_le_permMean_tag (MultiTable.protocols rows) dom b.calls rest PMB hPMB_rc
  have hper_s := pageout2_per_perm_bound_7 shared schedule fallback entry distinct
    side initial simInitial cost charges exposed D d0 pad x0 interp hok rest own
    rngCap (aCap A_avail) ioOk ioNext (availState s0) b dom A hrowsTag hw hs hc hA hdom
  have hmean :
      permMean (fun s : Equiv.Perm State =>
        (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
          (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass PMB) ≤
      B_pageout2_base b (if shared then 1 else schedule.length) (initial.nonces.length + simInitial.nonces.length) +
      ((7 * b.calls : Nat) : ℚ) * capMax +
      walletRareEventBound b +
      1 / (2 : ℚ) ^ 126 +
      (b.calls : ℚ) * KpolePageOut b +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        ((35 * b.calls : Nat) : ℚ) * capMax *
          lawB_s.mass (fun d => ProgrammingFailure (simJournal RPL_s Env () Cmod_s d))) +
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
    rw [permMean_add, permMean_const, permMean_add, ← add_assoc] at h1
    exact h1
  have hnn_hop : (0 : ℚ) ≤ pageKeyHopBoundPageOut b := by
    unfold pageKeyHopBoundPageOut pageKeyHopBound
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> positivity
  have hnn_fresh : (0 : ℚ) ≤ pageStoreFreshBound b (seen s0).card := by
    unfold pageStoreFreshBound; positivity
  have hnn_nz : (0 : ℚ) ≤ pageNonZeroExtra b.calls := by
    unfold pageNonZeroExtra; positivity
  have hnn_err : (0 : ℚ) ≤ (b.calls : ℚ) / (2 : ℚ) ^ 190 := by positivity
  have herr_le : 1 / (2 : ℚ) ^ 126 + errIdx b.calls ≤ 1 / (2 : ℚ) ^ 126 + (b.calls : ℚ) / (2 : ℚ) ^ 190 :=
    idx_closed_error_le b.calls hc
  have hnn_errIdx : (0 : ℚ) ≤ errIdx b.calls := by unfold errIdx; positivity
  by_cases hBox : ClaimsBoxOK
  · let CombEv : (Bytes → State) × (Fin b.calls → Fin 8 → State) × (Fin b.calls → PC50) → Prop :=
      fun x => ¬ KeysFresh (seen s0) x.2.1 ∨ ¬ AllBatchNonZeroTape0 x.2.1 x.2.2 ∨
        PMB (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest x.1 x.2.1 x.2.2)
    have hstep1 :
        lawPage.mass (fun d => IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet schedule fallback stStore avail failure dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
        (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv := by
      unfold lawPage uploadLawInd
      rw [mass_expectation, mass_expectation, expectation_push]
      refine expectation_mono _ _ _ (fun ⟨H, K, rc⟩ => ?_)
      unfold PTOP.T1AssemblyPivot.indicator
      by_cases hbad : IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet schedule fallback stStore avail failure dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A
            (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc))
      · have hcomb : CombEv (H, K, rc) := by
          by_cases hkf : KeysFresh (seen s0) K
          · by_cases hnz : AllBatchNonZeroTape0 K rc
            · right; right
              have hall := (fnLog_wallet_redirect_iff_allSlots_of_keysFresh_nz (walletPostProg7Map)
          (fun c w H => evalProgram_walletPostProg7 c.payment c.compiled w H)
          (fun c w H => queries_walletPostProg7_le c.payment c.compiled w H)
                schedule fallback entry distinct stStore seen availState ioOk ioNext wc
                contents_exact reserve72 hco htz 
                hrange sortTotal sortAdopted dedupTotal dedupAdopted
                intoIter zRow hrev htry_arr
                guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
                A_avail hA_avail haw hae returned htg hg4 rngCap avail havBelow havFail failure dupAbort
                side initial simInitial hinitEmpty cost charges exposed d0 rustVerdict own rest dom
                b s0 A hA H K rc hkf hnz).mp hbad
              exact fnLog_allSlots_rust_imp_pureModelBad rows fallback entry distinct side initial simInitial
                cost charges serialize exposed D d0 own ContractAny
                ContractReserve hBox hearly hsuff b' A' hA'
                (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc) hall
            · right; left; exact hnz
          · left; exact hkf
        simp [hbad, hcomb]
      · simp only [hbad, ↓reduceIte]; split_ifs <;> norm_num
    let Fcomb : (Bytes → State) → (Fin b.calls → Fin 8 → State) → (Fin b.calls → PC50) → Bool :=
      fun H K rc => decide (CombEv (H, K, rc))
    let Qcomb : (Bytes → State) → (Fin b.calls → Fin 8 → State) → (Fin b.calls → PC50) → List Bytes :=
      fun H K rc =>
        (fnModelReadPairs rows fallback entry serialize D d0 own
          (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc)
          A' initial.nonces 0 0).map Prod.fst
    have hhop_dist := FixKeys.rom_upload_keys_game_hop_total
      dom rest.outside base program (tapeLaw wallet b.calls)
      Fcomb Fcomb Qcomb (realNtot b')
      (fun _ _ _ _ => rfl)
      (fun H1 H2 K rc hagree => by
        have hcongr := fnModel_congr_reads rows fallback entry side initial simInitial
          cost charges serialize exposed D d0 own
          (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H1 K rc)
          (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H2 K rc)
          A' b'.work b'.submissions b'.calls initial.nonces 0 0 0 hA'
          (fun t ht => by
            rw [Nat.zero_add]
            have ht' : t < b.calls := ht
            rw [drawWithUploadKeys_samplerCoins_realCoins _ _ _ _ _ _ _ t ht',
                drawWithUploadKeys_samplerCoins_realCoins _ _ _ _ _ _ _ t ht'])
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
          b'.work b'.submissions b'.calls initial.nonces 0 0 hA')
      (fun b => b = true)
    have hstep2 :
        (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv ≤
        (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv +
          pageKeyHopBoundPageOut b := by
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
          pageKeyHopBoundPageOut b := by
        unfold distributionDistance at hhop_dist
        unfold pageKeyHopBoundPageOut pageKeyHopBound
        exact hhop_dist
      have habs :
          (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv -
          (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv ≤
          pageKeyHopBoundPageOut b :=
        (le_max_left _ _).trans hhop_dist'
      linarith
    have hstep3 :
        (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv ≤
        pageStoreFreshBound b (seen s0).card + pageNonZeroExtra b.calls +
        (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet).mass PMB := by
      have hor := law_mass_or3_le_local
        (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls))
        (fun x => ¬ KeysFresh (seen s0) x.2.1)
        (fun x => ¬ AllBatchNonZeroTape0 x.2.1 x.2.2)
        (fun x => PMB (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest x.1 x.2.1 x.2.2))
      have hfresh_le := not_keysFresh_uploadIdealLaw_le (n := b.calls) dom rest.outside
        (tapeLaw wallet b.calls) (seen s0)
      have hnz_le := not_allBatchNonZeroTape0_uploadIdealLaw_le (n := b.calls) dom rest.outside
      have hideal_law := uploadIdealLaw_mass_eq_lawInd (MultiTable.protocols rows) dom b.calls rest
        PMB hPMB_rc
      unfold pageStoreFreshBound pageNonZeroExtra
      linarith
    unfold walletExplicitError7 walletExplicitError
    linarith
  · have hzero : lawPage.mass (fun d => IdxRedirectContract realSourceParser
        (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fwallet schedule fallback stStore avail failure dupAbort)
          (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) = 0 := by
      rw [mass_expectation]
      have h0 : ∀ d, PTOP.T1AssemblyPivot.indicator (IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet schedule fallback stStore avail failure dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) = 0 := by
        intro d
        unfold PTOP.T1AssemblyPivot.indicator
        rw [if_neg (not_idxRedirectContract_fnLog_of_false_local RP.base.publicOf RP.base.allowed
          RP.base.allowedDecidable (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fwallet schedule fallback stStore avail failure dupAbort) (pubOfIdx d0)
          rustVerdict (fun H c => rustVerdict_false_of_not_claimsBoxOK hBox c H)
          own (0, s0) A d)]
      simp_rw [h0]
      exact expectation_const lawPage 0
    have hnn_pmb : (0 : ℚ) ≤
        (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet).mass PMB :=
      law_mass_nonneg_local _ _
    rw [hzero]
    unfold walletExplicitError7 walletExplicitError
    linarith


theorem redirect_resistance_wallet7_table_route (shared : Bool) {S UA W : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    -- Prover stdlib rows (no PlatformWord64; no AtomicCounter*; no ProgressSink*; no mapId/mapRow/hmapQ/hmap)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A_avail k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A_avail k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Fin b.calls → State)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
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
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier (compiledRows schedule) fallback entry side initial simInitial
      cost charges (payloadSerializer compactProofVecOfPublication) exposed D d0 pad rest own
      (pageOutBudget b)
      (pageOutMaskWrap2 (walletPostProg7Map) schedule fallback
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowed
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowedDecidable
        rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)) ⊆ dom)
        :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let A' := pageOutMaskWrap2 (walletPostProg7Map) schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)
    let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls rest base program
    lawPage.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fwallet schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
      walletExplicitError7 b (if shared then 1 else schedule.length) (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) +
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
  intro rows serialize RP A' lawPage
  have hraw := redirect_resistance_wallet7_table_raw_route shared schedule fallback entry distinct
    stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact
    reserve72 hco htz hrange sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter zRow hrev htry_arr
    guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc
    havail8 A_avail hA_avail haw hae returned htg hg4 rngCap avail havBelow havFail failure dupAbort
    side initial simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok rest own b dom
    base program A ContractAny ContractReserve
    hrowsTag hearly hsuff hw hs hc hA hdom
  have hpf_le :
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        ((35 * b.calls : Nat) : ℚ) * capMax *
          lawB_s.mass (fun d => ProgrammingFailure (simJournal RPL_s Env () Cmod_s d))) ≤
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) := by
    have hA' : OwnInClass own (pageOutBudget b) A' :=
      pageOutMaskWrap2_inClass (walletPostProg7Map) schedule fallback RP.base.allowed RP.base.allowedDecidable
        rngCap (aCap A_avail) ioOk ioNext own b A 0 (availState s0) hA
    have hpt : ∀ s : Equiv.Perm State,
        (let side_s := sideTag side s
         let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
         let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
         let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
         let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
         let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
         let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
         let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
         ((35 * b.calls : Nat) : ℚ) * capMax *
           lawB_s.mass (fun d => ProgrammingFailure (simJournal RPL_s Env () Cmod_s d))) ≤
        ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) := fun s => by
      dsimp only
      let b' := pageOutBudget b
      let side_s := sideTag side s
      let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
      let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
      let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
      have hdom_s :
          rrTableCarrier rows fallback entry side_s initial simInitial cost charges serialize exposed
            D rustParser pad rest b' Cmod_s ⊆ dom := fun x hx =>
        hdom (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩)
      have hCctx_s : CtxInClass b' Cctx_s :=
        ctxCampBounded_inlineFree (fun _ _ => ()) ownTriv A_s b'.work b'.submissions b'.calls () 0
          (untag_inClass (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own ownTriv b' () A' hA')
      have hCmod_s : InClass b' Cmod_s := inClass_toModel (pubOf d0) adm b' Cctx_s hCctx_s
      have hpf_s := AspisRR.PfMass.pfMass_table_bound rows fallback entry side_s initial simInitial
        cost charges serialize exposed D rustParser pad rest b' dom Cmod_s
        hw hs hc hCmod_s hdom_s
      exact mul_le_mul_of_nonneg_left hpf_s (mul_nonneg (Nat.cast_nonneg _) capMax_nonneg)
    have hm := permMean_mono hpt
    rw [permMean_const] at hm
    exact hm
  linarith

theorem redirect_resistance_wallet7_compiled_route (shared : Bool) {S UA W : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A_avail k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (hmu : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.mu = walletMu)
    (hnu : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.nu = walletNu)
    (hearly : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A_avail k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Fin b.calls → State)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier (compiledRows schedule) fallback entry
      (finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
        walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
      initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
      D d0 pad rest own (pageOutBudget b)
      (pageOutMaskWrap2 (walletPostProg7Map) schedule fallback
        (MultiTable.provider (compiledRows schedule) fallback entry
          (finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
            walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
          initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowed
        (MultiTable.provider (compiledRows schedule) fallback entry
          (finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
            walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
          initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowedDecidable
        rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)) ⊆ dom)
        :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
      walletMu walletNu hmu hnu wallet_product 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let A' := pageOutMaskWrap2 (walletPostProg7Map) schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)
    let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls rest base program
    lawPage.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fwallet schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
      walletExplicitError7 b (if shared then 1 else schedule.length) (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) +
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
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) :=
  redirect_resistance_wallet7_table_route shared
    schedule fallback entry distinct
    stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact
    reserve72 hco htz hrange sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter zRow hrev htry_arr
    guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc
    havail8 A_avail hA_avail haw hae returned htg hg4 rngCap avail havBelow havFail failure dupAbort
    (finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
      walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
    initial simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok rest own b dom
    base program A ContractAny ContractReserve
    (compiledRows_publicInput_tag schedule) hearly (pageout2_compiledRows_hsuff schedule htg hg4)
    hw hs hc hA hdom


theorem redirect_resistance_wallet7_averaged_public_aux_route (shared : Bool) {I S UA W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (k : Fin 8),
      (((sched i)[j.val]'j.isLt).effects.data k.val).available = A_avail k.val)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ idx (k : Fin 8), k.val < rngCap idx → avail idx k 0 = A_avail k.val 0)
    (havFail : ∀ idx (h : rngCap idx < 8), avail idx ⟨rngCap idx, h⟩ 0 = false)
    (failure : I → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (camp : List TypedPublic → Aux → OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : I → Fin b.calls → State)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) m k,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) q,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.earlyGuard = realModelEarlyGuard ∧
      ((sched i)[j.val]'j.isLt).effects.traceGuard = realModelTraceGuard ∧
      ((sched i)[j.val]'j.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b (camp (publicSchedule (sched i)) (aux i)))
    (hdom : ∀ i (hi : i ∈ Phi.weights.map Prod.fst),
      let rows := compiledRows (sched i)
      let fb := fixedFallback (sched i).length (hnonempty i)
      let en := fixedEntry (sched i).length (hnonempty i)
      let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
        (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
      let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed
      idxTableCarrier rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed D d0 pad (rest i)
        (own (publicSchedule (sched i)) (aux i)) (pageOutBudget b)
        (pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
          rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)) ⊆ dom)
        :
    let serialize := payloadSerializer compactProofVecOfPublication
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls (rest i) (base i) (program i)
        lawPage.mass (fun d => IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            (camp (publicSchedule (sched i)) (aux i)) d))
      else 0) ≤
      tableLawExp Phi (fun i =>
        walletExplicitError7 b (if shared then 1 else (sched i).length) (initial.nonces.length + simInitial.nonces.length)
          (seen s0).card) +
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) +
      permMean (fun s : Equiv.Perm State =>
        mean (fun c' : Bank.Coins =>
          tableLawExp Phi (fun i =>
            if hi : i ∈ Phi.weights.map Prod.fst then
              let rows := compiledRows (sched i)
              let fb := fixedFallback (sched i).length (hnonempty i)
              let en := fixedEntry (sched i).length (hnonempty i)
              let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
                platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
                (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
              let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
              let side_s := sideTag side0 s
              let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
              let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
              let A' := pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
                rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
              let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
                (own (publicSchedule (sched i)) (aux i)) () A'
              let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
              let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
              let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
              let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
              witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
                (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
                  (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))
            else 0))) := by
  intro serialize
  have hpt : ∀ i ∈ Phi.weights.map Prod.fst,
      (if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls (rest i) (base i) (program i)
        lawPage.mass (fun d => IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            (camp (publicSchedule (sched i)) (aux i)) d))
      else 0) ≤
      (walletExplicitError7 b (if shared then 1 else (sched i).length) (initial.nonces.length + simInitial.nonces.length)
        (seen s0).card +
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b)) +
      permMean (fun s : Equiv.Perm State =>
        mean (fun c' : Bank.Coins =>
          if hi : i ∈ Phi.weights.map Prod.fst then
            let rows := compiledRows (sched i)
            let fb := fixedFallback (sched i).length (hnonempty i)
            let en := fixedEntry (sched i).length (hnonempty i)
            let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
              platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
              (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
            let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
            let side_s := sideTag side0 s
            let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
            let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
            let A' := pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
              rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
            let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
              (own (publicSchedule (sched i)) (aux i)) () A'
            let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
            let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
            let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
            let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
            witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
              (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
                (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))
          else 0)) := by
    intro i hi
    simp only [dite_eq_left hi]
    exact redirect_resistance_wallet7_compiled_route shared
      (sched i) (fixedFallback (sched i).length (hnonempty i))
      (fixedEntry (sched i).length (hnonempty i)) (hdistinct i hi)
      stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact
      reserve72 hco htz hrange sortTotal sortAdopted
      dedupTotal dedupAdopted intoIter zRow hrev htry_arr 
      guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32
      hAlloc57 halloc havail8 A_avail (hA_avail i hi) (hwt i hi) (het i hi) (hreturned i hi)
      (hmu i hi) (hnu i hi) (fun j => (hguards i hi j).1) (fun j => (hguards i hi j).2.1)
      (fun j => (hguards i hi j).2.2) rngCap avail havBelow havFail (failure i) dupAbort
      initial simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok (rest i)
      (own (publicSchedule (sched i)) (aux i)) b dom (base i) (program i)
      (camp (publicSchedule (sched i)) (aux i)) ContractAny
        ContractReserve hw hs hc (hC i hi) (hdom i hi)
  have h1 := tableLawExp_mono Phi hpt
  rw [tableLawExp_add_local, tableLawExp_add_local, tableLawExp_permMean_comm] at h1
  have hconst : tableLawExp Phi (fun _ => ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b)) =
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) := expectation_const Phi _
  rw [hconst] at h1
  have h2 :
      permMean (fun s : Equiv.Perm State =>
        tableLawExp Phi (fun i =>
          mean (fun c' : Bank.Coins =>
            if hi : i ∈ Phi.weights.map Prod.fst then
              let rows := compiledRows (sched i)
              let fb := fixedFallback (sched i).length (hnonempty i)
              let en := fixedEntry (sched i).length (hnonempty i)
              let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
                platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
                (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
              let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
              let side_s := sideTag side0 s
              let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
              let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
              let A' := pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
                rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
              let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
                (own (publicSchedule (sched i)) (aux i)) () A'
              let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
              let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
              let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
              let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
              witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
                (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
                  (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))
            else 0))) =
      permMean (fun s : Equiv.Perm State =>
        mean (fun c' : Bank.Coins =>
          tableLawExp Phi (fun i =>
            if hi : i ∈ Phi.weights.map Prod.fst then
              let rows := compiledRows (sched i)
              let fb := fixedFallback (sched i).length (hnonempty i)
              let en := fixedEntry (sched i).length (hnonempty i)
              let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
                platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
                (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
              let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
              let side_s := sideTag side0 s
              let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
              let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
              let A' := pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
                rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
              let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
                (own (publicSchedule (sched i)) (aux i)) () A'
              let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
              let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
              let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
              let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
              witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
                (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
                  (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))
            else 0))) := by
    congr 1; funext s
    exact tableLawExp_mean_comm_local Phi _
  rw [h2] at h1
  exact h1




theorem redirect_resistance_wallet7_table_raw {S UA W : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    -- Prover stdlib rows (no PlatformWord64; no AtomicCounter*; no ProgressSink*; no mapId/mapRow/hmapQ/hmap)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A_avail k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A_avail k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Fin b.calls → State)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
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
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier (compiledRows schedule) fallback entry side initial simInitial
      cost charges (payloadSerializer compactProofVecOfPublication) exposed D d0 pad rest own
      (pageOutBudget b)
      (pageOutMaskWrap2 (walletPostProg7Map) schedule fallback
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowed
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowedDecidable
        rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)) ⊆ dom) :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let A' := pageOutMaskWrap2 (walletPostProg7Map) schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)
    let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls rest base program
    lawPage.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fwallet schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
      walletExplicitError7 b schedule.length (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        ((35 * b.calls : Nat) : ℚ) * capMax *
          lawB_s.mass (fun d => ProgrammingFailure (simJournal RPL_s Env () Cmod_s d))) +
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
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    redirect_resistance_wallet7_table_raw_route false
      schedule fallback entry distinct stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8 A_avail hA_avail haw hae returned htg hg4 rngCap avail havBelow havFail failure dupAbort side initial simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok rest own b dom base program A ContractAny ContractReserve hrowsTag hearly hsuff hw hs hc hA hdom

theorem redirect_resistance_wallet7_table {S UA W : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    -- Prover stdlib rows (no PlatformWord64; no AtomicCounter*; no ProgressSink*; no mapId/mapRow/hmapQ/hmap)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A_avail k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A_avail k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Fin b.calls → State)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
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
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier (compiledRows schedule) fallback entry side initial simInitial
      cost charges (payloadSerializer compactProofVecOfPublication) exposed D d0 pad rest own
      (pageOutBudget b)
      (pageOutMaskWrap2 (walletPostProg7Map) schedule fallback
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowed
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowedDecidable
        rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)) ⊆ dom)
        :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let A' := pageOutMaskWrap2 (walletPostProg7Map) schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)
    let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls rest base program
    lawPage.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fwallet schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
      walletExplicitError7 b schedule.length (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) +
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
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    redirect_resistance_wallet7_table_route false
      schedule fallback entry distinct stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8 A_avail hA_avail haw hae returned htg hg4 rngCap avail havBelow havFail failure dupAbort side initial simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok rest own b dom base program A ContractAny ContractReserve hrowsTag hearly hsuff hw hs hc hA hdom

theorem redirect_resistance_wallet7_compiled {S UA W : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A_avail k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (hmu : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.mu = walletMu)
    (hnu : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.nu = walletNu)
    (hearly : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A_avail k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Fin b.calls → State)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier (compiledRows schedule) fallback entry
      (finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
        walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
      initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
      D d0 pad rest own (pageOutBudget b)
      (pageOutMaskWrap2 (walletPostProg7Map) schedule fallback
        (MultiTable.provider (compiledRows schedule) fallback entry
          (finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
            walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
          initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowed
        (MultiTable.provider (compiledRows schedule) fallback entry
          (finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
            walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
          initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowedDecidable
        rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)) ⊆ dom)
        :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
      walletMu walletNu hmu hnu wallet_product 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let A' := pageOutMaskWrap2 (walletPostProg7Map) schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)
    let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls rest base program
    lawPage.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fwallet schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
      walletExplicitError7 b schedule.length (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) +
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
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    redirect_resistance_wallet7_compiled_route false
      schedule fallback entry distinct stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8 A_avail hA_avail haw hae returned hmu hnu hearly htg hg4 rngCap avail havBelow havFail failure dupAbort initial simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok rest own b dom base program A ContractAny ContractReserve hw hs hc hA hdom

theorem redirect_resistance_wallet7_averaged_public_aux {I S UA W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (k : Fin 8),
      (((sched i)[j.val]'j.isLt).effects.data k.val).available = A_avail k.val)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ idx (k : Fin 8), k.val < rngCap idx → avail idx k 0 = A_avail k.val 0)
    (havFail : ∀ idx (h : rngCap idx < 8), avail idx ⟨rngCap idx, h⟩ 0 = false)
    (failure : I → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (camp : List TypedPublic → Aux → OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : I → Fin b.calls → State)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) m k,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) q,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.earlyGuard = realModelEarlyGuard ∧
      ((sched i)[j.val]'j.isLt).effects.traceGuard = realModelTraceGuard ∧
      ((sched i)[j.val]'j.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b (camp (publicSchedule (sched i)) (aux i)))
    (hdom : ∀ i (hi : i ∈ Phi.weights.map Prod.fst),
      let rows := compiledRows (sched i)
      let fb := fixedFallback (sched i).length (hnonempty i)
      let en := fixedEntry (sched i).length (hnonempty i)
      let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
        (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
      let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed
      idxTableCarrier rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed D d0 pad (rest i)
        (own (publicSchedule (sched i)) (aux i)) (pageOutBudget b)
        (pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
          rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)) ⊆ dom)
        :
    let serialize := payloadSerializer compactProofVecOfPublication
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls (rest i) (base i) (program i)
        lawPage.mass (fun d => IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            (camp (publicSchedule (sched i)) (aux i)) d))
      else 0) ≤
      tableLawExp Phi (fun i =>
        walletExplicitError7 b (sched i).length (initial.nonces.length + simInitial.nonces.length)
          (seen s0).card) +
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) +
      permMean (fun s : Equiv.Perm State =>
        mean (fun c' : Bank.Coins =>
          tableLawExp Phi (fun i =>
            if hi : i ∈ Phi.weights.map Prod.fst then
              let rows := compiledRows (sched i)
              let fb := fixedFallback (sched i).length (hnonempty i)
              let en := fixedEntry (sched i).length (hnonempty i)
              let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
                platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
                (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
              let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
              let side_s := sideTag side0 s
              let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
              let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
              let A' := pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
                rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
              let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
                (own (publicSchedule (sched i)) (aux i)) () A'
              let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
              let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
              let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
              let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
              witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
                (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
                  (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))
            else 0))) := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    redirect_resistance_wallet7_averaged_public_aux_route false
      Phi sched hnonempty aux stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8 A_avail hA_avail rngCap avail havBelow havFail failure dupAbort initial simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok rest own camp b dom base program ContractAny ContractReserve hdistinct hreturned hwt het hmu hnu hguards hw hs hc hC hdom


end AspisRRPageOut3Final7


#check @AspisRRPageOut3Final7.walletExplicitError7
#check @AspisRRPageOut3Final7.redirect_resistance_wallet7_table_raw
#check @AspisRRPageOut3Final7.redirect_resistance_wallet7_table
#check @AspisRRPageOut3Final7.redirect_resistance_wallet7_compiled
#check @AspisRRPageOut3Final7.redirect_resistance_wallet7_averaged_public_aux

#print axioms AspisRRPageOut3Final7.redirect_resistance_wallet7_table_raw
#print axioms AspisRRPageOut3Final7.redirect_resistance_wallet7_table
#print axioms AspisRRPageOut3Final7.redirect_resistance_wallet7_compiled
#print axioms AspisRRPageOut3Final7.redirect_resistance_wallet7_averaged_public_aux
end
