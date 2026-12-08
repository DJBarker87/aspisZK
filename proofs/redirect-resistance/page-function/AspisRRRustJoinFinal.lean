import AspisRRRustJoinCover
import RrFinalM2AllPay

/-! Final Rust-verdict redirect-resistance theorems (abstract table and compiled
table) WITHOUT `hA` and WITHOUT `ClaimsBoxOK`, with the two named error terms
`epsColl` and `epsCircle` as the masses of `CollEvent` and `CircleEvent` under `lawB`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace AspisRR.RustJoin

open Classical
open HonestCall AspisRR.RealCoupling AspisRR.RealStatement AspisRR.BlitzEvent AspisRREnv
open AspisRR.RustGame AspisRRRustCtx
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK)

section Helpers

private theorem sum_ite_nonneg {T : Type} (A : T → Prop) :
    ∀ (w : List (T × ℚ)), (∀ z ∈ w, 0 ≤ z.2) →
      0 ≤ (w.map fun z => @ite ℚ (A z.1) (Classical.propDecidable _) z.2 0).sum
  | [], _ => by simp
  | z :: rest, hnn => by
      have hz : 0 ≤ z.2 := hnn z List.mem_cons_self
      have hrest := sum_ite_nonneg A rest (fun u hu => hnn u (List.mem_cons_of_mem z hu))
      simp only [List.map_cons, List.sum_cons]
      by_cases hA : A z.1 <;> simp [hA] <;> linarith

theorem law_mass_nonneg {T : Type} (law : HonestCall.Law T) (A : T → Prop) :
    0 ≤ law.mass A :=
  sum_ite_nonneg A law.weights law.nonnegative

private theorem sum_ite_eq_zero {T : Type} (A : T → Prop) (h : ∀ x, ¬ A x) :
    ∀ (w : List (T × ℚ)),
      (w.map fun z => @ite ℚ (A z.1) (Classical.propDecidable _) z.2 0).sum = 0
  | [] => rfl
  | z :: rest => by
      simp only [List.map_cons, List.sum_cons, if_neg (h z.1), zero_add]
      exact sum_ite_eq_zero A h rest

theorem law_mass_eq_zero_of_false {T : Type} (law : HonestCall.Law T) (A : T → Prop)
    (h : ∀ x, ¬ A x) :
    law.mass A = 0 :=
  sum_ite_eq_zero A h law.weights

variable {Secrets Public Witness Request Publication Sub Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

private theorem externalReal_no_submitted {R : Type} (origin : Origin) (H : Q → A)
    (p : Program Q A R) :
    ∀ (st : Store) (e : Entry Public Request Publication Q A Ctx),
      e ∈ ((externalReal P origin p st).run H).2 →
      ∀ j pub b, e ≠ .event (.submitted j pub b) := by
  induction p with
  | done _ =>
      intro _ _ he
      simp [externalReal, Trace.run] at he
  | ask q next ih =>
      intro st e he j pub b
      simp only [externalReal, Trace.run, List.mem_cons] at he
      rcases he with rfl | htail
      · intro h; cases h
      · exact ih (H q) (P.observeRead q (H q) st) e htail j pub b

private theorem lift_no_submitted {R : Type} (origin : Origin) (H : Q → A)
    (p : Program Q A R) :
    ∀ (e : Entry Public Request Publication Q A Ctx),
      e ∈ ((HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) origin p).run H).2 →
      ∀ j pub b, e ≠ .event (.submitted j pub b) := by
  intro e he j pub b
  rw [lift_run_eq_progRun] at he
  rcases List.mem_map.mp he with ⟨pair, _, rfl⟩
  intro h; cases h

private theorem checkedCallReal_no_submitted
    (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request) (st : Store) :
    ∀ e ∈ ((checkedCallReal P d i c r st).run d.oracle).2,
      ∀ j pub b, e ≠ .event (.submitted j pub b) := by
  intro e he j pub b
  unfold checkedCallReal at he
  by_cases hallow : @decide (P.allowed c r) (P.allowedDecidable c r) = true
  · simp only [hallow, ↓reduceIte, Trace.run, phaseCall, Provider.honest, run_bind,
      List.append_nil, List.mem_cons, List.mem_append] at he
    rcases he with rfl | rfl | rfl | hs | rfl | hc
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · exact lift_no_submitted (.sampler i) d.oracle _ e hs j pub b
    · intro h; cases h
    · exact lift_no_submitted (.code i) d.oracle _ e hc j pub b
  · simp only [hallow, Bool.false_eq_true, ↓reduceIte, Trace.run, List.mem_cons] at he
    rcases he with rfl | rfl | hnil
    · intro h; cases h
    · intro h; cases h
    · cases hnil

private theorem ctxGame_no_submitted_true
    (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool) (d : Draw Secrets Q A Seed)
    (hfalse : ∀ s, verdict d.oracle s = false)
    (C : CtxCampaign Public Request Publication Sub Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (i j : Nat) (e : Entry Public Request Publication Q A Ctx),
      e ∈ ((ctxGame P contextStep pubOf verdict d C c st i j).run d.oracle).2 →
      ∀ k pub, e ≠ .event (.submitted k pub true) := by
  induction C with
  | stop _ =>
      intro _ _ _ _ _ he
      simp [ctxGame, Trace.run] at he
  | ask q next ih =>
      intro c st i j e he k pub
      simp only [ctxGame, Trace.run, List.mem_cons] at he
      rcases he with rfl | htail
      · intro h; cases h
      · exact ih (d.oracle q) c (P.observeRead q (d.oracle q) st) i j e htail k pub
  | call r deliver next ih =>
      intro c st i j e he k pub
      simp only [ctxGame, run_bind, Trace.run, List.mem_append, List.mem_cons] at he
      rcases he with hcc | rfl | htail
      · exact checkedCallReal_no_submitted P d i c r st e hcc k pub true
      · intro h; cases h
      · exact ih _ c _ (i + 1) j e htail k pub
  | submit code next ih =>
      intro c st i j e he k pub
      simp only [ctxGame, run_bind, Trace.run, List.mem_append, List.mem_cons] at he
      rcases he with hreq | rfl | htail
      · exact externalReal_no_submitted P .requester d.oracle code st e hreq k pub true
      · intro h
        injection h with h1
        injection h1 with _ _ hb
        rw [hfalse] at hb
        exact Bool.noConfusion hb
      · exact ih _ c _ i (j + 1) e htail k pub
  | advance proposed next ih =>
      intro c st i j e he k pub
      simp only [ctxGame, Trace.run, List.mem_cons] at he
      rcases he with rfl | htail
      · intro h; cases h
      · exact ih (contextStep c proposed) st i j e htail k pub

/-- If `verdict d.oracle s = false` for every `s`, then `RedirectContract` cannot hold
on `ctxRealLog`. -/
theorem not_redirectContract_ctxRealLog_of_false {Statement Nullifier : Type}
    (V : PublicParser Public Statement Nullifier)
    (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (c : Ctx) (C : CtxCampaign Public Request Publication Sub Q A Ctx)
    (d : Draw Secrets Q A Seed)
    (hfalse : ∀ s, verdict d.oracle s = false) :
    ¬ RedirectContract P V (ctxRealLog P contextStep pubOf verdict c C d) := by
  rintro ⟨k, pub, _, hvis, _, _, _, _, _⟩
  have hmem_vis : Seen.verdict pub true ∈ visible (ctxRealLog P contextStep pubOf verdict c C d) :=
    List.mem_of_getElem? hvis
  rcases List.mem_filterMap.mp hmem_vis with ⟨e, he_mem, he_vis⟩
  cases e with
  | read o q a =>
      cases o <;> simp [visibleEntry] at he_vis
  | event ev =>
      cases ev with
      | request _ _ _ => simp [visibleEntry] at he_vis
      | checked _ _ _ => simp [visibleEntry] at he_vis
      | samplerStarts _ => simp [visibleEntry] at he_vis
      | codeStarts _ => simp [visibleEntry] at he_vis
      | replyReturned _ _ del => cases del <;> simp [visibleEntry] at he_vis
      | ownReply _ _ => simp [visibleEntry] at he_vis
      | contextChanged _ => simp [visibleEntry] at he_vis
      | submitted j' pub' b' =>
          simp only [visibleEntry, Option.some.injEq, Seen.verdict.injEq] at he_vis
          rcases he_vis with ⟨rfl, rfl⟩
          exact ctxGame_no_submitted_true P contextStep pubOf verdict d hfalse C
            c P.initial 0 0 _ he_mem j' pub' rfl

end Helpers

section NamedErrorTerms

variable {Secrets Public Witness Request Ctx Store SimStore Seed Sample SimSample : Type}

/-- Mass of the single-list Merkle collision event `CollEvent` under `law`. -/
def epsColl {Sub : Type}
    (P : Provider Secrets Public Witness Request ManySpend2.AspisPublication.Publication
      Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness ManySpend2.AspisPublication.Publication Bytes State Ctx Seed)
    (pubOf : Sub → ManySpend2.AspisPublication.Publication) (adm : Sub → Bool)
    (c : Ctx)
    (C : CtxCampaign Public Request ManySpend2.AspisPublication.Publication Sub Bytes State Ctx)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) : ℚ :=
  law.mass (CollEvent P E pubOf adm c C)

/-- Mass of the circle-point coincidence event `CircleEvent` under `law`. -/
def epsCircle
    (P : Provider Secrets Public Witness Request ManySpend2.AspisPublication.Publication
      Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness ManySpend2.AspisPublication.Publication Bytes State Ctx Seed)
    (d0 : Input) (c : Ctx)
    (C : CtxCampaign Public Request ManySpend2.AspisPublication.Publication EntryContext Bytes State Ctx)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) : ℚ :=
  law.mass (CircleEvent P E d0 c C)

end NamedErrorTerms

section AbstractTableFinal

open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.PublicCut ManySpend.PrefixCandidates
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiRplTr
open ManySpend.MultiRpl.RowPred ManySpend.RplCarrier ManySpend.RplBound ManySpend.MultiRplBound
open ManySpend.Rpl.Openings ManySpend.RrFinalM ManySpend.RrFinalM2
open AspisRR.RealWitnessGame AspisRR.RealKSBridge AspisRR.RealDeliveredB AspisRR.RealAssemble
  AspisRR.RealReuseKS AspisRR.BlitzAll7 AspisRR.FixD AspisRR.FixE
open AspisRR.Table AspisRR.TableEnv AspisRR.TableGlue

private abbrev RplWire := ManySpend2.AspisPublication.Publication

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Final abstract-table redirect-resistance theorem for the real Rust verifier
(`rustVerdict`, `adm`, `pubOf d0`, `rustParser`) WITHOUT `hA` and WITHOUT `ClaimsBoxOK`.
The two named error terms `epsColl` and `epsCircle` are the masses under `lawB` of
`CollEvent` and `CircleEvent`. -/
theorem redirect_resistance_rust_table_final_of_dom
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : CtxCampaign AspisRR.Public ManySpend.Request RplWire EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : m ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hC : CtxInClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D rustParser pad rest b (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C) ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser
      (ctxRealLog RP.base Env.contextStep (pubOf d0) rustVerdict () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryC RPL Env realSourceParser () x0
            (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C)
            (AspisRR.BlitzBoundary.extPub (ManySpend.RplPrem.toInput rustParser) D c))) +
      epsColl RP.base Env (pubOf d0) adm () C lawB +
      epsCircle RP.base Env d0 () C lawB := by
  dsimp only
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
  by_cases hBox : ClaimsBoxOK
  · have hSym := redirect_resistance_rust_table_sym_of_dom rows fallback entry side
      initial simInitial cost charges serialize exposed D rustParser pad x0 rest b dom
      (pubOf d0) adm rustVerdict C distinct hrowsTag hpos hw hs hc hm hinit hC hdom
    have hCov : lawB.mass (DisagreeSym RP.base Env (pubOf d0) adm rustVerdict () C) ≤
        epsColl RP.base Env (pubOf d0) adm () C lawB +
        epsCircle RP.base Env d0 () C lawB :=
      law_mass_union_of_imp lawB _ _ _ (fun d hDis =>
        disagreeSym_imp_coll_or_circle RP.base Env D d0
          (modelEnvT_hver (F := F) (MultiTable.Seed rows) D rustParser)
          ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
          hBox () C d hDis)
    linarith
  · have hzero : lawB.mass (fun d => RedirectContract RP.base realSourceParser
        (ctxRealLog RP.base Env.contextStep (pubOf d0) rustVerdict () C d)) = 0 :=
      law_mass_eq_zero_of_false lawB _ (fun d =>
        not_redirectContract_ctxRealLog_of_false RP.base realSourceParser
          Env.contextStep (pubOf d0) rustVerdict () C d
          (fun s => rustVerdict_false_of_not_claimsBoxOK ContractNe hBox s d.oracle))
    have hModel := redirect_resistance_table_of_dom rows fallback entry side
      initial simInitial cost charges serialize exposed D rustParser pad x0 rest b dom
      (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C)
      distinct hrowsTag hpos hw hs hc hm hinit (inClass_toModel (pubOf d0) adm b C hC) hdom
    have hModelNN : 0 ≤ lawB.mass (fun d => RedirectContract RP.base realSourceParser
        (realLog RP Env () (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C) d)) :=
      law_mass_nonneg lawB _
    have hCollNN : 0 ≤ epsColl RP.base Env (pubOf d0) adm () C lawB :=
      law_mass_nonneg lawB _
    have hCircNN : 0 ≤ epsCircle RP.base Env d0 () C lawB :=
      law_mass_nonneg lawB _
    linarith

end AbstractTableFinal

section CompiledTableFinal

open PTOP.R2L PTOP.Satisfier
open V1Close ManySpend ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.RrFinalM2
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.RealStatement AspisRR.RealDeliveredB AspisRR.RealCoupling AspisRR.RealKSBridge
  AspisRR.RealAssemble
open AspisRR.BlitzEvent AspisRR.BlitzBoundary AspisRR.TableEnv AspisRREnv

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private abbrev RplWireC := ManySpend2.AspisPublication.Publication

/-- Final compiled-table redirect-resistance theorem for the real Rust verifier
WITHOUT `hA` and WITHOUT `ClaimsBoxOK`, matching `redirect_resistance_table_compiled_of_dom`. -/
theorem redirect_resistance_rust_table_compiled_final_of_dom
    (schedule : List CompiledPayment)
    (fallback : Fin schedule.length) (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 schedule[i].payment schedule[i].compiled)
    (weights_total : ∀ (i : Fin schedule.length) material key,
      schedule[i].effects.allocateWeights material key = true)
    (evaluation_total : ∀ (i : Fin schedule.length) query,
      schedule[i].effects.allocateEvaluation query = true)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ i : Fin schedule.length, schedule[i].effects.mu = mu)
    (hnu : ∀ i : Fin schedule.length, schedule[i].effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWireC → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : CtxCampaign AspisRR.Public ManySpend.Request RplWireC EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : schedule.length ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hC : CtxInClass b C)
    (hdom : rrTableCarrier (compiledRows schedule) fallback entry
      (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
        trailing returned weights_total evaluation_total
        mu nu hmu hnu walletKeys 0 (le_refl 0))
      initial simInitial cost charges serialize exposed D rustParser pad rest b
      (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C) ⊆ dom) :
    let rows := compiledRows schedule
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      mu nu hmu hnu walletKeys 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser
      (ctxRealLog RP.base Env.contextStep (pubOf d0) rustVerdict () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryC RPL Env realSourceParser () x0
            (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C)
            (extPub (ManySpend.RplPrem.toInput rustParser) D c))) +
      epsColl RP.base Env (pubOf d0) adm () C lawB +
      epsCircle RP.base Env d0 () C lawB :=
  redirect_resistance_rust_table_final_of_dom (compiledRows schedule) fallback entry
    (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      mu nu hmu hnu walletKeys 0 (le_refl 0))
    initial simInitial cost charges serialize exposed D d0 pad x0 rest b dom C
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    distinct (compiledRows_publicInput_tag schedule) hpos hw hs hc hm hinit hC hdom

end CompiledTableFinal

#check @not_redirectContract_ctxRealLog_of_false
#check @redirect_resistance_rust_table_final_of_dom
#check @redirect_resistance_rust_table_compiled_final_of_dom

#print axioms not_redirectContract_ctxRealLog_of_false
#print axioms redirect_resistance_rust_table_final_of_dom
#print axioms redirect_resistance_rust_table_compiled_final_of_dom

end AspisRR.RustJoin
