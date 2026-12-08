import AspisRRRustGameCouple
import RrFinalM2Core
import HistoryInert

/-! Law-level union bound, `ObserveInert` for `MultiTable.provider`, and the
Rust-verdict redirect-resistance corollary of `redirect_resistance_table_of_dom`
with `mass (Disagree ...)` left explicit as a term. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace AspisRR.RustGame

open Classical
open HonestCall AspisRR.RealCoupling AspisRR.RealStatement AspisRR.BlitzEvent AspisRREnv

section GenericLaw

private theorem sum_ite_union_le {T : Type} (A B C : T → Prop)
    (h : ∀ x, A x → B x ∨ C x) :
    ∀ (w : List (T × ℚ)), (∀ z ∈ w, 0 ≤ z.2) →
      (w.map fun z => @ite ℚ (A z.1) (Classical.propDecidable _) z.2 0).sum ≤
      (w.map fun z => @ite ℚ (B z.1) (Classical.propDecidable _) z.2 0).sum +
      (w.map fun z => @ite ℚ (C z.1) (Classical.propDecidable _) z.2 0).sum
  | [], _ => by simp
  | z :: rest, hnn => by
      have hz : 0 ≤ z.2 := hnn z List.mem_cons_self
      have hrest := sum_ite_union_le A B C h rest (fun u hu => hnn u (List.mem_cons_of_mem z hu))
      simp only [List.map_cons, List.sum_cons]
      have hpt :
          @ite ℚ (A z.1) (Classical.propDecidable _) z.2 0 ≤
          @ite ℚ (B z.1) (Classical.propDecidable _) z.2 0 +
          @ite ℚ (C z.1) (Classical.propDecidable _) z.2 0 := by
        by_cases hA : A z.1
        · rcases h z.1 hA with hB | hC
          · by_cases hC' : C z.1 <;> simp [hA, hB, hC'] <;> linarith
          · by_cases hB' : B z.1 <;> simp [hA, hB', hC] <;> linarith
        · by_cases hB' : B z.1 <;> by_cases hC' : C z.1 <;> simp [hA, hB', hC'] <;> linarith
      linarith

/-- Finite-law union bound: if `A x → B x ∨ C x` pointwise, then
`law.mass A ≤ law.mass B + law.mass C`. -/
theorem law_mass_union_of_imp {T : Type} (law : HonestCall.Law T) (A B C : T → Prop)
    (h : ∀ x, A x → B x ∨ C x) :
    law.mass A ≤ law.mass B + law.mass C :=
  sum_ite_union_le A B C h law.weights law.nonnegative

/-- Generic law-level coupling: for every `law : HonestCall.Law (Draw ...)`,
`mass(Rust redirect) ≤ mass(model redirect) + mass(Disagree)`. -/
theorem rust_redirect_mass_le_model_add_disagree
    {Secrets Public Witness Request Publication Sub Q A Ctx Store SimStore Seed Sample SimSample
      Statement Nullifier : Type}
    {Rel : Store → Store → Prop}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (hInert : ObserveInert P Rel)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (V : PublicParser Public Statement Nullifier)
    (pubOf : Sub → Publication) (adm : Sub → Bool)
    (verdict : (Q → A) → Sub → Bool)
    (hA : ∀ H s, verdict H s = true →
      adm s = true ∧ (progRun H (E.verify (pubOf s))).1 = true)
    (c : Ctx) (C : CtxCampaign Public Request Publication Sub Q A Ctx)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) :
    law.mass (fun d => RedirectContract P V (ctxRealLog P E.contextStep pubOf verdict c C d)) ≤
      law.mass (fun d => RedirectContract P V
        ((HonestCall.execution P E .real c (toModel (Witness := Witness) pubOf adm C) d).2)) +
      law.mass (Disagree P E pubOf adm verdict c C) :=
  law_mass_union_of_imp law _ _ _
    (redirectContract_ctx_imp_model_or_disagree P hInert E V pubOf adm verdict hA c C)

end GenericLaw

section TableCorollary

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
open AspisR1.OraclePortStoredExperimentC4 (Input)

private abbrev RplWire := ManySpend2.AspisPublication.Publication

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Concrete store-hook independence for `MultiTable.provider`:
`observeRead` only updates `st.history`, and both `sampler` and `nativeCode`
are independent of `st.history` (by `ManySpend2.HistoryInert.honest_inert`). -/
theorem multiTable_observeInert
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes) :
    ObserveInert
      (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed).base
      (fun st1 st2 : WalletStore => st1.nonces = st2.nonces) := by
  refine ⟨fun _ => rfl, fun _ _ _ _ h => h, fun _ _ _ _ h => h,
    fun _ _ _ _ _ _ _ _ h => ⟨rfl, rfl, h⟩, ?_⟩
  intro i c r x w pc st1 st2 seed H hnonces
  dsimp only [MultiTable.provider, PublicProvider.nativeCode]
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  have hcall :
      honestCallGuarded21 (withCoins50
        (ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
          P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
          row.aw row.ae w x st1.history) pc) st1.nonces =
      honestCallGuarded21 (withCoins50
        (ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
          P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
          row.aw row.ae w x st2.history) pc) st2.nonces := by
    rw [hnonces]
    exact (ManySpend2.HistoryInert.honest_inert
      (withCoins50
        (ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
          P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
          row.aw row.ae w x st1.history) pc)
      st2.history st2.nonces).symm
  have hp :
      ManySpend.convert (PVSim.Causal.record
        (honestCallGuarded21 (withCoins50
          (ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
            P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
            row.aw row.ae w x st1.history) pc) st1.nonces)) =
      ManySpend.convert (PVSim.Causal.record
        (honestCallGuarded21 (withCoins50
          (ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
            P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
            row.aw row.ae w x st2.history) pc) st2.nonces)) :=
    congrArg (fun t => ManySpend.convert (PVSim.Causal.record t)) hcall
  rw [progRun_bind, progRun_bind, hp]
  exact ⟨rfl, rfl, rfl⟩

/-- Rust-verdict redirect-resistance corollary for `MultiRpl.lawInd` and
`redirect_resistance_table_of_dom`, with `lawB.mass (Disagree ...)` left explicit as a term. -/
theorem redirect_resistance_rust_table_of_dom
    {Sub : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (pubOf : Sub → RplWire) (adm : Sub → Bool)
    (verdict : (Bytes → State) → Sub → Bool)
    (C : CtxCampaign AspisRR.Public ManySpend.Request RplWire Sub Bytes State Unit)
    (hA : ∀ H s, verdict H s = true →
      adm s = true ∧
      (progRun H ((modelEnvT (F := F) (MultiTable.Seed rows) D parse).verify (pubOf s))).1 = true)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : m ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hC : CtxInClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b (toModel (Witness := ManySpend.Witness F) pubOf adm C) ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser
      (ctxRealLog RP.base Env.contextStep pubOf verdict () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryC RPL Env realSourceParser () x0
            (toModel (Witness := ManySpend.Witness F) pubOf adm C)
            (AspisRR.BlitzBoundary.extPub (ManySpend.RplPrem.toInput parse) D c))) +
      lawB.mass (Disagree RP.base Env pubOf adm verdict () C) := by
  dsimp only
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
  have hInert := multiTable_observeInert rows fallback entry side initial simInitial cost charges serialize exposed
  have hCouple := rust_redirect_mass_le_model_add_disagree RP.base hInert Env realSourceParser
    pubOf adm verdict hA () C lawB
  have hModel := redirect_resistance_table_of_dom rows fallback entry side initial simInitial cost charges
    serialize exposed D parse pad x0 rest b dom
    (toModel (Witness := ManySpend.Witness F) pubOf adm C)
    distinct hrowsTag hpos hw hs hc hm hinit (inClass_toModel pubOf adm b C hC) hdom
  dsimp only [realLog] at hModel
  linarith

end TableCorollary

#check @campBounded_toModel
#check @redirectContract_ctx_imp_model_or_disagree
#check @rust_redirect_mass_le_model_add_disagree
#check @multiTable_observeInert
#check @redirect_resistance_rust_table_of_dom

#print axioms campBounded_toModel
#print axioms redirectContract_ctx_imp_model_or_disagree
#print axioms rust_redirect_mass_le_model_add_disagree
#print axioms multiTable_observeInert
#print axioms redirect_resistance_rust_table_of_dom

end AspisRR.RustGame
