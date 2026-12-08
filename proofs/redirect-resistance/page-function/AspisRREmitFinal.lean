import AspisRREmitDiverge
import AspisRRIdxFinalCompiled
import AspisRRIdxFinalAvg

/-! Steps (2) & (3) of job jn1: Final redirect-resistance theorems for the emitted Rust
prover (`AspisRREmit.Femitted`) — abstract table, compiled schedule, and averaged-public
compiled schedule with arbitrary public side data `aux` — both exact (`+ errIdx b.calls +
b.calls * Kpole b`) and closed form (`+ b.calls / 2^190 + b.calls * Kpole b`), plus the
one-line quick-page corollary instantiating `modelNonceStore` and the numeric bound
`b.calls * Kpole b ≤ (b.work + b.submissions + b.calls) / 2^107`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRREmit

open Classical V1Close
open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open CompPoly CompPoly.GuruswamiSudan
open AspisWideTower
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.Satisfier PTOP.Quick PTOP.QuickObligations
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReadback50P PTOP.ComposeStaged32P PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.OracleResampling (mean)
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.FiniteLaw ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.RrFinalM2 ManySpend.RrFix
open ManySpend.Quick ManySpend.Quick.AllSlots
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.TableEnv AspisRREnv
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRROwnFree AspisWX AspisRRRustMass
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisRRAvgDom AspisRRFastDec AspisRRAux
open AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal

attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] Finset.univ Fintype.card
  Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication

private abbrev RplWire := ManySpend2.AspisPublication.Publication

section KpoleNumeric

/-- Explicit rational formula for `Kpole b`:
`Kpole b = (work + 1111 * submissions + 28423216 * calls) / 2^186 + 1256 / 2^159 + 1 / 2^108 + 1 / 2^200 + 56 / 2^190`. -/
theorem Kpole_eq (b : HonestCall.Budget) :
    Kpole b =
      ((b.work : ℚ) + 1111 * (b.submissions : ℚ) + 28423216 * (b.calls : ℚ)) / (2 : ℚ)^186 +
      1256 / (2 : ℚ)^159 + 1 / (2 : ℚ)^108 + 1 / (2 : ℚ)^200 + 56 / (2 : ℚ)^190 := by
  unfold Kpole allSlotsCallExtra
  rw [phase_cast_eq]
  ring

/-- Numeric comparison against the `2^-100`-per-unit budget: on `b.calls ≤ 2^20`,
`b.calls * Kpole b ≤ (b.work + b.submissions + b.calls) / 2^107` (more than `128×` below
one `2^-100` per unit, though kept as an explicit separate additive term above the already
saturated `(work + submissions + calls) / 2^100` rounded redirect bound). -/
theorem calls_mul_Kpole_le (b : HonestCall.Budget) (hc : b.calls ≤ 2^20) :
    (b.calls : ℚ) * Kpole b ≤ ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^107 := by
  rw [Kpole_eq]
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcq : (b.calls : ℚ) ≤ (2 : ℚ)^20 := by exact_mod_cast hc
  have h1 : (b.calls : ℚ) * ((b.work : ℚ) + 1111 * (b.submissions : ℚ) + 28423216 * (b.calls : ℚ)) / (2 : ℚ)^186 ≤
      (2 : ℚ)^20 * (28423216 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ))) / (2 : ℚ)^186 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hinner : (b.work : ℚ) + 1111 * (b.submissions : ℚ) + 28423216 * (b.calls : ℚ) ≤
        28423216 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) := by linarith
    calc (b.calls : ℚ) * ((b.work : ℚ) + 1111 * (b.submissions : ℚ) + 28423216 * (b.calls : ℚ))
        ≤ (b.calls : ℚ) * (28423216 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ))) :=
          mul_le_mul_of_nonneg_left hinner hc0
      _ ≤ (2 : ℚ)^20 * (28423216 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ))) :=
          mul_le_mul_of_nonneg_right hcq (by positivity)
  have hconst : (1256 : ℚ) / (2 : ℚ)^159 + 1 / (2 : ℚ)^108 + 1 / (2 : ℚ)^200 + 56 / (2 : ℚ)^190 +
      (2 : ℚ)^20 * 28423216 / (2 : ℚ)^186 ≤ 1 / (2 : ℚ)^107 := by norm_num
  have hcast : ((b.work + b.submissions + b.calls : Nat) : ℚ) =
      (b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ) := by push_cast; ring
  rw [hcast]
  have h2 : (b.calls : ℚ) * (1256 / (2 : ℚ)^159 + 1 / (2 : ℚ)^108 + 1 / (2 : ℚ)^200 + 56 / (2 : ℚ)^190) ≤
      ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) *
        (1256 / (2 : ℚ)^159 + 1 / (2 : ℚ)^108 + 1 / (2 : ℚ)^200 + 56 / (2 : ℚ)^190) := by
    apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : (2 : ℚ)^20 * (28423216 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ))) / (2 : ℚ)^186 =
      ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) * ((2 : ℚ)^20 * 28423216 / (2 : ℚ)^186) := by ring
  have h4 : ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) *
        (1256 / (2 : ℚ)^159 + 1 / (2 : ℚ)^108 + 1 / (2 : ℚ)^200 + 56 / (2 : ℚ)^190 +
          (2 : ℚ)^20 * 28423216 / (2 : ℚ)^186) ≤
      ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) * (1 / (2 : ℚ)^107) :=
    mul_le_mul_of_nonneg_left hconst (by linarith)
  linarith

end KpoleNumeric

section TableEmitted

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Abstract-table redirect-resistance theorem (`_of_dom`) for any `Fn : IdxHonestFn`
agreeing with `FmodelAllSlots` on every allowed request, oracle, coins, and nonce store. -/
theorem redirect_resistance_emitted_table_of_dom
    {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (side : Multi.ScheduleSide rows fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (Fn : IdxHonestFn)
    (hagree : ∀ c' r,
      (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed).base.allowed c' r →
      ∀ H pc st, Fn r H pc st = FmodelAllSlots rows fallback entry serialize r H pc st)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hearly : ∀ j : Fin m, (rows j).protocol.earlyGuard = realModelEarlyGuard)
    (hsuff : ∀ (j : Fin m) (ch : PublicChallenges7),
      (rows j).protocol.traceGuard ch = true →
      (rows j).protocol.guard4 ch = true →
      (ManySpend.input pivot (rows j).protocol.g (rows j).protocol.base
        (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
        (rows j).protocol.ext (rows j).protocol.terminal (rows j).protocol.domain
        (rows j).protocol.queryPoint (rows j).protocol.foldPoint (rows j).protocol.earlyGuard
        (rows j).protocol.traceGuard (rows j).protocol.guard4 (rows j).aw (rows j).ae
        (rows j).witness (rows j).publicInput (rows j).wallet.history).publicCheck ch = true)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : m ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D d0 pad rest own b A ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        Fn (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
      1 / (2 : ℚ)^126 + errIdx b.calls + (b.calls : ℚ) * Kpole b +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
            (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
  dsimp only
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
  let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
  have hcongr :
      lawB.mass (fun d => IdxRedirectContract realSourceParser
        (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          Fn (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d)) =
      lawB.mass (fun d => IdxRedirectContract realSourceParser
        (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (FmodelAllSlots rows fallback entry serialize)
          (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d)) :=
    congrArg lawB.mass (funext fun d => by
      rw [fnGameIdx_congr RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins) Fn
        (FmodelAllSlots rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d hagree])
  rw [hcongr]
  exact redirect_resistance_idx_final_table_allSlots_of_dom rows fallback entry side
    initial simInitial cost charges serialize exposed D d0 pad x0 interp hok rest own b dom A
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    distinct hrowsTag hearly hsuff hpos hw hs hc hm hinit hA hdom

/-- Closed-form abstract-table redirect-resistance theorem (`errIdx b.calls ≤ b.calls / 2^190`). -/
theorem redirect_resistance_emitted_table_closed
    {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (side : Multi.ScheduleSide rows fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (Fn : IdxHonestFn)
    (hagree : ∀ c' r,
      (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed).base.allowed c' r →
      ∀ H pc st, Fn r H pc st = FmodelAllSlots rows fallback entry serialize r H pc st)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hearly : ∀ j : Fin m, (rows j).protocol.earlyGuard = realModelEarlyGuard)
    (hsuff : ∀ (j : Fin m) (ch : PublicChallenges7),
      (rows j).protocol.traceGuard ch = true →
      (rows j).protocol.guard4 ch = true →
      (ManySpend.input pivot (rows j).protocol.g (rows j).protocol.base
        (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
        (rows j).protocol.ext (rows j).protocol.terminal (rows j).protocol.domain
        (rows j).protocol.queryPoint (rows j).protocol.foldPoint (rows j).protocol.earlyGuard
        (rows j).protocol.traceGuard (rows j).protocol.guard4 (rows j).aw (rows j).ae
        (rows j).witness (rows j).publicInput (rows j).wallet.history).publicCheck ch = true)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : m ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D d0 pad rest own b A ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        Fn (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
      1 / (2 : ℚ)^126 + (b.calls : ℚ) / (2 : ℚ)^190 + (b.calls : ℚ) * Kpole b +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
            (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
  have h1 := redirect_resistance_emitted_table_of_dom rows fallback entry side initial simInitial
    cost charges serialize exposed D d0 pad x0 interp hok rest own b dom A Fn hagree
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    distinct hrowsTag hearly hsuff hpos hw hs hc hm hinit hA hdom
  have h2 := idx_closed_error_le b.calls hc
  dsimp only at h1 ⊢
  linarith [h1, h2]

end TableEmitted

section CompiledEmitted

private theorem compiledRows_hsuff
    (schedule : List CompiledPayment)
    (htg : ∀ i : Fin schedule.length, schedule[i].effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      schedule[i].effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch) :
    ∀ (j : Fin schedule.length) (ch : PublicChallenges7),
      (compiledRows schedule j).protocol.traceGuard ch = true →
      (compiledRows schedule j).protocol.guard4 ch = true →
      (ManySpend.input Compile.maskPivot (compiledRows schedule j).protocol.g
        (compiledRows schedule j).protocol.base (protocolLayout (compiledRows schedule j).protocol)
        (compiledRows schedule j).protocol.words (compiledRows schedule j).protocol.tower
        (compiledRows schedule j).protocol.ext (compiledRows schedule j).protocol.terminal
        (compiledRows schedule j).protocol.domain (compiledRows schedule j).protocol.queryPoint
        (compiledRows schedule j).protocol.foldPoint (compiledRows schedule j).protocol.earlyGuard
        (compiledRows schedule j).protocol.traceGuard (compiledRows schedule j).protocol.guard4
        (compiledRows schedule j).aw (compiledRows schedule j).ae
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
  exact quickSufficient_real_uncond schedule schedule[j] (List.getElem_mem j.isLt)
    (compiledRows schedule j).witness (compiledRows schedule j).publicInput
    (compiledRows schedule j).wallet.history ch htg' hg4'.1 hg4'.2

/-- Final compiled-schedule redirect-resistance theorem for the emitted Rust prover
`Femitted` (closed form), at any single carrier `dom ⊇ idxTableCarrier`. -/
theorem redirect_resistance_emitted_compiled_of_dom
    {W : Type}
    (schedule : List CompiledPayment)
    (fallback : Fin schedule.length) (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore Store)
    -- Platform & adopted 64-bit Rust stdlib rows (prover + schedule)
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    
    
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    -- Named monomorphic Rust stdlib, `zeroize`, and nonce-store trait rows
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
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => stStore.reserve store (PTOP.R2L.sourceState digest) (PTOP.R2L.sourceState nonce) = ok (false, store)
      | some ns => stStore.reserve store (PTOP.R2L.sourceState digest) (PTOP.R2L.sourceState nonce) = ok (true, ns))
    -- Finite host allocation & model allocation flags
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule.get i).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule.get i).effects.allocateEvaluation q = true)
    -- Payment compilation, wallet law, and quick-check effect settings
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule.get i).payment (schedule.get i).compiled)
    (hmu : ∀ i : Fin schedule.length, (schedule.get i).effects.mu = walletMu)
    (hnu : ∀ i : Fin schedule.length, (schedule.get i).effects.nu = walletNu)
    (hearly : ∀ i : Fin schedule.length, (schedule.get i).effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ i : Fin schedule.length, (schedule.get i).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule.get i).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (failure : Fin schedule.length → Fin 8 → Fin 16 → getrandom_1.error.Error)
    -- Redirect campaign, verifier contracts, and budget
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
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
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier (compiledRows schedule) fallback entry
      (finite_compiled_schedule_side schedule fallback entry distinct platform contents_exact
            htz returned haw hae walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
      initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
      D d0 pad rest own b A ⊆ dom) :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform contents_exact
          htz returned haw hae walletMu walletNu hmu hnu wallet_product 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Femitted schedule fallback stStore failure)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
      1 / (2 : ℚ)^126 + (b.calls : ℚ) / (2 : ℚ)^190 + (b.calls : ℚ) * Kpole b +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
            (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) :=
  redirect_resistance_emitted_table_closed (compiledRows schedule) fallback entry
    (finite_compiled_schedule_side schedule fallback entry distinct platform contents_exact
          htz returned haw hae walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
    initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
    D d0 pad x0 interp hok rest own b dom A
    (Femitted schedule fallback stStore failure)
    (fun _ r hallow H pc st =>
      Femitted_eq_FmodelAllSlots schedule fallback entry distinct stStore platform
          mapRow  contents_exact reserve72  hco htz 
          hrange hpair  sortTotal sortAdopted dedupTotal dedupAdopted intoIter
        mt1 mt2 mt3  zRow hrev  htry_arr  hmap hclone hopt64 hunwrap guard2
        hmapQ hRevSpec  wrap32 wrap64 row32 row64 hasref32 hres_agree
        hAlloc57 halloc havail8 haw hae returned htg hg4 failure r hallow H pc st)
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    distinct
    (compiledRows_publicInput_tag schedule)
    hearly
    (compiledRows_hsuff schedule htg hg4)
    hpos hw hs hc hm hinit hA hdom

/-- Step (3): One-line quick-page corollary for the emitted Rust prover at the canonical
carrier `idxTableCarrier` with `stStore := PTOP.R2L.Repair.modelNonceStore` (discharging
`hres_agree` via `modelNonceStore_res_agree`). -/
theorem redirect_resistance_emitted_compiled_quick
    {W : Type}
    (schedule : List CompiledPayment)
    (fallback : Fin schedule.length) (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (platform : I1.PlatformWord64)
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
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule.get i).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule.get i).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule.get i).payment (schedule.get i).compiled)
    (hmu : ∀ i : Fin schedule.length, (schedule.get i).effects.mu = walletMu)
    (hnu : ∀ i : Fin schedule.length, (schedule.get i).effects.nu = walletNu)
    (hearly : ∀ i : Fin schedule.length, (schedule.get i).effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ i : Fin schedule.length, (schedule.get i).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule.get i).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (failure : Fin schedule.length → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (b : HonestCall.Budget)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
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
    (hA : OwnInClass own b A) :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform contents_exact
          htz returned haw hae walletMu walletNu hmu hnu wallet_product 0 (le_refl 0)
    let dom := idxTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D d0 pad rest own b A
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Femitted schedule fallback modelNonceStore failure)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
      1 / (2 : ℚ)^126 + (b.calls : ℚ) / (2 : ℚ)^190 + (b.calls : ℚ) * Kpole b +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
            (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) :=
  redirect_resistance_emitted_compiled_of_dom schedule fallback entry distinct modelNonceStore
    platform   mapRow  contents_exact reserve72  hco htz 
      hrange hpair  sortTotal sortAdopted dedupTotal dedupAdopted intoIter
    mt1 mt2 mt3  zRow hrev  htry_arr  hmap hclone hopt64 hunwrap guard2
    hmapQ hRevSpec  wrap32 wrap64 row32 row64 hasref32 modelNonceStore_res_agree
    hAlloc57 halloc havail8 haw hae returned hmu hnu hearly htg hg4 failure
    initial simInitial cost charges exposed D d0 pad x0 interp hok rest own b _ A
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hpos hw hs hc hm hinit hA (Finset.Subset.refl _)

end CompiledEmitted

section AveragedEmitted

private abbrev avgRowsAux {I Aux : Type}
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool) (aux : I → Aux)
    (pd : I → NonemptyPublicSchedule)
    (wit : ∀ i, Fin (pd i).1.length → ManySpend.Witness F)
    (wal : ∀ i, Fin (pd i).1.length → WalletStore)
    (i : I) :=
  avgRows (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
    (fun p => p.1.1.length)
    (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
    (fun p => pubInOfSchedule p.1.1)
    (fun _ _ _ => readyFn)
    (fun _ _ => true) (fun _ => true)
    (fun k => (pd k, aux k)) wit wal i

private theorem mean_mul {α : Type} [Fintype α] [Nonempty α] (w : ℚ) (f : α → ℚ) :
    mean (fun x => w * f x) = w * mean f := by
  unfold mean
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem mean_add {α : Type} [Fintype α] [Nonempty α] (f g : α → ℚ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  unfold mean
  rw [Finset.sum_add_distrib, add_div]

private theorem mean_zero {α : Type} [Fintype α] [Nonempty α] :
    mean (fun _ : α => (0 : ℚ)) = 0 := by
  unfold mean
  simp

private theorem list_sum_map_mean {T α : Type} [Fintype α] [Nonempty α] :
    ∀ (l : List (T × ℚ)) (F : T → α → ℚ),
      (l.map (fun p => p.2 * mean (F p.1))).sum =
      mean (fun c => (l.map (fun p => p.2 * F p.1 c)).sum)
  | [], _ => by
      simp only [List.map_nil, List.sum_nil]
      exact mean_zero.symm
  | (a, w) :: tl, F => by
      simp only [List.map_cons, List.sum_cons]
      rw [list_sum_map_mean tl F, ← mean_mul, ← mean_add]

private theorem tableLawExp_mean_comm {T α : Type} [Fintype α] [Nonempty α]
    (Phi : HonestCall.Law T) (F : T → α → ℚ) :
    tableLawExp Phi (fun i => mean (F i)) =
    mean (fun c => tableLawExp Phi (fun i => F i c)) :=
  list_sum_map_mean Phi.weights F

/-- Final averaged-public compiled-schedule redirect-resistance theorem with arbitrary public
side data `aux : I → Aux` for the emitted Rust prover `Femitted` (closed form), at any single
carrier `dom ⊇ idxAvgCarrier` in the quick-check guard setting. -/
theorem redirect_resistance_emitted_averaged_public_aux_of_dom
    {I W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (readyFn : Nat → Fin 16 → Bool)
    (stStore : StateOnlyMaskNonceStore Store)
    -- Platform & adopted 64-bit Rust stdlib rows
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    
    
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    -- Named monomorphic Rust stdlib, `zeroize`, and nonce-store trait rows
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
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => stStore.reserve store (PTOP.R2L.sourceState digest) (PTOP.R2L.sourceState nonce) = ok (false, store)
      | some ns => stStore.reserve store (PTOP.R2L.sourceState digest) (PTOP.R2L.sourceState nonce) = ok (true, ns))
    -- Finite host allocation
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (failure : ∀ i : I, Fin (sched i).length → Fin 8 → Fin 16 → getrandom_1.error.Error)
    -- Redirect campaign, verifier contracts, and budget
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ xs : List TypedPublic, Aux →
      MultiCampaign.Rest (protOfSchedule realModelEarlyGuard realModelTraceGuard
        (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch) xs))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (camp : List TypedPublic → Aux →
      OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hm : ∀ i ∈ Phi.weights.map Prod.fst, (sched i).length ≤ 2^20)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i).get j).payment ((sched i).get j).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) material key,
      ((sched i).get j).effects.allocateWeights material key = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) query,
      ((sched i).get j).effects.allocateEvaluation query = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i).get j).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i).get j).effects.nu = walletNu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i).get j).effects.earlyGuard = realModelEarlyGuard ∧
      ((sched i).get j).effects.traceGuard = realModelTraceGuard ∧
      ((sched i).get j).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (hready : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (t : Nat),
      (((sched i).get j).effects.data t).available = readyFn t)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b
        (camp (publicSchedule (sched i)) (aux i)))
    (hdom : idxAvgCarrier Phi sched hnonempty aux realModelEarlyGuard realModelTraceGuard
      (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch) readyFn
      platform contents_exact     htz initial simInitial cost charges
      (payloadSerializer compactProofVecOfPublication) exposed D d0 pad rest own b camp
      hdistinct hreturned hwt het hmu hnu hguards hready ⊆ dom) :
    let g4 := fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch
    let serialize := payloadSerializer compactProofVecOfPublication
    let pd := pdOfCompiled sched hnonempty
    let camp' : Equiv.Perm State → List TypedPublic → Aux →
        Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit :=
      fun s xs a => toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) ownTriv
          (untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) (own xs a) () (camp xs a)) () 0)
    let A : Equiv.Perm State → Bank.Coins → ∀ (p : NonemptyPublicSchedule × Aux),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
          (Multi.TableSeed (protOfSchedule realModelEarlyGuard realModelTraceGuard g4 p.1.1)) :=
      fun s c' p =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ (pd j, aux j) = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : (pd j, aux j) = p := h.choose_spec.2
          (congrArg Prod.fst hpd) ▸ witnessAdversaryFirst
            (MultiRpl.provider
              (avgRowsAux realModelEarlyGuard realModelTraceGuard g4 readyFn aux pd
                (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) j)
              (fixedFallback (pd j).1.length (pd j).2)
              (fixedEntry (pd j).1.length (pd j).2)
              (sideTag (compiledAvgRows_side realModelEarlyGuard realModelTraceGuard g4 readyFn sched hnonempty
                platform contents_exact     htz walletMu walletNu wallet_product j
                (hdistinct j hj) (hreturned j hj) (hwt j hj) (het j hj)
                (hmu j hj) (hnu j hj) (hguards j hj) (hready j hj)) s)
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F)
              (Multi.TableSeed (protOfSchedule realModelEarlyGuard realModelTraceGuard g4 (pd j).1)) D rustParser)
            realSourceParser () x0 (camp' s (pd j).1 (aux j))
            (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
        else fun _ => .done []
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRowsAux realModelEarlyGuard realModelTraceGuard g4 readyFn aux pd
          (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
        let fb := fixedFallback (pd i).1.length (pd i).2
        let en := fixedEntry (pd i).1.length (pd i).2
        let fbS : Fin (sched i).length := ⟨0, hnonempty i⟩
        let side0 := compiledAvgRows_side realModelEarlyGuard realModelTraceGuard g4 readyFn sched hnonempty
          platform contents_exact     htz walletMu walletNu wallet_product i
          (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
          (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i).1 (aux i)) wallet
        lawB.mass (fun d => IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Femitted (sched i) fbS stStore (failure i))
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (pd i).1 (aux i)) initial.nonces ()
            (camp (pd i).1 (aux i)) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
    1 / (2 : ℚ)^126 + (b.calls : ℚ) / (2 : ℚ)^190 + (b.calls : ℚ) * Kpole b +
    permMean (fun s : Equiv.Perm State =>
      mean (fun c' : Bank.Coins =>
        tableLawExp Phi (fun i =>
          if hi : i ∈ Phi.weights.map Prod.fst then
            let rows := avgRowsAux realModelEarlyGuard realModelTraceGuard g4 readyFn aux pd
              (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
            let side_s := sideTag (compiledAvgRows_side realModelEarlyGuard realModelTraceGuard g4 readyFn sched hnonempty
              platform contents_exact     htz walletMu walletNu wallet_product i
              (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
              (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)) s
            let RPL_s := MultiRpl.provider rows
              (fixedFallback (pd i).1.length (pd i).2) (fixedEntry (pd i).1.length (pd i).2)
              side_s initial simInitial cost charges serialize exposed
            let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
            let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
              (rest (pd i).1 (aux i)) wallet_s
            witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s (A s c' (pd i, aux i))
          else 0))) := by
  intro g4 serialize pd camp' A
  have hpt : ∀ i ∈ Phi.weights.map Prod.fst,
      (if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRowsAux realModelEarlyGuard realModelTraceGuard g4 readyFn aux pd
          (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
        let fb := fixedFallback (pd i).1.length (pd i).2
        let en := fixedEntry (pd i).1.length (pd i).2
        let fbS : Fin (sched i).length := ⟨0, hnonempty i⟩
        let side0 := compiledAvgRows_side realModelEarlyGuard realModelTraceGuard g4 readyFn sched hnonempty
          platform contents_exact     htz walletMu walletNu wallet_product i
          (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
          (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i).1 (aux i)) wallet
        lawB.mass (fun d => IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Femitted (sched i) fbS stStore (failure i))
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (pd i).1 (aux i)) initial.nonces ()
            (camp (pd i).1 (aux i)) d))
      else 0) ≤
      permMean (fun s : Equiv.Perm State =>
        mean (fun c' : Bank.Coins =>
          if hi : i ∈ Phi.weights.map Prod.fst then
            let rows := avgRowsAux realModelEarlyGuard realModelTraceGuard g4 readyFn aux pd
              (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
            let side_s := sideTag (compiledAvgRows_side realModelEarlyGuard realModelTraceGuard g4 readyFn sched hnonempty
              platform contents_exact     htz walletMu walletNu wallet_product i
              (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
              (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)) s
            let RPL_s := MultiRpl.provider rows
              (fixedFallback (pd i).1.length (pd i).2) (fixedEntry (pd i).1.length (pd i).2)
              side_s initial simInitial cost charges serialize exposed
            let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
            let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
              (rest (pd i).1 (aux i)) wallet_s
            witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s (A s c' (pd i, aux i))
          else 0)) +
      (((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
        1 / (2 : ℚ)^126 + (b.calls : ℚ) / (2 : ℚ)^190 + (b.calls : ℚ) * Kpole b) := by
    intro i hi
    simp only [dite_eq_left hi]
    let rows := avgRowsAux realModelEarlyGuard realModelTraceGuard g4 readyFn aux pd
      (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
    let fb := fixedFallback (pd i).1.length (pd i).2
    let en := fixedEntry (pd i).1.length (pd i).2
    let fbS : Fin (sched i).length := ⟨0, hnonempty i⟩
    let enS : Nat → Fin (sched i).length := fixedEntry (sched i).length (hnonempty i)
    let side0 := compiledAvgRows_side realModelEarlyGuard realModelTraceGuard g4 readyFn sched hnonempty
      platform contents_exact     htz walletMu walletNu wallet_product i
      (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
      (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)
    have hlen : (pd i).1.length = (sched i).length := publicSchedule_length (sched i)
    have hrowEq : ∀ j : Fin (pd i).1.length,
        rows j = compiledRows (sched i) ⟨j.val, hlen ▸ j.isLt⟩ := fun j =>
      avgRow_eq_compiledRow realModelEarlyGuard realModelTraceGuard g4 readyFn (sched i) (hnonempty i)
        (hguards i hi) (hready i hi) (hwt i hi) (het i hi) j
    have hdistinct_i : Function.Injective (fun j => (rows j).publicInput) := by
      intro j₁ j₂ hpub
      have h₁ := congrArg Multi.Row.publicInput (hrowEq j₁)
      have h₂ := congrArg Multi.Row.publicInput (hrowEq j₂)
      have hidx := hdistinct i hi (h₁.symm.trans (hpub.trans h₂))
      exact Fin.ext (congrArg (fun k : Fin (sched i).length => k.val) hidx)
    have hearly_i : ∀ j : Fin (pd i).1.length, (rows j).protocol.earlyGuard = realModelEarlyGuard := by
      intro j
      rw [hrowEq j]
      exact (hguards i hi ⟨j.val, hlen ▸ j.isLt⟩).1
    have hsuff_i : ∀ (j : Fin (pd i).1.length) (ch : PublicChallenges7),
        (rows j).protocol.traceGuard ch = true →
        (rows j).protocol.guard4 ch = true →
        (ManySpend.input Compile.maskPivot (rows j).protocol.g (rows j).protocol.base
          (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
          (rows j).protocol.ext (rows j).protocol.terminal (rows j).protocol.domain
          (rows j).protocol.queryPoint (rows j).protocol.foldPoint (rows j).protocol.earlyGuard
          (rows j).protocol.traceGuard (rows j).protocol.guard4 (rows j).aw (rows j).ae
          (rows j).witness (rows j).publicInput (rows j).wallet.history).publicCheck ch = true := by
      intro j ch h1 h2
      have hr := hrowEq j
      have hsub := compiledRows_hsuff (sched i)
        (fun k => (hguards i hi k).2.1) (fun k => (hguards i hi k).2.2)
        ⟨j.val, hlen ▸ j.isLt⟩ ch
      rw [hr] at h1 h2 ⊢
      exact hsub h1 h2
    have hagree_i : ∀ c' r,
        (MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed).base.allowed c' r →
        ∀ H pc st,
          Femitted (sched i) fbS stStore (failure i) r H pc st =
            FmodelAllSlots rows fb en serialize r H pc st := by
      intro c' r hallow H pc st
      have hallowS : Allowed (Multi.schedulePolicy (compiledRows (sched i)) enS) r := by
        refine ⟨hallow.1, ?_⟩
        have h2 : r.publicInput = (rows (en r.note)).publicInput := hallow.2
        have hrowEn := hrowEq (en r.note)
        have henVal : (en r.note).val = (enS r.note).val := by
          dsimp only [en, enS, fixedEntry]
          simp only [hlen]
        have hfin : (⟨(en r.note).val, hlen ▸ (en r.note).isLt⟩ : Fin (sched i).length) = enS r.note :=
          Fin.ext henVal
        rw [hrowEn, hfin] at h2
        exact h2
      have hemit := Femitted_eq_FmodelAllSlots (sched i) fbS enS (hdistinct i hi) stStore platform
          mapRow  contents_exact reserve72  hco htz 
          hrange hpair  sortTotal sortAdopted dedupTotal dedupAdopted intoIter
        mt1 mt2 mt3  zRow hrev  htry_arr  hmap hclone hopt64 hunwrap guard2
        hmapQ hRevSpec  wrap32 wrap64 row32 row64 hasref32 hres_agree
        hAlloc57 halloc havail8 (hwt i hi) (het i hi) (hreturned i hi)
        (fun k => (hguards i hi k).2.1) (fun k => (hguards i hi k).2.2)
        (failure i) r hallowS H pc st
      rw [hemit]
      have hidxS : Multi.lookup (compiledRows (sched i)) fbS r.publicInput = enS r.note :=
        Multi.allowed_lookup (compiledRows (sched i)) fbS enS (hdistinct i hi) r hallowS
      have hidxR : Multi.lookup rows fb r.publicInput = en r.note :=
        Multi.allowed_lookup rows fb en hdistinct_i r hallow
      have henVal : (en r.note).val = (enS r.note).val := by
        dsimp only [en, enS, fixedEntry]; simp only [hlen]
      have hfin : (⟨(en r.note).val, hlen ▸ (en r.note).isLt⟩ : Fin (sched i).length) = enS r.note :=
        Fin.ext henVal
      have hrowMatch : rows (en r.note) = compiledRows (sched i) (enS r.note) := by
        rw [hrowEq (en r.note), hfin]
      unfold FmodelAllSlots
      dsimp only [Multi.scheduleFamily]
      rw [hidxS, hidxR, hrowMatch]
    have hdom_i :
        idxTableCarrier rows fb en side0 initial simInitial cost charges serialize exposed
          D d0 pad (rest (pd i).1 (aux i)) (own (pd i).1 (aux i)) b (camp (pd i).1 (aux i)) ⊆ dom := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨s, hs, hxs⟩
      apply hdom
      refine Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩
      refine ManySpend.RrFinalM2.subset_tableUnionCarrier (Phi.weights.map Prod.fst) _ i hi ?_
      simpa only [dite_eq_left hi] using hxs
    have htab := redirect_resistance_emitted_table_closed rows fb en side0
      initial simInitial cost charges serialize exposed D d0 pad x0 interp hok
      (rest (pd i).1 (aux i)) (own (pd i).1 (aux i)) b dom (camp (pd i).1 (aux i))
      (Femitted (sched i) fbS stStore (failure i)) hagree_i
      ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
      hdistinct_i
      (fun j => pubInOfSchedule_tag (pd i).1 j)
      hearly_i hsuff_i
      hpos hw hs hc
      (by simpa [pd, pdOfCompiled, publicSchedule_length] using hm i hi)
      hinit (hC i hi) hdom_i
    have hAeq : ∀ (s : Equiv.Perm State) (c' : Bank.Coins),
        witnessAdversaryFirst
          (MultiRpl.provider rows fb en (sideTag side0 s)
            initial simInitial cost charges serialize exposed)
          (modelEnvT (F := F) (MultiTable.Seed rows) D rustParser)
          realSourceParser () x0 (camp' s (pd i).1 (aux i))
          (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c') =
        A s c' (pd i, aux i) := by
      intro s c'
      have hex : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ (pd j, aux j) = (pd i, aux i) :=
        ⟨i, hi, rfl⟩
      dsimp only [A]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hgen : ∀ (p₁ p₂ : NonemptyPublicSchedule × Aux) (hp : p₁ = p₂)
          (w₁ : Fin p₁.1.1.length → ManySpend.Witness F)
          (w₂ : Fin p₂.1.1.length → ManySpend.Witness F)
          (wl₁ : Fin p₁.1.1.length → WalletStore)
          (wl₂ : Fin p₂.1.1.length → WalletStore)
          (s₁ : Multi.ScheduleSide
            (avgRowAt (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
              (fun p => p.1.1.length)
              (fun p => protOfSchedule realModelEarlyGuard realModelTraceGuard g4 p.1.1)
              (fun p => pubInOfSchedule p.1.1)
              (fun _ _ _ => readyFn) (fun _ _ => true) (fun _ => true) p₁ w₁ wl₁)
            (fixedFallback p₁.1.1.length p₁.1.2) (fixedEntry p₁.1.1.length p₁.1.2)
            (muTag s walletNu) (nuTag s walletNu) 0)
          (s₂ : Multi.ScheduleSide
            (avgRowAt (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
              (fun p => p.1.1.length)
              (fun p => protOfSchedule realModelEarlyGuard realModelTraceGuard g4 p.1.1)
              (fun p => pubInOfSchedule p.1.1)
              (fun _ _ _ => readyFn) (fun _ _ => true) (fun _ => true) p₂ w₂ wl₂)
            (fixedFallback p₂.1.1.length p₂.1.2) (fixedEntry p₂.1.1.length p₂.1.2)
            (muTag s walletNu) (nuTag s walletNu) 0),
          witnessAdversaryFirst
            (MultiRpl.provider
              (avgRowAt (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
                (fun p => p.1.1.length)
                (fun p => protOfSchedule realModelEarlyGuard realModelTraceGuard g4 p.1.1)
                (fun p => pubInOfSchedule p.1.1)
                (fun _ _ _ => readyFn) (fun _ _ => true) (fun _ => true) p₂ w₂ wl₂)
              (fixedFallback p₂.1.1.length p₂.1.2) (fixedEntry p₂.1.1.length p₂.1.2) s₂
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F)
              (Multi.TableSeed (protOfSchedule realModelEarlyGuard realModelTraceGuard g4 p₂.1.1)) D rustParser)
            realSourceParser () x0 (camp' s p₂.1.1 p₂.2)
            (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c') =
          Eq.ndrec (motive := fun q : NonemptyPublicSchedule =>
              WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
                (Multi.TableSeed (protOfSchedule realModelEarlyGuard realModelTraceGuard g4 q.1)))
            (witnessAdversaryFirst
              (MultiRpl.provider
                (avgRowAt (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
                  (fun p => p.1.1.length)
                  (fun p => protOfSchedule realModelEarlyGuard realModelTraceGuard g4 p.1.1)
                  (fun p => pubInOfSchedule p.1.1)
                  (fun _ _ _ => readyFn) (fun _ _ => true) (fun _ => true) p₁ w₁ wl₁)
                (fixedFallback p₁.1.1.length p₁.1.2) (fixedEntry p₁.1.1.length p₁.1.2) s₁
                initial simInitial cost charges serialize exposed)
              (modelEnvT (F := F)
                (Multi.TableSeed (protOfSchedule realModelEarlyGuard realModelTraceGuard g4 p₁.1.1)) D rustParser)
              realSourceParser () x0 (camp' s p₁.1.1 p₁.2)
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))
            (congrArg Prod.fst hp) := by
        intro p₁ p₂ hp
        subst hp
        intro w₁ w₂ wl₁ wl₂ s₁ s₂
        exact table_witnessAdversaryFirst_eq_of_samePublicFace
          (Multi.TableSeed (protOfSchedule realModelEarlyGuard realModelTraceGuard g4 p₁.1.1))
          _ _ realSourceParser D rustParser x0 (camp' s p₁.1.1 p₁.2)
          (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
          (avgRpl_samePublicFace (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
            (fun p => p.1.1.length)
            (fun p => protOfSchedule realModelEarlyGuard realModelTraceGuard g4 p.1.1)
            (fun p => pubInOfSchedule p.1.1)
            (fun _ _ _ => readyFn)
            (fun p => fixedFallback p.1.1.length p.1.2)
            (fun p => fixedEntry p.1.1.length p.1.2)
            (fun _ _ => true) (fun _ => true)
            serialize initial simInitial cost charges exposed p₁ w₂ w₁ wl₂ wl₁ s₂ s₁)
      exact hgen (pd hex.choose, aux hex.choose) (pd i, aux i) hex.choose_spec.2
        (witOfCompiled sched hnonempty hex.choose) (witOfCompiled sched hnonempty i)
        (walOfCompiled sched hnonempty hex.choose) (walOfCompiled sched hnonempty i) _ _
    dsimp only at htab
    have hmeanEq :
        permMean (fun s : Equiv.Perm State =>
          mean (fun c' : Bank.Coins =>
            witnessAdvantageAnyX
              (MultiRpl.provider rows fb en (sideTag side0 s) initial simInitial cost charges serialize exposed).base
              realSourceParser RelS
              (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i).1 (aux i))
                (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (sideTag side0 s).keys))
              (witnessAdversaryFirst
                (MultiRpl.provider rows fb en (sideTag side0 s) initial simInitial cost charges serialize exposed)
                (modelEnvT (F := F) (MultiTable.Seed rows) D rustParser) realSourceParser () x0
                (camp' s (pd i).1 (aux i))
                (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) =
        permMean (fun s : Equiv.Perm State =>
          mean (fun c' : Bank.Coins =>
            witnessAdvantageAnyX
              (MultiRpl.provider rows fb en (sideTag side0 s) initial simInitial cost charges serialize exposed).base
              realSourceParser RelS
              (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i).1 (aux i))
                (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (sideTag side0 s).keys))
              (A s c' (pd i, aux i)))) := by
      congr 1; funext s; congr 1; funext c'
      exact congrArg (witnessAdvantageAnyX _ realSourceParser RelS _) (hAeq s c')
    linarith [htab, hmeanEq]
  have h1 := tableLawExp_mono Phi hpt
  rw [tableLawExp_add_const, tableLawExp_permMean_comm] at h1
  have h2 :
      permMean (fun s : Equiv.Perm State =>
        tableLawExp Phi (fun i =>
          mean (fun c' : Bank.Coins =>
            if hi : i ∈ Phi.weights.map Prod.fst then
              let rows := avgRowsAux realModelEarlyGuard realModelTraceGuard g4 readyFn aux pd
                (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
              let side_s := sideTag (compiledAvgRows_side realModelEarlyGuard realModelTraceGuard g4 readyFn sched hnonempty
                platform contents_exact     htz walletMu walletNu wallet_product i
                (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
                (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)) s
              let RPL_s := MultiRpl.provider rows
                (fixedFallback (pd i).1.length (pd i).2) (fixedEntry (pd i).1.length (pd i).2)
                side_s initial simInitial cost charges serialize exposed
              let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
              let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
                (rest (pd i).1 (aux i)) wallet_s
              witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s (A s c' (pd i, aux i))
            else 0))) =
      permMean (fun s : Equiv.Perm State =>
        mean (fun c' : Bank.Coins =>
          tableLawExp Phi (fun i =>
            if hi : i ∈ Phi.weights.map Prod.fst then
              let rows := avgRowsAux realModelEarlyGuard realModelTraceGuard g4 readyFn aux pd
                (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
              let side_s := sideTag (compiledAvgRows_side realModelEarlyGuard realModelTraceGuard g4 readyFn sched hnonempty
                platform contents_exact     htz walletMu walletNu wallet_product i
                (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
                (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)) s
              let RPL_s := MultiRpl.provider rows
                (fixedFallback (pd i).1.length (pd i).2) (fixedEntry (pd i).1.length (pd i).2)
                side_s initial simInitial cost charges serialize exposed
              let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
              let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
                (rest (pd i).1 (aux i)) wallet_s
              witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s (A s c' (pd i, aux i))
            else 0))) := by
    congr 1; funext s
    exact tableLawExp_mean_comm Phi _
  linarith [h1, h2]

/-- Step (3): One-line quick-page averaged-public corollary at the canonical union carrier
`idxAvgCarrier` with `stStore := PTOP.R2L.Repair.modelNonceStore`. -/
theorem redirect_resistance_emitted_averaged_public_aux_quick
    {I W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (readyFn : Nat → Fin 16 → Bool)
    (platform : I1.PlatformWord64)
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
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (failure : ∀ i : I, Fin (sched i).length → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ xs : List TypedPublic, Aux →
      MultiCampaign.Rest (protOfSchedule realModelEarlyGuard realModelTraceGuard
        (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch) xs))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Program Bytes State (Reply WireI))
    (b : HonestCall.Budget)
    (camp : List TypedPublic → Aux →
      OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hm : ∀ i ∈ Phi.weights.map Prod.fst, (sched i).length ≤ 2^20)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i).get j).payment ((sched i).get j).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) material key,
      ((sched i).get j).effects.allocateWeights material key = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) query,
      ((sched i).get j).effects.allocateEvaluation query = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i).get j).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i).get j).effects.nu = walletNu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i).get j).effects.earlyGuard = realModelEarlyGuard ∧
      ((sched i).get j).effects.traceGuard = realModelTraceGuard ∧
      ((sched i).get j).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (hready : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (t : Nat),
      (((sched i).get j).effects.data t).available = readyFn t)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b
        (camp (publicSchedule (sched i)) (aux i))) :
    let g4 := fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch
    let serialize := payloadSerializer compactProofVecOfPublication
    let dom := idxAvgCarrier Phi sched hnonempty aux realModelEarlyGuard realModelTraceGuard g4 readyFn
      platform contents_exact     htz initial simInitial cost charges
      serialize exposed D d0 pad rest own b camp hdistinct hreturned hwt het hmu hnu hguards hready
    let pd := pdOfCompiled sched hnonempty
    let camp' : Equiv.Perm State → List TypedPublic → Aux →
        Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit :=
      fun s xs a => toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) ownTriv
          (untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) (own xs a) () (camp xs a)) () 0)
    let A : Equiv.Perm State → Bank.Coins → ∀ (p : NonemptyPublicSchedule × Aux),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
          (Multi.TableSeed (protOfSchedule realModelEarlyGuard realModelTraceGuard g4 p.1.1)) :=
      fun s c' p =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ (pd j, aux j) = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : (pd j, aux j) = p := h.choose_spec.2
          (congrArg Prod.fst hpd) ▸ witnessAdversaryFirst
            (MultiRpl.provider
              (avgRowsAux realModelEarlyGuard realModelTraceGuard g4 readyFn aux pd
                (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) j)
              (fixedFallback (pd j).1.length (pd j).2)
              (fixedEntry (pd j).1.length (pd j).2)
              (sideTag (compiledAvgRows_side realModelEarlyGuard realModelTraceGuard g4 readyFn sched hnonempty
                platform contents_exact     htz walletMu walletNu wallet_product j
                (hdistinct j hj) (hreturned j hj) (hwt j hj) (het j hj)
                (hmu j hj) (hnu j hj) (hguards j hj) (hready j hj)) s)
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F)
              (Multi.TableSeed (protOfSchedule realModelEarlyGuard realModelTraceGuard g4 (pd j).1)) D rustParser)
            realSourceParser () x0 (camp' s (pd j).1 (aux j))
            (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
        else fun _ => .done []
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRowsAux realModelEarlyGuard realModelTraceGuard g4 readyFn aux pd
          (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
        let fb := fixedFallback (pd i).1.length (pd i).2
        let en := fixedEntry (pd i).1.length (pd i).2
        let fbS : Fin (sched i).length := ⟨0, hnonempty i⟩
        let side0 := compiledAvgRows_side realModelEarlyGuard realModelTraceGuard g4 readyFn sched hnonempty
          platform contents_exact     htz walletMu walletNu wallet_product i
          (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
          (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i).1 (aux i)) wallet
        lawB.mass (fun d => IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Femitted (sched i) fbS modelNonceStore (failure i))
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (pd i).1 (aux i)) initial.nonces ()
            (camp (pd i).1 (aux i)) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
    1 / (2 : ℚ)^126 + (b.calls : ℚ) / (2 : ℚ)^190 + (b.calls : ℚ) * Kpole b +
    permMean (fun s : Equiv.Perm State =>
      mean (fun c' : Bank.Coins =>
        tableLawExp Phi (fun i =>
          if hi : i ∈ Phi.weights.map Prod.fst then
            let rows := avgRowsAux realModelEarlyGuard realModelTraceGuard g4 readyFn aux pd
              (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
            let side_s := sideTag (compiledAvgRows_side realModelEarlyGuard realModelTraceGuard g4 readyFn sched hnonempty
              platform contents_exact     htz walletMu walletNu wallet_product i
              (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
              (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)) s
            let RPL_s := MultiRpl.provider rows
              (fixedFallback (pd i).1.length (pd i).2) (fixedEntry (pd i).1.length (pd i).2)
              side_s initial simInitial cost charges serialize exposed
            let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
            let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
              (rest (pd i).1 (aux i)) wallet_s
            witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s (A s c' (pd i, aux i))
          else 0))) :=
  redirect_resistance_emitted_averaged_public_aux_of_dom Phi sched hnonempty aux readyFn
    modelNonceStore platform   mapRow  contents_exact reserve72 
    hco htz    hrange hpair  sortTotal sortAdopted dedupTotal dedupAdopted
    intoIter mt1 mt2 mt3  zRow hrev  htry_arr  hmap hclone hopt64 hunwrap guard2
    hmapQ hRevSpec  wrap32 wrap64 row32 row64 hasref32 modelNonceStore_res_agree
    hAlloc57 halloc havail8 failure initial simInitial cost charges exposed D d0 pad x0 interp hok
    rest own b _ camp ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hpos hw hs hc hinit hm hdistinct hreturned hwt het hmu hnu hguards hready hC (Finset.Subset.refl _)

end AveragedEmitted

#check @Kpole_eq
#check @calls_mul_Kpole_le
#check @redirect_resistance_emitted_table_of_dom
#check @redirect_resistance_emitted_table_closed
#check @redirect_resistance_emitted_compiled_of_dom
#check @redirect_resistance_emitted_compiled_quick
#check @redirect_resistance_emitted_averaged_public_aux_of_dom
#check @redirect_resistance_emitted_averaged_public_aux_quick
#print axioms Kpole_eq
#print axioms calls_mul_Kpole_le
#print axioms redirect_resistance_emitted_table_closed
#print axioms redirect_resistance_emitted_compiled_of_dom
#print axioms redirect_resistance_emitted_compiled_quick
#print axioms redirect_resistance_emitted_averaged_public_aux_of_dom
#print axioms redirect_resistance_emitted_averaged_public_aux_quick

end AspisRREmit
