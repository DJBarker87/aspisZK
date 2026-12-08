import AspisRRAvgDomTable
import AspisRRThreeFinalAvg

/-! Step (4) of job fd3: Final redirect-resistance theorems (abstract table,
compiled-payment schedule, and averaged-public compiled schedule) with the real
Rust verifier (`rustVerdict`, `adm`, `pubOf d0`, `rustParser`), gate-free
`OwnCampaign`, and a randomised extractor `X' : Coins' → Extractor` satisfying
`AvgDominates (ManySpend.RplPrem.toInput rustParser) D X' δ`.

Total concrete error is `(work + submissions + calls) / 2^100 + δ`, plus the
mean over `c' : Coins'` of the witness advantage term. In the averaged-public
form, `X' : Coins' → Extractor` is fixed before the draw `Phi`. -/

namespace AspisRRAvgDom

open Classical V1Close
open PTOP.R2L PTOP.Satisfier
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.OracleResampling (mean)
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.RrFinalM2 ManySpend.RrFix
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.TableEnv AspisRREnv
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRROwnFree AspisWX AspisRRRustMass
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK)

private abbrev RplWire := ManySpend2.AspisPublication.Publication

section TableFinal

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Closed abstract-table redirect-resistance theorem for `CtxCampaign` with the real Rust
verifier (`rustVerdict`, `adm`, `pubOf d0`, `rustParser`), without `hA` and without
`ClaimsBoxOK`, using a randomised extractor `X'` satisfying `AvgDominates` and
`witnessAdversaryFirst`, with total concrete error `(work + submissions + calls) / 2^100 + δ`. -/
theorem redirect_resistance_rust_table_final_first_of_avgDom
    {Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := RplWire) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput rustParser) D X' δ)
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
      (ctxRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + δ +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0
            (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C) (X' c'))) := by
  dsimp only
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
  have hModel := redirect_resistance_table_of_avgDom_first rows fallback entry side
    initial simInitial cost charges serialize exposed D rustParser pad x0 X' δ hδ hDom rest b dom
    (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C)
    distinct hrowsTag hpos hw hs hc hm hinit (inClass_toModel (pubOf d0) adm b C hC) hdom
  have hHalf :
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 =
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 := by ring
  by_cases hBox : ClaimsBoxOK
  · have hInert := multiTable_observeInert rows fallback entry side initial simInitial cost charges serialize exposed
    have hCouple := rust_redirect_mass_le_model_add_disagreeSym RP.base hInert Env realSourceParser
      (pubOf d0) adm rustVerdict () C lawB
    have hDis := disagreeSym_mass_le_rust rows fallback entry side initial simInitial
      cost charges serialize exposed D d0 pad rest b dom C
      ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
      hBox hw hs hc hC hdom
    dsimp only [realLog] at hModel
    dsimp only at hDis
    linarith
  · have hzero : lawB.mass (fun d => RedirectContract RP.base realSourceParser
        (ctxRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict () C d)) = 0 :=
      law_mass_eq_zero_of_false lawB _ (fun d =>
        not_redirectContract_ctxRealLog_of_false RP.base realSourceParser
          (fun _ _ => ()) (pubOf d0) rustVerdict () C d
          (fun s => rustVerdict_false_of_not_claimsBoxOK ContractNe hBox s d.oracle))
    have hModelNN : 0 ≤ lawB.mass (fun d => RedirectContract RP.base realSourceParser
        (realLog RP Env () (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C) d)) :=
      law_mass_nonneg lawB _
    have hErrNN : (0 : ℚ) ≤ ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 := by
      positivity
    linarith

/-- Closed abstract-table redirect-resistance theorem for gate-free `OwnCampaign` with the
real Rust verifier (`rustVerdict`), randomised extractor `X'` satisfying `AvgDominates`
(`witnessAdversaryFirst`), and total concrete error `(work + submissions + calls) / 2^100 + δ`
at any carrier `dom ⊇ rrTableCarrier`. -/
theorem redirect_resistance_final_table_of_avgDom
    {W Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := RplWire) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput rustParser) D X' δ)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply RplWire))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request RplWire EntryContext Bytes State Unit)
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
    (hC : OwnInClass own b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D rustParser pad rest b
      (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) own C () 0)) ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let Cctx := inlineFree (fun _ _ => ()) own C () 0
    let Cmod := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser
      (ownRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict own () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + δ +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 Cmod (X' c'))) := by
  dsimp only
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
  exact own_redirect_mass_le_of_inline_bound RP.base realSourceParser (fun _ _ => ())
    (pubOf d0) rustVerdict own b () C lawB _ hC (fun hctx =>
      redirect_resistance_rust_table_final_first_of_avgDom rows fallback entry side
        initial simInitial cost charges serialize exposed D d0 pad x0 X' δ hδ hDom rest b dom
        (inlineFree (fun _ _ => ()) own C () 0)
        ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
        distinct hrowsTag hpos hw hs hc hm hinit hctx hdom)

/-- Closed abstract-table redirect-resistance theorem with `AvgDominates` at the
canonical carrier `rrTableCarrier`. -/
theorem redirect_resistance_final_table_avgDom
    {W Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := RplWire) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput rustParser) D X' δ)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply RplWire))
    (b : HonestCall.Budget)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request RplWire EntryContext Bytes State Unit)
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
    (hC : OwnInClass own b C) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let Cctx := inlineFree (fun _ _ => ()) own C () 0
    let Cmod := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx
    let dom := rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D rustParser pad rest b Cmod
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser
      (ownRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict own () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + δ +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 Cmod (X' c'))) :=
  redirect_resistance_final_table_of_avgDom rows fallback entry side
    initial simInitial cost charges serialize exposed D d0 pad x0 X' δ hδ hDom rest own b
    (rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D rustParser pad rest b
      (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) own C () 0)))
    C ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    distinct hrowsTag hpos hw hs hc hm hinit hC (Finset.Subset.refl _)

end TableFinal

section CompiledAvgFinal

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-- Closed compiled-schedule redirect-resistance theorem for gate-free `OwnCampaign` with the
real Rust verifier (`rustVerdict`), randomised extractor `X'` satisfying `AvgDominates`
(`witnessAdversaryFirst`), and total concrete error `(work + submissions + calls) / 2^100 + δ`
at any carrier `dom ⊇ rrTableCarrier`. -/
theorem redirect_resistance_final_compiled_of_avgDom
    {W Coins' : Type} [Fintype Coins'] [Nonempty Coins']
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
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := RplWire) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput rustParser) D X' δ)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply RplWire))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request RplWire EntryContext Bytes State Unit)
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
    (hC : OwnInClass own b C)
    (hdom : rrTableCarrier (compiledRows schedule) fallback entry
      (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
        trailing returned weights_total evaluation_total
        mu nu hmu hnu walletKeys 0 (le_refl 0))
      initial simInitial cost charges serialize exposed D rustParser pad rest b
      (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) own C () 0)) ⊆ dom) :
    let rows := compiledRows schedule
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      mu nu hmu hnu walletKeys 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let Cctx := inlineFree (fun _ _ => ()) own C () 0
    let Cmod := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser
      (ownRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict own () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + δ +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 Cmod (X' c'))) :=
  redirect_resistance_final_table_of_avgDom (compiledRows schedule) fallback entry
    (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      mu nu hmu hnu walletKeys 0 (le_refl 0))
    initial simInitial cost charges serialize exposed D d0 pad x0 X' δ hδ hDom rest own b dom C
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    distinct (compiledRows_publicInput_tag schedule) hpos hw hs hc hm hinit hC hdom

/-- Closed compiled-schedule redirect-resistance theorem with `AvgDominates` at the
canonical carrier `rrTableCarrier`. -/
theorem redirect_resistance_final_compiled_avgDom
    {W Coins' : Type} [Fintype Coins'] [Nonempty Coins']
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
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := RplWire) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput rustParser) D X' δ)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply RplWire))
    (b : HonestCall.Budget)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request RplWire EntryContext Bytes State Unit)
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
    (hC : OwnInClass own b C) :
    let rows := compiledRows schedule
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      mu nu hmu hnu walletKeys 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let Cctx := inlineFree (fun _ _ => ()) own C () 0
    let Cmod := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx
    let dom := rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D rustParser pad rest b Cmod
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser
      (ownRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict own () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + δ +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 Cmod (X' c'))) :=
  redirect_resistance_final_compiled_of_avgDom schedule fallback entry distinct
    platform reserve trailing returned weights_total
    evaluation_total mu nu hmu hnu walletKeys initial simInitial cost charges serialize
    exposed D d0 pad x0 X' δ hδ hDom rest own b
    (rrTableCarrier (compiledRows schedule) fallback entry
      (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
        trailing returned weights_total evaluation_total
        mu nu hmu hnu walletKeys 0 (le_refl 0))
      initial simInitial cost charges serialize exposed D rustParser pad rest b
      (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) own C () 0)))
    C ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hpos hw hs hc hm hinit hC (Finset.Subset.refl _)

private theorem tableLawExp_mean_comm {T Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (law : HonestCall.Law T) (g : Coins' → T → ℚ) :
    tableLawExp law (fun x => mean (fun c' : Coins' => g c' x)) =
      mean (fun c' : Coins' => tableLawExp law (fun x => g c' x)) := by
  unfold tableLawExp
  rw [← AspisRR.RealAssembleFinal.cmean_eq_mean, AspisRR.RealAssemble.cmean_wsum g law.weights]
  simp only [AspisRR.RealAssembleFinal.cmean_eq_mean]

/-- Closed averaged-public compiled-schedule redirect-resistance theorem for gate-free
`OwnCampaign` with the real Rust verifier (`rustVerdict`), randomised extractor
`X' : Coins' → Extractor` fixed before the draw `Phi` and satisfying `AvgDominates`,
and total concrete error `(work + submissions + calls) / 2^100 + δ` at any carrier
`dom ⊇ tableUnionCarrier`. -/
theorem redirect_resistance_final_averaged_public_of_avgDom
    {I W Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := RplWire) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput rustParser) D X' δ)
    (rest : ∀ xs : List TypedPublic,
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (own : List TypedPublic → Nat → Unit → AspisRR.Public → W →
      Program Bytes State (Reply RplWire))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (camp : List TypedPublic →
      OwnCampaign AspisRR.Public W ManySpend.Request RplWire EntryContext Bytes State Unit)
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
      I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) material key,
      (sched i)[j].effects.allocateWeights material key = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) query,
      (sched i)[j].effects.allocateEvaluation query = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.mu = mu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.nu = nu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.earlyGuard = earlyGuard ∧
      (sched i)[j].effects.traceGuard = traceGuard ∧
      (sched i)[j].effects.guard4 = guard4)
    (hready : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (t : Nat),
      ((sched i)[j].effects.data t).available = readyFn t)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i))) b (camp (publicSchedule (sched i))))
    (hdom : tableUnionCarrier (Phi.weights.map Prod.fst) (fun i' =>
      if hi' : i' ∈ Phi.weights.map Prod.fst then
        let pd := pdOfCompiled sched hnonempty
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => readyFn)
          (fun _ _ => true) (fun _ => true)
          pd (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i'
        let side' := compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
          platform reserve trailing mu nu walletKeys i'
          (hdistinct i' hi') (hreturned i' hi') (hwt i' hi') (het i' hi')
          (hmu i' hi') (hnu i' hi') (hguards i' hi') (hready i' hi')
        rrTableCarrier rows
          (fixedFallback (pd i').1.length (pd i').2)
          (fixedEntry (pd i').1.length (pd i').2)
          side' initial simInitial cost charges serialize exposed D rustParser pad
          (rest (pd i').1) b
          (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
            (inlineFree (fun _ _ => ()) (own (pd i').1) (camp (pd i').1) () 0))
      else ∅) ⊆ dom) :
    let camp' : List TypedPublic →
        Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit :=
      fun xs => toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) (own xs) (camp xs) () 0)
    let A : Coins' → ∀ (p : NonemptyPublicSchedule),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
          (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p.1)) :=
      fun c' p =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ pdOfCompiled sched hnonempty j = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : pdOfCompiled sched hnonempty j = p := h.choose_spec.2
          hpd ▸ witnessAdversaryFirst
            (MultiRpl.provider
              (avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
                (fun p => p.1.length)
                (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
                (fun p => pubInOfSchedule p.1)
                (fun _ _ _ => readyFn)
                (fun _ _ => true) (fun _ => true)
                (pdOfCompiled sched hnonempty)
                (witOfCompiled sched hnonempty)
                (walOfCompiled sched hnonempty) j)
              (fixedFallback (pdOfCompiled sched hnonempty j).1.length (pdOfCompiled sched hnonempty j).2)
              (fixedEntry (pdOfCompiled sched hnonempty j).1.length (pdOfCompiled sched hnonempty j).2)
              (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
                platform reserve trailing mu nu walletKeys j
                (hdistinct j hj) (hreturned j hj) (hwt j hj) (het j hj)
                (hmu j hj) (hnu j hj) (hguards j hj) (hready j hj))
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F)
              (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4
                (pdOfCompiled sched hnonempty j).1)) D rustParser)
            realSourceParser () x0 (camp' (pdOfCompiled sched hnonempty j).1) (X' c')
        else fun _ => .done []
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => readyFn)
          (fun _ _ => true) (fun _ => true)
          (pdOfCompiled sched hnonempty)
          (witOfCompiled sched hnonempty)
          (walOfCompiled sched hnonempty) i
        let RP := MultiTable.provider rows
          (fixedFallback (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
          (fixedEntry (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
          (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
            platform reserve trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu
          (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
            platform reserve trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
          (rest (pdOfCompiled sched hnonempty i).1) wallet
        lawB.mass (fun d => RedirectContract RP.base realSourceParser
          (ownRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict
            (own (pdOfCompiled sched hnonempty i).1) ()
            (camp (pdOfCompiled sched hnonempty i).1) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + δ +
    mean (fun c' : Coins' =>
      tableLawExp Phi (fun i =>
        if hi : i ∈ Phi.weights.map Prod.fst then
          let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
            (fun p => p.1.length)
            (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
            (fun p => pubInOfSchedule p.1)
            (fun _ _ _ => readyFn)
            (fun _ _ => true) (fun _ => true)
            (pdOfCompiled sched hnonempty)
            (witOfCompiled sched hnonempty)
            (walOfCompiled sched hnonempty) i
          let RPL := MultiRpl.provider rows
            (fixedFallback (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
            (fixedEntry (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
            (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
              platform reserve trailing mu nu walletKeys i
              (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
              (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
            initial simInitial cost charges serialize exposed
          let wallet := PublicCampaign.walletLaw mu nu
            (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
              platform reserve trailing mu nu walletKeys i
              (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
              (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)).keys
          let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
            (rest (pdOfCompiled sched hnonempty i).1) wallet
          witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
            (A c' (pdOfCompiled sched hnonempty i))
        else 0)) := by
  intro camp' A
  let g : Coins' → I → ℚ := fun c' i =>
    if hi : i ∈ Phi.weights.map Prod.fst then
      let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
        (fun p => p.1.length)
        (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
        (fun p => pubInOfSchedule p.1)
        (fun _ _ _ => readyFn)
        (fun _ _ => true) (fun _ => true)
        (pdOfCompiled sched hnonempty)
        (witOfCompiled sched hnonempty)
        (walOfCompiled sched hnonempty) i
      let RPL := MultiRpl.provider rows
        (fixedFallback (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
        (fixedEntry (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
        (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
          platform reserve trailing mu nu walletKeys i
          (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
          (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
        initial simInitial cost charges serialize exposed
      let wallet := PublicCampaign.walletLaw mu nu
        (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
          platform reserve trailing mu nu walletKeys i
          (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
          (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)).keys
      let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
        (rest (pdOfCompiled sched hnonempty i).1) wallet
      witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
        (A c' (pdOfCompiled sched hnonempty i))
    else 0
  rw [← tableLawExp_mean_comm Phi g]
  apply tableLawExp_le_const_add Phi _ _ (((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + δ)
  intro i hi
  simp only [hi, ↓reduceDIte, g]
  have hsub := Finset.Subset.trans (subset_tableUnionCarrier (Phi.weights.map Prod.fst) _ i hi) hdom
  simp only [hi, ↓reduceDIte] at hsub
  have hdistinct_i : Function.Injective (fun j =>
      (avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
        (fun p => p.1.length)
        (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
        (fun p => pubInOfSchedule p.1)
        (fun _ _ _ => readyFn)
        (fun _ _ => true) (fun _ => true)
        (pdOfCompiled sched hnonempty)
        (witOfCompiled sched hnonempty)
        (walOfCompiled sched hnonempty) i j).publicInput) := by
    intro j₁ j₂ hpub
    have h₁ := congrArg Multi.Row.publicInput
      (avgRow_eq_compiledRow earlyGuard traceGuard guard4 readyFn (sched i) (hnonempty i)
        (hguards i hi) (hready i hi) (hwt i hi) (het i hi) j₁)
    have h₂ := congrArg Multi.Row.publicInput
      (avgRow_eq_compiledRow earlyGuard traceGuard guard4 readyFn (sched i) (hnonempty i)
        (hguards i hi) (hready i hi) (hwt i hi) (het i hi) j₂)
    have hidx := hdistinct i hi (h₁.symm.trans (hpub.trans h₂))
    exact Fin.ext (congrArg (fun k : Fin (sched i).length => k.val) hidx)
  have hpt := redirect_resistance_final_table_of_avgDom
    (avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
      (fun p => p.1.length)
      (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
      (fun p => pubInOfSchedule p.1)
      (fun _ _ _ => readyFn)
      (fun _ _ => true) (fun _ => true)
      (pdOfCompiled sched hnonempty)
      (witOfCompiled sched hnonempty)
      (walOfCompiled sched hnonempty) i)
    (fixedFallback (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
    (fixedEntry (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
    (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
      platform reserve trailing mu nu walletKeys i
      (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
      (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
    initial simInitial cost charges serialize exposed
    D d0 pad x0 X' δ hδ hDom
    (rest (pdOfCompiled sched hnonempty i).1)
    (own (pdOfCompiled sched hnonempty i).1) b dom
    (camp (pdOfCompiled sched hnonempty i).1)
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hdistinct_i
    (fun j => pubInOfSchedule_tag (pdOfCompiled sched hnonempty i).1 j)
    hpos hw hs hc
    (by simpa [pdOfCompiled, publicSchedule_length] using hm i hi)
    hinit
    (hC i hi)
    hsub
  have hAeq : ∀ c' : Coins',
      witnessAdversaryFirst
        (MultiRpl.provider
          (avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
            (fun p => p.1.length)
            (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
            (fun p => pubInOfSchedule p.1)
            (fun _ _ _ => readyFn)
            (fun _ _ => true) (fun _ => true)
            (pdOfCompiled sched hnonempty)
            (witOfCompiled sched hnonempty)
            (walOfCompiled sched hnonempty) i)
          (fixedFallback (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
          (fixedEntry (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
          (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
            platform reserve trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
          initial simInitial cost charges serialize exposed)
        (modelEnvT (F := F)
          (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4
            (pdOfCompiled sched hnonempty i).1)) D rustParser)
        realSourceParser () x0 (camp' (pdOfCompiled sched hnonempty i).1) (X' c') =
      A c' (pdOfCompiled sched hnonempty i) := by
    intro c'
    have hex : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧
        pdOfCompiled sched hnonempty j = pdOfCompiled sched hnonempty i := ⟨i, hi, rfl⟩
    dsimp only [A]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hgen : ∀ (p₁ p₂ : NonemptyPublicSchedule) (hp : p₁ = p₂)
        (w₁ : Fin p₁.1.length → ManySpend.Witness F) (w₂ : Fin p₂.1.length → ManySpend.Witness F)
        (wl₁ : Fin p₁.1.length → WalletStore) (wl₂ : Fin p₂.1.length → WalletStore)
        (s₁ : Multi.ScheduleSide
          (avgRowAt (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
            (fun p => p.1.length)
            (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
            (fun p => pubInOfSchedule p.1)
            (fun _ _ _ => readyFn) (fun _ _ => true) (fun _ => true) p₁ w₁ wl₁)
          (fixedFallback p₁.1.length p₁.2) (fixedEntry p₁.1.length p₁.2) mu nu 0)
        (s₂ : Multi.ScheduleSide
          (avgRowAt (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
            (fun p => p.1.length)
            (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
            (fun p => pubInOfSchedule p.1)
            (fun _ _ _ => readyFn) (fun _ _ => true) (fun _ => true) p₂ w₂ wl₂)
          (fixedFallback p₂.1.length p₂.2) (fixedEntry p₂.1.length p₂.2) mu nu 0),
        witnessAdversaryFirst
          (MultiRpl.provider
            (avgRowAt (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
              (fun p => p.1.length)
              (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
              (fun p => pubInOfSchedule p.1)
              (fun _ _ _ => readyFn) (fun _ _ => true) (fun _ => true) p₂ w₂ wl₂)
            (fixedFallback p₂.1.length p₂.2) (fixedEntry p₂.1.length p₂.2) s₂
            initial simInitial cost charges serialize exposed)
          (modelEnvT (F := F)
            (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p₂.1)) D rustParser)
          realSourceParser () x0 (camp' p₂.1) (X' c') =
        Eq.ndrec (motive := fun q : NonemptyPublicSchedule =>
            WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
              (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 q.1)))
          (witnessAdversaryFirst
            (MultiRpl.provider
              (avgRowAt (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
                (fun p => p.1.length)
                (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
                (fun p => pubInOfSchedule p.1)
                (fun _ _ _ => readyFn) (fun _ _ => true) (fun _ => true) p₁ w₁ wl₁)
              (fixedFallback p₁.1.length p₁.2) (fixedEntry p₁.1.length p₁.2) s₁
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F)
              (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p₁.1)) D rustParser)
            realSourceParser () x0 (camp' p₁.1) (X' c'))
          hp := by
      intro p₁ p₂ hp
      subst hp
      intro w₁ w₂ wl₁ wl₂ s₁ s₂
      exact table_witnessAdversaryFirst_eq_of_samePublicFace
        (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p₁.1))
        _ _ realSourceParser D rustParser x0 (camp' p₁.1) (X' c')
        (avgRpl_samePublicFace (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => readyFn)
          (fun p => fixedFallback p.1.length p.2)
          (fun p => fixedEntry p.1.length p.2)
          (fun _ _ => true) (fun _ => true)
          serialize initial simInitial cost charges exposed p₁ w₂ w₁ wl₂ wl₁ s₂ s₁)
    exact hgen (pdOfCompiled sched hnonempty hex.choose) (pdOfCompiled sched hnonempty i)
      hex.choose_spec.2
      (witOfCompiled sched hnonempty hex.choose) (witOfCompiled sched hnonempty i)
      (walOfCompiled sched hnonempty hex.choose) (walOfCompiled sched hnonempty i)
      (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
        platform reserve trailing mu nu walletKeys hex.choose
        (hdistinct hex.choose hex.choose_spec.1) (hreturned hex.choose hex.choose_spec.1)
        (hwt hex.choose hex.choose_spec.1) (het hex.choose hex.choose_spec.1)
        (hmu hex.choose hex.choose_spec.1) (hnu hex.choose hex.choose_spec.1)
        (hguards hex.choose hex.choose_spec.1) (hready hex.choose hex.choose_spec.1))
      (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
        platform reserve trailing mu nu walletKeys i
        (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
        (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
  dsimp only at hpt
  refine hpt.trans (le_of_eq ?_)
  apply congrArg (fun t => ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + δ + t)
  apply congrArg mean
  funext c'
  exact congrArg (witnessAdvantageAnyX _ _ _ _) (hAeq c')

/-- Closed averaged-public compiled-schedule redirect-resistance theorem with
`AvgDominates` at the canonical union carrier `tableUnionCarrier`. -/
theorem redirect_resistance_final_averaged_public_avgDom
    {I W Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := RplWire) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput rustParser) D X' δ)
    (rest : ∀ xs : List TypedPublic,
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (own : List TypedPublic → Nat → Unit → AspisRR.Public → W →
      Program Bytes State (Reply RplWire))
    (b : HonestCall.Budget)
    (camp : List TypedPublic →
      OwnCampaign AspisRR.Public W ManySpend.Request RplWire EntryContext Bytes State Unit)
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
      I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) material key,
      (sched i)[j].effects.allocateWeights material key = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) query,
      (sched i)[j].effects.allocateEvaluation query = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.mu = mu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.nu = nu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.earlyGuard = earlyGuard ∧
      (sched i)[j].effects.traceGuard = traceGuard ∧
      (sched i)[j].effects.guard4 = guard4)
    (hready : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (t : Nat),
      ((sched i)[j].effects.data t).available = readyFn t)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i))) b (camp (publicSchedule (sched i)))) :
    let dom := tableUnionCarrier (Phi.weights.map Prod.fst) (fun i' =>
      if hi' : i' ∈ Phi.weights.map Prod.fst then
        let pd := pdOfCompiled sched hnonempty
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => readyFn)
          (fun _ _ => true) (fun _ => true)
          pd (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i'
        let side' := compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
          platform reserve trailing mu nu walletKeys i'
          (hdistinct i' hi') (hreturned i' hi') (hwt i' hi') (het i' hi')
          (hmu i' hi') (hnu i' hi') (hguards i' hi') (hready i' hi')
        rrTableCarrier rows
          (fixedFallback (pd i').1.length (pd i').2)
          (fixedEntry (pd i').1.length (pd i').2)
          side' initial simInitial cost charges serialize exposed D rustParser pad
          (rest (pd i').1) b
          (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
            (inlineFree (fun _ _ => ()) (own (pd i').1) (camp (pd i').1) () 0))
      else ∅)
    let camp' : List TypedPublic →
        Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit :=
      fun xs => toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) (own xs) (camp xs) () 0)
    let A : Coins' → ∀ (p : NonemptyPublicSchedule),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
          (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p.1)) :=
      fun c' p =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ pdOfCompiled sched hnonempty j = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : pdOfCompiled sched hnonempty j = p := h.choose_spec.2
          hpd ▸ witnessAdversaryFirst
            (MultiRpl.provider
              (avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
                (fun p => p.1.length)
                (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
                (fun p => pubInOfSchedule p.1)
                (fun _ _ _ => readyFn)
                (fun _ _ => true) (fun _ => true)
                (pdOfCompiled sched hnonempty)
                (witOfCompiled sched hnonempty)
                (walOfCompiled sched hnonempty) j)
              (fixedFallback (pdOfCompiled sched hnonempty j).1.length (pdOfCompiled sched hnonempty j).2)
              (fixedEntry (pdOfCompiled sched hnonempty j).1.length (pdOfCompiled sched hnonempty j).2)
              (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
                platform reserve trailing mu nu walletKeys j
                (hdistinct j hj) (hreturned j hj) (hwt j hj) (het j hj)
                (hmu j hj) (hnu j hj) (hguards j hj) (hready j hj))
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F)
              (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4
                (pdOfCompiled sched hnonempty j).1)) D rustParser)
            realSourceParser () x0 (camp' (pdOfCompiled sched hnonempty j).1) (X' c')
        else fun _ => .done []
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => readyFn)
          (fun _ _ => true) (fun _ => true)
          (pdOfCompiled sched hnonempty)
          (witOfCompiled sched hnonempty)
          (walOfCompiled sched hnonempty) i
        let RP := MultiTable.provider rows
          (fixedFallback (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
          (fixedEntry (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
          (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
            platform reserve trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu
          (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
            platform reserve trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
          (rest (pdOfCompiled sched hnonempty i).1) wallet
        lawB.mass (fun d => RedirectContract RP.base realSourceParser
          (ownRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict
            (own (pdOfCompiled sched hnonempty i).1) ()
            (camp (pdOfCompiled sched hnonempty i).1) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + δ +
    mean (fun c' : Coins' =>
      tableLawExp Phi (fun i =>
        if hi : i ∈ Phi.weights.map Prod.fst then
          let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
            (fun p => p.1.length)
            (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
            (fun p => pubInOfSchedule p.1)
            (fun _ _ _ => readyFn)
            (fun _ _ => true) (fun _ => true)
            (pdOfCompiled sched hnonempty)
            (witOfCompiled sched hnonempty)
            (walOfCompiled sched hnonempty) i
          let RPL := MultiRpl.provider rows
            (fixedFallback (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
            (fixedEntry (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
            (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
              platform reserve trailing mu nu walletKeys i
              (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
              (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
            initial simInitial cost charges serialize exposed
          let wallet := PublicCampaign.walletLaw mu nu
            (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
              platform reserve trailing mu nu walletKeys i
              (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
              (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)).keys
          let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
            (rest (pdOfCompiled sched hnonempty i).1) wallet
          witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
            (A c' (pdOfCompiled sched hnonempty i))
        else 0)) :=
  redirect_resistance_final_averaged_public_of_avgDom Phi sched hnonempty
    earlyGuard traceGuard guard4 readyFn
    platform reserve trailing
    mu nu walletKeys initial simInitial cost charges serialize exposed
    D d0 pad x0 X' δ hδ hDom rest own b _ camp
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hpos hw hs hc hinit hm hdistinct hreturned hwt het hmu hnu hguards hready hC
    (Finset.Subset.refl _)

end CompiledAvgFinal

#check @redirect_resistance_rust_table_final_first_of_avgDom
#check @redirect_resistance_final_table_of_avgDom
#check @redirect_resistance_final_table_avgDom
#check @redirect_resistance_final_compiled_of_avgDom
#check @redirect_resistance_final_compiled_avgDom
#check @redirect_resistance_final_averaged_public_of_avgDom
#check @redirect_resistance_final_averaged_public_avgDom

#print axioms redirect_resistance_final_table_avgDom
#print axioms redirect_resistance_final_compiled_avgDom
#print axioms redirect_resistance_final_averaged_public_avgDom

end AspisRRAvgDom
