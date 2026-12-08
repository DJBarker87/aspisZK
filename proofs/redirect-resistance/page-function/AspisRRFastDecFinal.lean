import AspisRRAvgDomFinal
import AspisRRFastDecExt

/-! Step (5) of job fd3: Final redirect-resistance theorems (abstract table,
compiled-payment schedule, and averaged-public compiled schedule) instantiated
with the fast randomised extractor `X' := extFast (ManySpend.RplPrem.toInput rustParser) D interp hok`
for an arbitrary interpolation backend `interp` satisfying `InterpOK interp`.

Total concrete error is `(work + submissions + calls) / 2^100 + 1 / 2^126`, plus
the mean over the decoder's coins `Bank.Coins` of the witness advantage term.
No `Dominates` or `AvgDominates` hypothesis remains. -/

namespace AspisRRFastDec

open Classical V1Close
open CompPoly CompPoly.GuruswamiSudan
open AspisWideTower
open PTOP.R2L PTOP.Satisfier
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.OracleResampling (mean)
open AspisV8R19.CausalFirstHitUnionBound (indicator)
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
open AspisRRAvgDom

private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-- Bridge from `AspisRRFastDec.fastExt_avgDominates` to `AspisRRAvgDom.AvgDominates`
with failure bound `1 / 2^126`. -/
theorem extFast_avgDominates {Publication : Type}
    (toIn : Publication → Input) (D : Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) :
    AvgDominates toIn D (extFast toIn D interp hok) (1 / (2 : ℚ) ^ 126) := by
  intro t pub hdom
  have h := fastExt_avgDominates toIn D interp hok t pub hdom
  have heq :
      (fun c' : Bank.Coins =>
        ind (¬ ∃ w' : AspisR1.SpendRelation.Wspend,
          extFast toIn D interp hok c' t pub = some w' ∧ RelS (toIn pub).statement w')) =
      (fun c' : Bank.Coins =>
        indicator (¬ ∃ w' : AspisR1.SpendRelation.Wspend,
          extFast toIn D interp hok c' t pub = some w' ∧ RelS (toIn pub).statement w')) := by
    funext c'
    by_cases hP : ¬ ∃ w' : AspisR1.SpendRelation.Wspend,
        extFast toIn D interp hok c' t pub = some w' ∧ RelS (toIn pub).statement w'
    · simp [ind, indicator, hP]
    · simp [ind, indicator, hP]
  rw [heq]
  have hpow : (1 / 2 : ℚ) ^ 126 = 1 / (2 : ℚ) ^ 126 := by norm_num
  rw [← hpow]
  exact h

section TableFastDec

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Closed abstract-table redirect-resistance theorem for gate-free `OwnCampaign` with the
real Rust verifier (`rustVerdict`) and fast randomised extractor `extFast ... interp hok`,
at any carrier `dom ⊇ rrTableCarrier`. Total concrete error `(work+submissions+calls)/2^100 + 1/2^126`. -/
theorem redirect_resistance_final_table_of_dom_fastDec
    {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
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
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126 +
      mean (fun c' : Bank.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 Cmod
            (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))) :=
  redirect_resistance_final_table_of_avgDom rows fallback entry side
    initial simInitial cost charges serialize exposed D d0 pad x0
    (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok)
    (1 / (2 : ℚ) ^ 126) (by positivity)
    (extFast_avgDominates (ManySpend.RplPrem.toInput rustParser) D interp hok)
    rest own b dom C
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    distinct hrowsTag hpos hw hs hc hm hinit hC hdom

/-- Closed abstract-table redirect-resistance theorem with `extFast ... interp hok`
at the canonical carrier `rrTableCarrier`. -/
theorem redirect_resistance_final_table_fastDec
    {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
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
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126 +
      mean (fun c' : Bank.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 Cmod
            (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))) :=
  redirect_resistance_final_table_avgDom rows fallback entry side
    initial simInitial cost charges serialize exposed D d0 pad x0
    (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok)
    (1 / (2 : ℚ) ^ 126) (by positivity)
    (extFast_avgDominates (ManySpend.RplPrem.toInput rustParser) D interp hok)
    rest own b C
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    distinct hrowsTag hpos hw hs hc hm hinit hC

end TableFastDec

section CompiledAvgFastDec

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-- Closed compiled-schedule redirect-resistance theorem for gate-free `OwnCampaign` with the
real Rust verifier (`rustVerdict`) and fast randomised extractor `extFast ... interp hok`,
at any carrier `dom ⊇ rrTableCarrier`. Total concrete error `(work+submissions+calls)/2^100 + 1/2^126`. -/
theorem redirect_resistance_final_compiled_of_dom_fastDec
    {W : Type}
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
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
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
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126 +
      mean (fun c' : Bank.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 Cmod
            (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))) :=
  redirect_resistance_final_compiled_of_avgDom schedule fallback entry distinct
    platform reserve trailing returned weights_total
    evaluation_total mu nu hmu hnu walletKeys initial simInitial cost charges serialize
    exposed D d0 pad x0
    (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok)
    (1 / (2 : ℚ) ^ 126) (by positivity)
    (extFast_avgDominates (ManySpend.RplPrem.toInput rustParser) D interp hok)
    rest own b dom C
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hpos hw hs hc hm hinit hC hdom

/-- Closed compiled-schedule redirect-resistance theorem with `extFast ... interp hok`
at the canonical carrier `rrTableCarrier`. -/
theorem redirect_resistance_final_compiled_fastDec
    {W : Type}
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
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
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
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126 +
      mean (fun c' : Bank.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 Cmod
            (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))) :=
  redirect_resistance_final_compiled_avgDom schedule fallback entry distinct
    platform reserve trailing returned weights_total
    evaluation_total mu nu hmu hnu walletKeys initial simInitial cost charges serialize
    exposed D d0 pad x0
    (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok)
    (1 / (2 : ℚ) ^ 126) (by positivity)
    (extFast_avgDominates (ManySpend.RplPrem.toInput rustParser) D interp hok)
    rest own b C
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hpos hw hs hc hm hinit hC

/-- Closed averaged-public compiled-schedule redirect-resistance theorem for gate-free
`OwnCampaign` with the real Rust verifier (`rustVerdict`) and fast randomised extractor
`extFast ... interp hok` fixed before the draw `Phi`, at any carrier `dom ⊇ tableUnionCarrier`.
Total concrete error `(work + submissions + calls) / 2^100 + 1 / 2^126`. -/
theorem redirect_resistance_final_averaged_public_of_dom_fastDec
    {I W : Type}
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
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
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
    let A : Bank.Coins → ∀ (p : NonemptyPublicSchedule),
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
            realSourceParser () x0 (camp' (pdOfCompiled sched hnonempty j).1)
            (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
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
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126 +
    mean (fun c' : Bank.Coins =>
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
    D d0 pad x0
    (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok)
    (1 / (2 : ℚ) ^ 126) (by positivity)
    (extFast_avgDominates (ManySpend.RplPrem.toInput rustParser) D interp hok)
    rest own b dom camp
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hpos hw hs hc hinit hm hdistinct hreturned hwt het hmu hnu hguards hready hC hdom

/-- Closed averaged-public compiled-schedule redirect-resistance theorem with
`extFast ... interp hok` at the canonical union carrier `tableUnionCarrier`. -/
theorem redirect_resistance_final_averaged_public_fastDec
    {I W : Type}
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
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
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
    let A : Bank.Coins → ∀ (p : NonemptyPublicSchedule),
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
            realSourceParser () x0 (camp' (pdOfCompiled sched hnonempty j).1)
            (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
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
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126 +
    mean (fun c' : Bank.Coins =>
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
  redirect_resistance_final_averaged_public_avgDom Phi sched hnonempty
    earlyGuard traceGuard guard4 readyFn
    platform reserve trailing
    mu nu walletKeys initial simInitial cost charges serialize exposed
    D d0 pad x0
    (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok)
    (1 / (2 : ℚ) ^ 126) (by positivity)
    (extFast_avgDominates (ManySpend.RplPrem.toInput rustParser) D interp hok)
    rest own b camp
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hpos hw hs hc hinit hm hdistinct hreturned hwt het hmu hnu hguards hready hC

end CompiledAvgFastDec

#check @extFast_avgDominates
#check @redirect_resistance_final_table_of_dom_fastDec
#check @redirect_resistance_final_table_fastDec
#check @redirect_resistance_final_compiled_of_dom_fastDec
#check @redirect_resistance_final_compiled_fastDec
#check @redirect_resistance_final_averaged_public_of_dom_fastDec
#check @redirect_resistance_final_averaged_public_fastDec

#print axioms extFast_avgDominates
#print axioms redirect_resistance_final_table_fastDec
#print axioms redirect_resistance_final_compiled_fastDec
#print axioms redirect_resistance_final_averaged_public_fastDec

end AspisRRFastDec
