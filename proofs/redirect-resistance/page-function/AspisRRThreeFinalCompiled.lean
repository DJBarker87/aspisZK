import AspisRRThreeFinalTable
import AspisWXRrFinalM2AllPay

/-!
# AspisRRThreeFinalCompiled: Closed compiled-schedule redirect-resistance theorem

Specializes `AspisRRThreeFinalTable.redirect_resistance_final_table_of_dom` and
`redirect_resistance_final_table` to a finite compiled-payment schedule (`List CompiledPayment`)
via `compiledRows` and `finite_compiled_schedule_side`.
Total concrete error is `(work + submissions + calls) / 2^100` with no `RareEventsMassBound`,
no `epsColl`, and no `epsCircle`.
-/

namespace AspisRRThreeFinal

open Classical
open PTOP.R2L PTOP.Satisfier
open V1Close ManySpend ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.RrFinalM2
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.TableEnv AspisRREnv
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRROwnFree AspisWX AspisRRRustMass
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private abbrev RplWireC := ManySpend2.AspisPublication.Publication

/-- Closed compiled-schedule redirect-resistance theorem for gate-free `OwnCampaign` with the
real Rust verifier (`rustVerdict`), single dominating extractor `X'` (`witnessAdversaryFirst`),
and total concrete error `(work + submissions + calls) / 2^100` at any carrier `dom ⊇ rrTableCarrier`. -/
theorem redirect_resistance_final_compiled_of_dom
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
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWireC → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := RplWireC) (Q := Bytes) (A := State))
    (hDom : Dominates (ManySpend.RplPrem.toInput rustParser) D X')
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply RplWireC))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request RplWireC EntryContext Bytes State Unit)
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
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
      witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
        (witnessAdversaryFirst RPL Env realSourceParser () x0 Cmod X') :=
  redirect_resistance_final_table_of_dom (compiledRows schedule) fallback entry
    (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      mu nu hmu hnu walletKeys 0 (le_refl 0))
    initial simInitial cost charges serialize exposed D d0 pad x0 X' hDom rest own b dom C
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    distinct (compiledRows_publicInput_tag schedule) hpos hw hs hc hm hinit hC hdom

/-- Closed compiled-schedule redirect-resistance theorem at the canonical carrier `rrTableCarrier`. -/
theorem redirect_resistance_final_compiled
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
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWireC → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := RplWireC) (Q := Bytes) (A := State))
    (hDom : Dominates (ManySpend.RplPrem.toInput rustParser) D X')
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply RplWireC))
    (b : HonestCall.Budget)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request RplWireC EntryContext Bytes State Unit)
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
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
      witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
        (witnessAdversaryFirst RPL Env realSourceParser () x0 Cmod X') :=
  redirect_resistance_final_table (compiledRows schedule) fallback entry
    (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      mu nu hmu hnu walletKeys 0 (le_refl 0))
    initial simInitial cost charges serialize exposed D d0 pad x0 X' hDom rest own b C
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    distinct (compiledRows_publicInput_tag schedule) hpos hw hs hc hm hinit hC

#check @redirect_resistance_final_compiled_of_dom
#check @redirect_resistance_final_compiled

#print axioms redirect_resistance_final_compiled_of_dom
#print axioms redirect_resistance_final_compiled

end AspisRRThreeFinal
