import AspisWXRrFinalM2Core
import RrFinalM2AllPay

/-! Statement (2) with ONE extraction and an arbitrary dominating extractor `X'`:
restatement of `RrFinalM2AllPay` for compiled relayer payments (`I3.CompileReturn32`),
replacing `mean (fun c => witnessAdvantageAnyX ... (witnessAdversaryC ...))` by
`witnessAdvantageAnyX ... (witnessAdversaryFirst ... X')` (ONE adversary, at most ONE extraction). -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace AspisWX

open PTOP.R2L PTOP.Satisfier
open V1Close ManySpend ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.RrFinalM2
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealDelivered AspisRR.RealDeliveredB
open AspisRR.RealCoupling AspisRR.RealSimSplit AspisRR.RealAssemble AspisRR.RealKSBridge
open AspisRR.BlitzEvent AspisRR.BlitzBoundary AspisRR.TableEnv AspisRREnv
open AspisR1.OraclePortStoredExperimentC4 (Input)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private abbrev RplWire := ManySpend2.AspisPublication.Publication

private def oneFin0 (p : CompiledPayment) : Fin [p].length := ⟨0, Nat.zero_lt_one⟩

private theorem oneFin_injective (p : CompiledPayment) :
    Function.Injective (fun i : Fin [p].length => (compiledRows [p] i).publicInput) := by
  intro i j _
  have hi : i.val < 1 := i.isLt
  have hj : j.val < 1 := j.isLt
  exact Fin.ext (by omega)

private theorem oneFin_cases {p : CompiledPayment} {P : Fin [p].length → Prop}
    (h : P (oneFin0 p)) : ∀ i : Fin [p].length, P i := by
  intro i
  have hi : i.val < 1 := i.isLt
  have : i = oneFin0 p := Fin.ext (by change i.val = 0; omega)
  rwa [this]

/-- Statement (2) at any finite carrier `dom ⊇ rrTableCarrier ...`, ONE extraction and
arbitrary dominating `X'`.

The theorem holds for any dominating extractor, also for the unbounded classical one, for which the last term can be 1; it becomes a number only for an extractor with a running time, together with the one-wayness assumption.
A complete list decoder is satisfied by enumeration; that a fast published decoder computes the required polynomial is taken from the literature and is not proved in Lean. -/
theorem redirect_resistance_table_compiled_of_dom_first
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
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := RplWire) (Q := Bytes) (A := State))
    (hDom : Dominates (ManySpend.RplPrem.toInput parse) D X')
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : schedule.length ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hC : InClass b C)
    (hdom : rrTableCarrier (compiledRows schedule) fallback entry
      (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
        trailing returned weights_total evaluation_total
        mu nu hmu hnu walletKeys 0 (le_refl 0))
      initial simInitial cost charges serialize exposed D parse pad rest b C ⊆ dom) :
    let rows := compiledRows schedule
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      mu nu hmu hnu walletKeys 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
        (witnessAdversaryFirst RPL Env realSourceParser () x0 C X') :=
  redirect_resistance_table_of_dom_first (compiledRows schedule) fallback entry
    (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      mu nu hmu hnu walletKeys 0 (le_refl 0))
    initial simInitial cost charges serialize exposed D parse pad x0 X' hDom rest b dom C
    distinct (compiledRows_publicInput_tag schedule) hpos hw hs hc hm hinit hC hdom

/-- Statement (2) at the canonical union carrier `dom := rrTableCarrier ... b C`.

The theorem holds for any dominating extractor, also for the unbounded classical one, for which the last term can be 1; it becomes a number only for an extractor with a running time, together with the one-wayness assumption.
A complete list decoder is satisfied by enumeration; that a fast published decoder computes the required polynomial is taken from the literature and is not proved in Lean. -/
theorem redirect_resistance_table_compiled_first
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
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := RplWire) (Q := Bytes) (A := State))
    (hDom : Dominates (ManySpend.RplPrem.toInput parse) D X')
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : schedule.length ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hC : InClass b C) :
    let rows := compiledRows schedule
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      mu nu hmu hnu walletKeys 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let dom := rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
        (witnessAdversaryFirst RPL Env realSourceParser () x0 C X') :=
  redirect_resistance_table_compiled_of_dom_first schedule fallback entry distinct
    platform reserve trailing returned weights_total evaluation_total
    mu nu hmu hnu walletKeys initial simInitial cost charges serialize exposed D parse pad x0 X' hDom
    rest b _ C hpos hw hs hc hm hinit hC Finset.Subset.rfl

/-- `m = 1` compiled-payment corollary at any carrier `dom ⊇ rrTableCarrier ...`.

The theorem holds for any dominating extractor, also for the unbounded classical one, for which the last term can be 1; it becomes a number only for an extractor with a running time, together with the one-wayness assumption.
A complete list decoder is satisfied by enumeration; that a fast published decoder computes the required polynomial is taken from the literature and is not proved in Lean. -/
theorem redirect_resistance_one_compiled_of_dom_first
    (p : CompiledPayment)
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : I3.CompileReturn32 p.payment p.compiled)
    (weights_total : ∀ material key, p.effects.allocateWeights material key = true)
    (evaluation_total : ∀ query, p.effects.allocateEvaluation query = true)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 p.effects.mu 190 p.effects.nu)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := RplWire) (Q := Bytes) (A := State))
    (hDom : Dominates (ManySpend.RplPrem.toInput parse) D X')
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows [p])))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hC : InClass b C)
    (hdom : rrTableCarrier (compiledRows [p]) (oneFin0 p) (fun _ => oneFin0 p)
      (finite_compiled_schedule_side [p] (oneFin0 p) (fun _ => oneFin0 p) (oneFin_injective p)
        platform reserve trailing
        (oneFin_cases returned) (oneFin_cases weights_total) (oneFin_cases evaluation_total)
        p.effects.mu p.effects.nu (oneFin_cases rfl) (oneFin_cases rfl)
        walletKeys 0 (le_refl 0))
      initial simInitial cost charges serialize exposed D parse pad rest b C ⊆ dom) :
    let rows := compiledRows [p]
    let side := finite_compiled_schedule_side [p] (oneFin0 p) (fun _ => oneFin0 p) (oneFin_injective p)
      platform reserve trailing
      (oneFin_cases returned) (oneFin_cases weights_total) (oneFin_cases evaluation_total)
      p.effects.mu p.effects.nu (oneFin_cases rfl) (oneFin_cases rfl)
      walletKeys 0 (le_refl 0)
    let RP := MultiTable.provider rows (oneFin0 p) (fun _ => oneFin0 p) side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows (oneFin0 p) (fun _ => oneFin0 p) side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw p.effects.mu p.effects.nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
        (witnessAdversaryFirst RPL Env realSourceParser () x0 C X') :=
  redirect_resistance_table_compiled_of_dom_first [p] (oneFin0 p) (fun _ => oneFin0 p) (oneFin_injective p)
    platform reserve trailing
    (oneFin_cases returned) (oneFin_cases weights_total) (oneFin_cases evaluation_total)
    p.effects.mu p.effects.nu (oneFin_cases rfl) (oneFin_cases rfl)
    walletKeys initial simInitial cost charges serialize exposed D parse pad x0 X' hDom rest b dom C
    hpos hw hs hc (by change 1 ≤ 2^20; decide) hinit hC hdom

/-- `m = 1` compiled-payment corollary at the canonical union carrier `dom := rrTableCarrier ...`.

The theorem holds for any dominating extractor, also for the unbounded classical one, for which the last term can be 1; it becomes a number only for an extractor with a running time, together with the one-wayness assumption.
A complete list decoder is satisfied by enumeration; that a fast published decoder computes the required polynomial is taken from the literature and is not proved in Lean. -/
theorem redirect_resistance_one_compiled_first
    (p : CompiledPayment)
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : I3.CompileReturn32 p.payment p.compiled)
    (weights_total : ∀ material key, p.effects.allocateWeights material key = true)
    (evaluation_total : ∀ query, p.effects.allocateEvaluation query = true)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 p.effects.mu 190 p.effects.nu)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := RplWire) (Q := Bytes) (A := State))
    (hDom : Dominates (ManySpend.RplPrem.toInput parse) D X')
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows [p])))
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hC : InClass b C) :
    let rows := compiledRows [p]
    let side := finite_compiled_schedule_side [p] (oneFin0 p) (fun _ => oneFin0 p) (oneFin_injective p)
      platform reserve trailing
      (oneFin_cases returned) (oneFin_cases weights_total) (oneFin_cases evaluation_total)
      p.effects.mu p.effects.nu (oneFin_cases rfl) (oneFin_cases rfl)
      walletKeys 0 (le_refl 0)
    let RP := MultiTable.provider rows (oneFin0 p) (fun _ => oneFin0 p) side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows (oneFin0 p) (fun _ => oneFin0 p) side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw p.effects.mu p.effects.nu side.keys
    let dom := rrTableCarrier rows (oneFin0 p) (fun _ => oneFin0 p) side initial simInitial cost charges serialize exposed
      D parse pad rest b C
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
        (witnessAdversaryFirst RPL Env realSourceParser () x0 C X') :=
  redirect_resistance_one_compiled_of_dom_first p platform reserve trailing
    returned weights_total evaluation_total walletKeys initial simInitial cost charges serialize exposed
    D parse pad x0 X' hDom rest b _ C hpos hw hs hc hinit hC Finset.Subset.rfl

end AspisWX
end

#print axioms AspisWX.redirect_resistance_table_compiled_of_dom_first
#print axioms AspisWX.redirect_resistance_table_compiled_first
#print axioms AspisWX.redirect_resistance_one_compiled_of_dom_first
#print axioms AspisWX.redirect_resistance_one_compiled_first
