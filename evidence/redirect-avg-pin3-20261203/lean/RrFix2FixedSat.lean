import RrFinalM2NonVacuity
import MfFixTwoRows
import SatCall

/-! Concrete two-payment satisfier for the fixed-table redirect-resistance theorem
`ManySpend.RrFinalM2.redirect_resistance_table_compiled` at the frozen pin (`pin3`),
answering Medium Finding B of Audit 20.

Instantiates `redirect_resistance_table_compiled` at the concrete two-payment table
`[withdrawal, transfer]` (`twoExhibitedPaymentsG` at `concreteBaseEffects`, both with
fee 1, distinct public inputs, compile returns, total allocators, and constant availability),
with `twoPayNonReplayCampaign` (tag 2, parses under `realSourceParser`, shares nullifier of
the observed withdrawal statement, and differs from both honest statements),
`parse := ManySpend2.AspisPublication.fullParser`, empty initial wallet stores, and
`walletKeys := PTOP.Satisfier.wallet_product`.

Every hypothesis is discharged except the five named Rust-stdlib/fee library rows
(`std : StdRows3`, `andT : I1.StdFeeAndThenTransfer22`, `andW : I1.StdFeeAndThenWithdrawal22`,
`reserve : I2.StdVecReserveContents`, `trailing : I3.StdU16TrailingZerosAdopted16Nov`). -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical

namespace ManySpend.RrFix2Fixed

open PTOP.R2L PTOP.R2L.Inhab3 PTOP.Satisfier
open V1Close ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.MsFinal2 ManySpend.MfFix
open ManySpend.RrFinalM2
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB
open AspisRR.RealCoupling AspisRR.RealSimSplit AspisRR.RealAssemble AspisRR.RealKSBridge
open AspisRR.BlitzEvent AspisRR.BlitzBoundary AspisRR.TableEnv AspisRREnv
open AspisR1.OraclePortStoredExperimentC4 (Input)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-- Concrete `Compile.SourceEffects` assembled from `SatCall`, `SatAllocation`, `SatWallet`,
and the concrete public guards of `MfFixTwoRows`. -/
def concreteBaseEffects : Compile.SourceEffects where
  allocateWeights := PTOP.Satisfier.allocateWeights
  allocateEvaluation := PTOP.Satisfier.allocateEvaluation
  data := PTOP.Satisfier.Payment.data
  history := PTOP.Satisfier.Payment.initialHistory
  earlyGuard := concreteEarlyGuard
  traceGuard := concreteTraceGuard
  guard4 := concreteGuard4
  store := PTOP.Satisfier.Payment.initialStore
  mu := PTOP.Satisfier.walletMu
  nu := PTOP.Satisfier.walletNu

/-- Concrete compiled relayer withdrawal with fee 1. -/
def concreteWithdrawal (std : StdRows3) (andW : I1.StdFeeAndThenWithdrawal22) : CompiledPayment :=
  exhibitedWithdrawalG std andW concreteBaseEffects

/-- Concrete compiled relayer private transfer with fee 1. -/
def concreteTransfer (std : StdRows3) (andT : I1.StdFeeAndThenTransfer22) : CompiledPayment :=
  exhibitedTransferG std andT concreteBaseEffects

/-- Concrete two-payment schedule `[withdrawal, transfer]`. -/
def concreteTwoSchedule (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    List CompiledPayment :=
  [concreteWithdrawal std andW, concreteTransfer std andT]

theorem concreteWithdrawal_pub_ne_transfer (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    (compiledRow (concreteWithdrawal std andW)).publicInput ≠
      (compiledRow (concreteTransfer std andT)).publicInput :=
  exhibitedWithdrawalG_pub_ne_transferG std andT andW concreteBaseEffects concreteBaseEffects

private def zeroDigest : AspisR1.SemanticPublicWire.Digest := fun _ => 0
private def zeroFrontier : AspisR1.SemanticPublicWire.Frontier := fun _ => zeroDigest
private def zeroBytes32 : AspisR1.SemanticPublicWire.Bytes32 := ⟨List.replicate 32 0, by decide⟩

private def defaultStmt : AspisRREnv.RealStatementTy :=
  AspisR1.SemanticPublicWire.toPublic
    (.transfer
      ⟨zeroDigest, zeroDigest, 0, zeroDigest,
       ⟨0, by decide⟩, zeroFrontier, zeroDigest, zeroFrontier,
       zeroBytes32, zeroBytes32, none,
       ⟨0, by decide⟩, fun _ => 0, fun _ => 0, ⟨0, by decide⟩⟩
      zeroDigest)

/-- Publicly computable parsed statement of an `AspisRR.Public` under `realSourceParser`. -/
def stmtOfPublic (x : AspisRR.Public) : AspisRREnv.RealStatementTy :=
  (realSourceParser.parse x).getD defaultStmt

theorem stmtOfPublic_eq_of_parse (x : AspisRR.Public) (s : AspisRREnv.RealStatementTy)
    (h : realSourceParser.parse x = some s) :
    stmtOfPublic x = s := by
  simp [stmtOfPublic, h]

private theorem fin2_cases {P : Fin 2 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

/-- The submitted publication in the fixed-table satisfier has `tag = 2`, parses under
`realSourceParser`, shares the nullifier of the observed withdrawal statement `s₀`, and
differs from BOTH `s₀` and `s₁`. -/
theorem fixedSat_redirect_form (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (proofBytes : Bytes) (usedKey : State) :
    let s₀ := stmtOfPublic (compiledRow (concreteWithdrawal std andW)).publicInput
    let s₁ := stmtOfPublic (compiledRow (concreteTransfer std andT)).publicInput
    let pub := nonReplayPub s₀ s₁ proofBytes usedKey
    pub.statement.tag = 2 ∧
    realSourceParser.parse pub.statement =
      some (AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁)) ∧
    AspisRR.RealStatement.shares realSourceParser
      (AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁)) s₀ ∧
    AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁) ≠ s₀ ∧
    AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁) ≠ s₁ :=
  nonReplayPub_redirect_form _ _ proofBytes usedKey

/-- Concrete fixed-table two-payment satisfier of `redirect_resistance_table_compiled`
at the table `[withdrawal, transfer]` (fee 1 each) at the frozen pin (`pin3`).
Discharges every hypothesis including `walletKeys` (`PTOP.Satisfier.wallet_product`),
leaving only the five named Rust-stdlib/fee library rows. -/
theorem redirect_resistance_fixed_table_concrete_two_payments
    (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (reserve : I2.StdVecReserveContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (pad : Input) (x0 : AspisRR.Public)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows (concreteTwoSchedule std andT andW))))
    (addr : Bytes) (proofBytes : Bytes) (usedKey : State) :
    let p₀ := concreteWithdrawal std andW
    let p₁ := concreteTransfer std andT
    let schedule : List CompiledPayment := [p₀, p₁]
    let rows := compiledRows schedule
    let s₀ := stmtOfPublic (compiledRow p₀).publicInput
    let s₁ := stmtOfPublic (compiledRow p₁).publicInput
    let C := twoPayNonReplayCampaign addr (compiledRow p₀).publicInput (compiledRow p₁).publicInput
      s₀ s₁ proofBytes usedKey
    let side := finite_compiled_schedule_side schedule ⟨0, Nat.zero_lt_two⟩ twoEntry
      (twoSchedule_distinct p₀ p₁ (concreteWithdrawal_pub_ne_transfer std andT andW))
      std.platformW std.range reserve (stdRows3_mapRow std) std.optEq andT andW trailing
      (fin2_cases (exhibitedWithdrawalG_returned std andW concreteBaseEffects)
        (exhibitedTransferG_returned std andT concreteBaseEffects))
      (fin2_cases PTOP.Satisfier.weights_total PTOP.Satisfier.weights_total)
      (fin2_cases PTOP.Satisfier.evaluation_total PTOP.Satisfier.evaluation_total)
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fin2_cases rfl rfl) (fin2_cases rfl rfl)
      PTOP.Satisfier.wallet_product 0 (le_refl 0)
    let init := emptyWallet PTOP.Satisfier.Payment.initialHistory
    let RP := MultiTable.provider rows ⟨0, Nat.zero_lt_two⟩ twoEntry side
      init init cost charges serialize exposed
    let RPL := MultiRpl.provider rows ⟨0, Nat.zero_lt_two⟩ twoEntry side
      init init cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D ManySpend2.AspisPublication.fullParser
    let wallet := PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys
    let dom := rrTableCarrier rows ⟨0, Nat.zero_lt_two⟩ twoEntry side
      init init cost charges serialize exposed
      D ManySpend2.AspisPublication.fullParser pad rest twoPayBudget C
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom twoPayBudget.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      (4 : ℚ) / (2 : ℚ)^101 +
      AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryC RPL Env realSourceParser () x0 C
            (extPub (ManySpend.RplPrem.toInput ManySpend2.AspisPublication.fullParser) D c))) := by
  have h := redirect_resistance_table_compiled
    [concreteWithdrawal std andW, concreteTransfer std andT]
    ⟨0, Nat.zero_lt_two⟩ twoEntry
    (twoSchedule_distinct (concreteWithdrawal std andW) (concreteTransfer std andT)
      (concreteWithdrawal_pub_ne_transfer std andT andW))
    std.platformW std.range reserve (stdRows3_mapRow std) std.optEq andT andW trailing
    (fin2_cases (exhibitedWithdrawalG_returned std andW concreteBaseEffects)
      (exhibitedTransferG_returned std andT concreteBaseEffects))
    (fin2_cases PTOP.Satisfier.weights_total PTOP.Satisfier.weights_total)
    (fin2_cases PTOP.Satisfier.evaluation_total PTOP.Satisfier.evaluation_total)
    PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
    (fin2_cases rfl rfl) (fin2_cases rfl rfl)
    PTOP.Satisfier.wallet_product
    (emptyWallet PTOP.Satisfier.Payment.initialHistory)
    (emptyWallet PTOP.Satisfier.Payment.initialHistory)
    cost charges serialize exposed
    D ManySpend2.AspisPublication.fullParser pad x0 rest twoPayBudget
    (twoPayNonReplayCampaign addr
      (compiledRow (concreteWithdrawal std andW)).publicInput
      (compiledRow (concreteTransfer std andT)).publicInput
      (stmtOfPublic (compiledRow (concreteWithdrawal std andW)).publicInput)
      (stmtOfPublic (compiledRow (concreteTransfer std andT)).publicInput)
      proofBytes usedKey)
    (by decide) (by decide) (by decide) (by decide) (by change 2 ≤ 2^20; decide)
    (emptyWallet_len_le PTOP.Satisfier.Payment.initialHistory)
    (twoPayNonReplayCampaign_inClass addr _ _ _ _ proofBytes usedKey)
  have h4 : ((twoPayBudget.work + twoPayBudget.submissions + twoPayBudget.calls : Nat) : ℚ) = (4 : ℚ) := by
    norm_num [twoPayBudget, ManySpend.RplBound.mkBudget]
  simpa only [h4] using h

end ManySpend.RrFix2Fixed
end

#print axioms ManySpend.RrFix2Fixed.concreteWithdrawal_pub_ne_transfer
#print axioms ManySpend.RrFix2Fixed.fixedSat_redirect_form
#print axioms ManySpend.RrFix2Fixed.redirect_resistance_fixed_table_concrete_two_payments
