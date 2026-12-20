import F2NightPatchCampaign
import F2NightTableReads
import MultiRplSwap

/-! The table simulator's patch cap holds at every call start. Apply it to
the exact width-16 prefix and retain the bound on the full metered run. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night
open HonestCall HonestCall.Rev2 AspisRREnv
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealSimSplit
open AspisRR.BlitzGlue (CallStart)
open AspisRR.RealKSBridge (Decoder)
open AspisRR.TableEnv (modelEnvT RplWire)
open AspisRRRustCtx (rustParser)
open AspisE2E.F2Count AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open ManySpend PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend.PublicSampler
open AspisRRFastDec

variable {α β : Type} [Field α] [Field β] [Fintype α] [Fintype β]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot α β) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : Request → CallCost)
variable (charges : Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
variable (exposed : RplWire → List Bytes)

set_option hygiene false in
local notation "RP" => MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed

theorem simPhase_table_patchAttempts (i : Nat)
    (a : CallStart AspisRR.Public Request Bytes State Unit WalletStore (MultiTable.Seed rows)) :
    journalUnits .patchAttempt ((simPhaseCall RP i a.context a.request a.statement a.store
      a.samplerCoins a.codeCoins).runFrom a.oracle a.state).journal ≤ 120 := by
  rw [simPhase_patchAttempts]
  exact MultiRpl.inst_providerPatchCapBelow_120 rows fallback entry side initial simInitial
    cost charges serialize exposed (i+1) i (Nat.lt_succ_self i) a

variable (D : Decoder) (x0 : AspisRR.Public)
variable (p : Explicit AspisRR.Public (ManySpend.Witness α) Request RplWire Bytes State Unit)
variable (F : PState → PState) (b : Budget)
variable (d : Draw Unit Bytes State (MultiTable.Seed rows))

set_option hygiene false in
local notation "Env" => modelEnvT (F := α) (MultiTable.Seed rows) D rustParser
set_option hygiene false in
local notation "Erased" => forget (inducedKDF F) p
set_option hygiene false in
local notation "Prefix" => campaignPhase RP Env () x0 (pubOracle (RP).base d.family) (wview d) p

theorem campaignPhase_table_patchAttempts (hb : InClass b Erased) :
    let J := (run F Prefix).1.journal
    journalUnits .patchAttempt J ≤ 120 * journalUnits .publicAnswer J ∧
      journalUnits .publicAnswer J ≤ b.calls := by
  dsimp only
  rw [campaignPhase_eval, advTree]
  exact compileJ_patchAttempts_le RP Env (wview d) x0 _ (inducedKDF F) b.calls 120
    (MultiRpl.inst_providerPatchCapBelow_120 rows fallback entry side initial simInitial
      cost charges serialize exposed b.calls)
    p () (RP).base.initial (RP).base.simInitial 0 0 0 OracleState.empty
    (inClass_callsBelow b Erased hb)

variable {Statement Nullifier : Type}
variable (V : PublicParser AspisRR.Public Statement Nullifier)
variable (coins : Bank.Coins) (charge : BasisCharge) (sym : EncoderCharge)

theorem journalCampaign_table_patchAttempts (hb : InClass b Erased) :
    let meter := (run F (journalCampaign V RP (ManySpend.RplPrem.toInput rustParser) D coins
      charge sym Env () x0 (pubOracle (RP).base d.family) (wview d) p)).2
    meter .patchAttempt ≤ 120 * meter .publicAnswer ∧
      meter .publicAnswer ≤ b.calls ∧ meter .patchAttempt ≤ 120 * b.calls := by
  dsimp only
  rw [journalCampaign_run]
  have h := campaignPhase_table_patchAttempts rows fallback entry side initial simInitial cost charges
    serialize exposed D x0 p F b d hb
  exact ⟨h.1, h.2, h.1.trans (Nat.mul_le_mul_left 120 h.2)⟩

#print axioms simPhase_table_patchAttempts
#print axioms campaignPhase_table_patchAttempts
#print axioms journalCampaign_table_patchAttempts
end AspisE2E.F2Night
