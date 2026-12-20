import F2NightReadOrigins
import MultiRplPrem

/-! The table provider's simulator read envelope applies to the same
width-16 campaign journal as the caller and verifier read bounds. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2 AspisRREnv
open AspisRR.RealWitnessGame AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealKSBridge (Decoder)
open AspisRR.TableEnv (modelEnvT table_hVerifierReads RplWire)
open AspisRRRustCtx (rustParser)
open AspisE2E.F2Count AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open ManySpend PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend.PublicSampler

variable {α β : Type} [Field α] [Field β] [Fintype α] [Fintype β]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot α β) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : Request → CallCost)
variable (charges : Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
variable (exposed : RplWire → List Bytes)
variable (dom : Finset Bytes) (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (wallet : Law PC50)
variable (D : Decoder) (x0 : AspisRR.Public)
variable (p : Explicit AspisRR.Public (ManySpend.Witness α) Request RplWire Bytes State Unit)
variable (F : PState → PState) (b : Budget)
variable (d : Draw Unit Bytes State (MultiTable.Seed rows))

set_option hygiene false in
local notation "RP" => MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
set_option hygiene false in
local notation "Env" => modelEnvT (F := α) (MultiTable.Seed rows) D rustParser
set_option hygiene false in
local notation "Erased" => forget (inducedKDF F) p
set_option hygiene false in
local notation "DrawLaw" => MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
set_option hygiene false in
local notation "LogAtBind" =>
  entries (run F (campaignPhase RP Env () x0 (pubOracle (RP).base d.family) (wview d) p)).1.journal

theorem campaignPhase_table_sim_reads
    (hb : InClass b Erased) (hd : d ∈ (DrawLaw).weights.map Prod.fst) :
    readsFrom LogAtBind simSide ≤ 1252 * b.calls := by
  rw [campaignPhase_reads_simJournal]
  have hver := table_hVerifierReads (MultiTable.Seed rows) RP DrawLaw D rustParser b Erased hb
  have h := MultiRpl.inst_hReads rows fallback entry side initial simInitial cost charges
    serialize exposed dom b.calls rest wallet Env b.calls (1111 * b.submissions) Erased
    (inClass_callsBelow b Erased hb) hver d hd d.oracle
  exact h.1

theorem campaignPhase_table_total_reads
    (hb : InClass b Erased) (hd : d ∈ (DrawLaw).weights.map Prod.fst) :
    readsFrom LogAtBind (fun _ => true) ≤ b.work + 1252 * b.calls + 1111 * b.submissions := by
  rw [readsFrom_partition]
  have ha := campaignPhase_caller_reads RP Env () x0 p F d b hb
  have hs := campaignPhase_table_sim_reads rows fallback entry side initial simInitial cost charges
    serialize exposed dom rest wallet D x0 p F b d hb hd
  have hv := campaignPhase_rustParser_budget RP D x0 p F d b hb
  exact Nat.add_le_add (Nat.add_le_add ha hs) hv

#print axioms campaignPhase_table_sim_reads
#print axioms campaignPhase_table_total_reads
end AspisE2E.F2Night
