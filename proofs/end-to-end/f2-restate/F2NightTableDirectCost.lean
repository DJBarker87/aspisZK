import F2NightDirectBound
import F2NightTableReadCost

/-! Combine the direct compiler surcharge with the existing comparison
counts on the same width-16 campaign journal. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night
open HonestCall HonestCall.Rev2 AspisRREnv
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealSimSplit
open AspisRR.RealKSBridge (Decoder)
open AspisRR.TableEnv (modelEnvT RplWire)
open AspisRRRustCtx (rustParser)
open AspisE2E.F2Count AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisE2E.F2Reduction (Inter)
open AspisV8R15.ExactTowerBase (M31Exact)
open ManySpend PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open AspisE2E.F2Reduction (Inter)
open AspisV8R15.ExactTowerBase (M31Exact)
open ManySpend.PublicSampler

section Prefix
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable (ctx : Ctx) (x0 : Public) (O : Ctx → Request → Option Public)
variable (v : WView Q A Seed) (p : Explicit Public Witness Request Publication Q A Ctx)

set_option hygiene false in
local notation "Direct" =>
  compileJDirect RP E v x0 p ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty

def campaignPhaseDirect :
    PermQ M31Exact ((Journal Public Request Publication Q A Ctx Store SimStore × (Nat × Nat)) × List Public) :=
  expand ((Direct).toKQ (Function.uncurry O))

variable (F : PState → PState)

theorem campaignPhaseDirect_eval :
    run F (campaignPhaseDirect RP E ctx x0 O v p) =
      (Direct).eval (Function.uncurry O) (inducedKDF F) := by
  rw [campaignPhaseDirect, expand_run, Inter.run_toKQ]

theorem campaignPhaseDirect_run :
    let z := run F (campaignPhaseDirect RP E ctx x0 O v p)
    (z.1.1, z.2) = run F (campaignPhase RP E ctx x0 O v p) := by
  dsimp only
  rw [campaignPhaseDirect_eval, campaignPhase, expand_run, Inter.run_toKQ, advTree]
  exact compileJDirect_eval RP E v x0 _ _ p ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty

theorem campaignPhaseDirect_queries :
    qs F (campaignPhaseDirect RP E ctx x0 O v p) = qs F (campaignPhase RP E ctx x0 O v p) := by
  rw [campaignPhaseDirect, campaignPhase, expand_queries, expand_queries, Inter.qs_toKQ, Inter.qs_toKQ,
    advTree, compileJDirect_kdfQs]

theorem campaignPhaseDirect_bound :
    let z := run F (campaignPhaseDirect RP E ctx x0 O v p)
    let J := (run F (campaignPhase RP E ctx x0 O v p)).1.journal
    DirectBound OracleState.empty J z.1.2.1 z.1.2.2 := by
  have h := compileJDirect_bound RP E v x0 (Function.uncurry O) (inducedKDF F)
    p ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
  have he := congrArg (fun z => z.1.journal) (campaignPhaseDirect_run RP E ctx x0 O v p F)
  dsimp only at he ⊢
  rw [← he, campaignPhaseDirect_eval]
  exact h

end Prefix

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
local notation "Prefix" => campaignPhase RP Env () x0 (pubOracle (RP).base d.family) (wview d) p

set_option hygiene false in
local notation "Metered" => campaignPhaseDirect RP Env () x0 (pubOracle (RP).base d.family) (wview d) p

theorem campaignPhase_table_directComparisons_le (hb : InClass b Erased) :
    let asks := (run F Metered).1.2.1
    let extra := (run F Metered).1.2.2
    asks ≤ b.work ∧ extra ≤ 3 * (120 * b.calls) * asks := by
  dsimp only
  have h := campaignPhaseDirect_bound RP Env () x0 (pubOracle (RP).base d.family) (wview d) p F
  have hp := campaignPhase_table_patchAttempts rows fallback entry side initial simInitial cost charges
    serialize exposed D x0 p F b d hb
  have hr := campaignPhase_caller_reads RP Env () x0 p F d b hb
  refine ⟨h.1.trans hr, h.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ?_))⟩
  rw [show (OracleState.empty : OracleState Bytes State).patches.length = 0 from rfl, Nat.zero_add]
  exact hp.1.trans (Nat.mul_le_mul_left 120 hp.2)

theorem campaignPhase_table_allComparisons_le
    (hb : InClass b Erased) (hd : d ∈ (DrawLaw).weights.map Prod.fst) :
    let J := (run F Prefix).1.journal
    let reads := b.work + 1252 * b.calls + 1111 * b.submissions
    let attempts := 120 * b.calls
    let asks := (run F Metered).1.2.1
    let extra := (run F Metered).1.2.2
    let baseline := (readJournalMeter J OracleState.empty).2 + (patchJournalMeter J OracleState.empty).2
    baseline + extra ≤ attempts * (3 * reads + attempts) + 3 * attempts * asks ∧
      baseline + extra ≤ attempts * (3 * reads + attempts) + 3 * attempts * b.work := by
  dsimp only
  have h := campaignPhase_table_directComparisons_le rows fallback entry side initial simInitial
    cost charges serialize exposed D x0 p F b d hb
  have hbase := campaignPhase_table_oracleComparisons_le rows fallback entry side initial simInitial
    cost charges serialize exposed dom rest wallet D x0 p F b d hb hd
  exact ⟨Nat.add_le_add hbase h.2,
    Nat.add_le_add hbase (h.2.trans (Nat.mul_le_mul_left _ h.1))⟩

#print axioms campaignPhaseDirect_eval
#print axioms campaignPhaseDirect_run
#print axioms campaignPhaseDirect_queries
#print axioms campaignPhaseDirect_bound
#print axioms campaignPhase_table_directComparisons_le
#print axioms campaignPhase_table_allComparisons_le
end AspisE2E.F2Night
