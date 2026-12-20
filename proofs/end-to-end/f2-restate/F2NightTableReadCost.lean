import F2NightReadCompare
import F2NightTablePatchCost

/-! Read and installation comparison counts on the same table campaign
prefix that feeds first contact. -/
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
open ManySpend PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend.PublicSampler

theorem readJournalMeter_scrub {Public Request Publication Q A Ctx : Type} [DecidableEq Q]
    (x0 : Public) (J : List (JournalEntry Public Request Publication Q A Ctx))
    (s : OracleState Q A) :
    readJournalMeter (J.map (scrubJ x0)) s = readJournalMeter J s := by
  induction J generalizing s with
  | nil => rfl
  | cons e J ih =>
    cases e with
    | inr a => cases a <;> simp only [List.map_cons, scrubJ_inr, readJournalMeter, ih]
    | inl e =>
      cases e with
      | read => simp only [List.map_cons, scrubJ_inl, scrub, readJournalMeter, ih]
      | event e =>
        cases e <;> try simp only [List.map_cons, scrubJ_inl, scrub, readJournalMeter, ih]
        case checked i x ok =>
          cases ok <;> exact ih s

section Exact
variable {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Bytes State Ctx Seed)
variable (ctx : Ctx) (x0 : Public)
variable (p : Explicit Public Witness Request Publication Bytes State Ctx)
variable (F : PState → PState) (d : Draw Secrets Bytes State Seed)

theorem campaignPhase_readJournalMeter_exact :
    let J := (run F (campaignPhase RP E ctx x0
      (pubOracle RP.base d.family) (wview d) p)).1.journal
    let t := pscheduled RP E (fun _ => World.simulated) d (forget (inducedKDF F) p)
      ctx RP.base.initial RP.base.simInitial 0 0 0
    readJournalMeter J OracleState.empty =
      ((t.runFrom d.oracle OracleState.empty).final, traceReadComparisons d.oracle t OracleState.empty) := by
  dsimp only
  rw [campaignPhase_eval, advTree, ← qeval_erase, erase_compileJ]
  have h := (qrunJ_sim RP E d x0 (forget (inducedKDF F) p) ctx RP.base.initial RP.base.simInitial
    0 0 0 OracleState.empty).1
  rw [← readJournalMeter_scrub x0, h, readJournalMeter_scrub, readJournalMeter_runFrom]

end Exact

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

theorem campaignPhase_table_readComparisons_le
    (hb : InClass b Erased) (hd : d ∈ (DrawLaw).weights.map Prod.fst) :
    let J := (run F Prefix).1.journal
    let reads := b.work + 1252 * b.calls + 1111 * b.submissions
    let attempts := 120 * b.calls
    (readJournalMeter J OracleState.empty).2 ≤ reads * (2 * attempts) := by
  dsimp only
  have hr := campaignPhase_table_total_reads rows fallback entry side initial simInitial cost charges
    serialize exposed dom rest wallet D x0 p F b d hb hd
  have h := campaignPhase_table_patchAttempts rows fallback entry side initial simInitial cost charges
    serialize exposed D x0 p F b d hb
  have hp := h.1.trans (Nat.mul_le_mul_left 120 h.2)
  refine (readJournalMeter_le _ OracleState.empty _ ?_).trans (Nat.mul_le_mul_right _ hr)
  simpa only [show (OracleState.empty : OracleState Bytes State).patches.length = 0 from rfl,
    Nat.zero_add] using hp

theorem campaignPhase_table_oracleComparisons_le
    (hb : InClass b Erased) (hd : d ∈ (DrawLaw).weights.map Prod.fst) :
    let J := (run F Prefix).1.journal
    let reads := b.work + 1252 * b.calls + 1111 * b.submissions
    let attempts := 120 * b.calls
    ((readJournalMeter J OracleState.empty).2 + (patchJournalMeter J OracleState.empty).2) ≤
      attempts * (3 * reads + attempts) := by
  dsimp only
  have hr := campaignPhase_table_readComparisons_le rows fallback entry side initial simInitial cost charges
    serialize exposed dom rest wallet D x0 p F b d hb hd
  have hp := campaignPhase_table_patchComparisons_le rows fallback entry side initial simInitial cost charges
    serialize exposed dom rest wallet D x0 p F b d hb hd
  refine (Nat.add_le_add hr hp).trans ?_
  let R := b.work + 1252 * b.calls + 1111 * b.submissions
  let M := 120 * b.calls
  change R * (2 * M) + M * (R + M) ≤ M * (3 * R + M)
  rw [show R * (2 * M) = M * (2 * R) by ac_rfl, ← Nat.mul_add, ← Nat.add_assoc]
  rw [show 2 * R + R = 3 * R by omega]

#print axioms readJournalMeter_scrub
#print axioms campaignPhase_readJournalMeter_exact
#print axioms campaignPhase_table_readComparisons_le
#print axioms campaignPhase_table_oracleComparisons_le
end AspisE2E.F2Night
