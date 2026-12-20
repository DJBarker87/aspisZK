import F2NightVerifierReads
import F2NightJournalCampaign
import AspisRRTableEnv
import AspisRRRustCtxParser

/-! Verifier reads and submission dispatches at the width-16 contact bind,
with the same parser and model environment as F2Law.observe. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2 AspisRREnv
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealSimSplit AspisWX
open AspisRR.RealKSBridge (Decoder)
open AspisRR.TableEnv (modelEnvT modelEnvT_hver RplWire)
open AspisRRRustCtx (rustParser)
open AspisE2E.F2Count
open AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRRFastDec

section Scrub

variable {Public Request Publication Q A Ctx : Type}

private theorem entryOps_scrubJ (x0 : Public) (e : JournalEntry Public Request Publication Q A Ctx) :
    entryOps (scrubJ x0 e) = entryOps e := by
  cases e with
  | inr a => rfl
  | inl e =>
    cases e with
    | read => rfl
    | event ev =>
      cases ev <;> try rfl
      case checked i x ok => cases ok <;> rfl

theorem journalUnits_scrubJ (x0 : Public) (op : JournalOp)
    (J : List (JournalEntry Public Request Publication Q A Ctx)) :
    journalUnits op (J.map (scrubJ x0)) = journalUnits op J := by
  unfold journalUnits
  rw [List.flatMap_map]
  congr 1
  exact List.flatMap_congr (fun e _ => entryOps_scrubJ x0 e)

end Scrub

section CountedRun
variable {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Bytes State Ctx Seed)
variable (ctx : Ctx) (x0 : Public)
variable (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState)

theorem campaignPhase_units_simJournal (d : Draw Secrets Bytes State Seed) (op : JournalOp) :
    journalUnits op (run F (campaignPhase RP E ctx x0 (pubOracle RP.base d.family) (wview d) p)).1.journal =
      journalUnits op (simJournal RP E ctx (forget (inducedKDF F) p) d) := by
  rw [campaignPhase_eval, advTree, ← qeval_erase, erase_compileJ]
  have h := (qrunJ_sim RP E d x0 (forget (inducedKDF F) p) ctx RP.base.initial RP.base.simInitial
    0 0 0 OracleState.empty).1
  rw [← journalUnits_scrubJ x0 op, h, journalUnits_scrubJ]
  rfl

theorem campaignPhase_submissions_le (d : Draw Secrets Bytes State Seed)
    (b : Budget) (hb : InClass b (forget (inducedKDF F) p)) :
    journalUnits .verifySubmission
      (run F (campaignPhase RP E ctx x0 (pubOracle RP.base d.family) (wview d) p)).1.journal ≤
      b.submissions := by
  rw [campaignPhase_units_simJournal, journalUnits_verifySubmission]
  have h := (inClass_budgeted_sim RP E ctx b _ hb d d.oracle).2.1
  rw [positions_length_eq_eventCount, eventCount_congr _ (q := isSubmitted) (fun e => by cases e <;> rfl)] at h
  exact h

theorem campaignPhase_single_submit (O : Ctx → Request → Option Public)
    (v : WView Bytes State Seed) (pub : Publication) :
    journalUnits .verifySubmission (run F (campaignPhase RP E ctx x0 O v
      (.submit (.done pub) (fun _ => .stop false)))).1.journal = 1 := by
  rw [campaignPhase_eval, advTree, submit_units]
  rfl

end CountedRun

variable {α Secrets Request Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RP : ProgProvider Secrets AspisRR.Public (ManySpend.Witness α) Request RplWire Bytes State Unit
  Store SimStore Seed Sample SimSample)
variable (D : Decoder) (x0 : AspisRR.Public)
variable (p : Explicit AspisRR.Public (ManySpend.Witness α) Request RplWire Bytes State Unit)
variable (V : PublicParser AspisRR.Public Statement Nullifier)
variable (coins : Bank.Coins) (charge : BasisCharge) (sym : EncoderCharge)
variable (F : PState → PState)

theorem campaignPhase_rustParser_reads_le (O : Unit → Request → Option AspisRR.Public)
    (v : WView Bytes State Seed) :
    let E := modelEnvT (F := α) Seed D rustParser
    let J := (run F (campaignPhase RP E () x0 O v p)).1.journal
    readsFrom (entries J) verOrigin ≤ 1111 * journalUnits .verifySubmission J := by
  dsimp only
  rw [campaignPhase_eval, advTree]
  exact compileJ_verifierReads_le RP _ D _ (modelEnvT_hver Seed D rustParser)
    v x0 _ (inducedKDF F) p () RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty

theorem journalCampaign_rustParser_reads_le (O : Unit → Request → Option AspisRR.Public)
    (v : WView Bytes State Seed) :
    let E := modelEnvT (F := α) Seed D rustParser
    let toIn := ManySpend.RplPrem.toInput rustParser
    let J := (run F (campaignPhase RP E () x0 O v p)).1.journal
    readsFrom (entries J) verOrigin ≤
      1111 * (run F (journalCampaign V RP toIn D coins charge sym E () x0 O v p)).2 .verifySubmission := by
  dsimp only
  rw [journalCampaign_run]
  exact campaignPhase_rustParser_reads_le RP D x0 p F O v

theorem campaignPhase_rustParser_budget (d : Draw Secrets Bytes State Seed) (b : Budget)
    (hb : InClass b (forget (inducedKDF F) p)) :
    let J := (run F (campaignPhase RP (modelEnvT Seed D rustParser) () x0
      (pubOracle RP.base d.family) (wview d) p)).1.journal
    readsFrom (entries J) verOrigin ≤ 1111 * b.submissions := by
  dsimp only
  exact Nat.le_trans (campaignPhase_rustParser_reads_le RP D x0 p F _ _)
    (Nat.mul_le_mul_left 1111 (campaignPhase_submissions_le RP _ () x0 p F d b hb))

#print axioms journalUnits_scrubJ
#print axioms campaignPhase_units_simJournal
#print axioms campaignPhase_submissions_le
#print axioms campaignPhase_single_submit
#print axioms campaignPhase_rustParser_reads_le
#print axioms journalCampaign_rustParser_reads_le
#print axioms campaignPhase_rustParser_budget
end AspisE2E.F2Night
