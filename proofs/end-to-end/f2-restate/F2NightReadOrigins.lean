import F2NightVerifierCampaign

/-! The exact ordered read subsequence survives the campaign's diagnostic
scrub. This transports bounds at the original draw to the metered bind. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2 AspisRREnv
open AspisRR.RealWitnessGame AspisRR.RealSimSplit AspisRR.RealStatement
open AspisE2E.F2Count AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisRR.RealCoupling (simSide)

section Logs
variable {Public Request Publication Q A Ctx : Type}

def readEntries (test : Origin → Bool) (log : List (Entry Public Request Publication Q A Ctx)) :
    List (Entry Public Request Publication Q A Ctx) :=
  log.filter fun | .read o _ _ => test o | _ => false

theorem readEntries_scrub (x0 : Public) (test : Origin → Bool)
    (log : List (Entry Public Request Publication Q A Ctx)) :
    readEntries test (log.map (scrub x0)) = readEntries test log := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    cases e with
    | read o q a => cases h : test o <;> simp [readEntries, scrub, h] at ih ⊢ <;> rw [ih]
    | event ev =>
      cases ev <;> try exact ih
      case checked i x allowed => cases allowed <;> exact ih

theorem readsFrom_partition (log : List (Entry Public Request Publication Q A Ctx)) :
    readsFrom log (fun _ => true) =
      readsFrom log workOrigin + readsFrom log simSide + readsFrom log verOrigin := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    cases e with
    | event ev => exact ih
    | read o q a =>
      cases o <;>
        simp only [readsFrom, List.filter_cons, workOrigin, simSide, verOrigin, Bool.false_eq_true,
          ite_false, ite_true, List.length_cons] at ih ⊢ <;> omega

end Logs

section Run
variable {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Bytes State Ctx Seed)
variable (ctx : Ctx) (x0 : Public)
variable (p : Explicit Public Witness Request Publication Bytes State Ctx)
variable (F : PState → PState) (d : Draw Secrets Bytes State Seed)

theorem campaignPhase_readEntries_simJournal (test : Origin → Bool) :
    readEntries test (entries (run F (campaignPhase RP E ctx x0
      (pubOracle RP.base d.family) (wview d) p)).1.journal) =
    readEntries test (entries (simJournal RP E ctx (forget (inducedKDF F) p) d)) := by
  rw [campaignPhase_eval, advTree, ← qeval_erase, erase_compileJ]
  have h := (qrunJ_sim RP E d x0 (forget (inducedKDF F) p) ctx RP.base.initial RP.base.simInitial
    0 0 0 OracleState.empty).1
  rw [← readEntries_scrub x0 test, ← entries_scrubJ, h, entries_scrubJ, readEntries_scrub]
  rfl

theorem campaignPhase_reads_simJournal (test : Origin → Bool) :
    readsFrom (entries (run F (campaignPhase RP E ctx x0
      (pubOracle RP.base d.family) (wview d) p)).1.journal) test =
    readsFrom (entries (simJournal RP E ctx (forget (inducedKDF F) p) d)) test :=
  congrArg List.length (campaignPhase_readEntries_simJournal RP E ctx x0 p F d test)

theorem campaignPhase_caller_reads (b : Budget) (hb : InClass b (forget (inducedKDF F) p)) :
    readsFrom (entries (run F (campaignPhase RP E ctx x0
      (pubOracle RP.base d.family) (wview d) p)).1.journal) workOrigin ≤ b.work := by
  rw [campaignPhase_reads_simJournal]
  have h := (inClass_budgeted_sim RP E ctx b _ hb d d.oracle).1
  rw [readsFrom_congr _ (q := workOrigin) (fun o => by cases o <;> rfl)] at h
  exact h

end Run

#print axioms readEntries_scrub
#print axioms readsFrom_partition
#print axioms campaignPhase_readEntries_simJournal
#print axioms campaignPhase_reads_simJournal
#print axioms campaignPhase_caller_reads
end AspisE2E.F2Night
