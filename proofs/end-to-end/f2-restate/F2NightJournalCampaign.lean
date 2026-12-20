import F2NightMaskRefusal
import F2NightJournalBranches
import F2NightSimulatorWork

/-! Retain the campaign's journal work at the same bind that provides the
journal to first contact. The comparison with maskCampaign shares the run. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealWitnessGame
open AspisRR.RealSimSplit AspisRR.RealAssemble AspisWX
open AspisE2E.F2Count (Explicit Within advTree)
open AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery AspisE2E.F2Reduction
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisR1 AspisRRFastDec

variable {Secrets Public Witness Request Publication Store SimStore Seed Sample SimSample Ctx : Type}
variable {Statement Nullifier : Type}
variable (V : PublicParser Public Statement Nullifier)
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder) (coins : Bank.Coins)
variable (charge : BasisCharge) (sym : EncoderCharge)
variable (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
variable (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
variable (p : Explicit Public Witness Request Publication Bytes State Ctx)

def journalCampaign :
    PermQ M31Exact (((DenseCampaignOutput Public × Nat) × MaskWork × WidePackWork) × (JournalOp → Nat)) :=
  (campaignPhase RP E ctx x0 O v p).bind fun z =>
    let contact := maskContact V RP toIn D coins charge sym z
    let out := contact.1.1
    out.result.1.map fun cs =>
      (((((cs, z.2), out.interpolation, out.rootRequests, out.result.2.1,
        out.result.2.2.1, out.result.2.2.2), contact.1.2), contact.2),
        fun op => journalUnits op z.1.journal)

theorem campaignPhase_eval (F : PState → PState) :
    run F (campaignPhase RP E ctx x0 O v p) =
      (advTree RP E ctx x0 v p).eval (Function.uncurry O) (inducedKDF F) := by
  rw [campaignPhase, expand_run, Inter.run_toKQ]

theorem journalCampaign_run (F : PState → PState) :
    run F (journalCampaign V RP toIn D coins charge sym E ctx x0 O v p) =
      (run F (maskCampaign V RP toIn D coins charge sym E ctx x0 O v p),
        fun op => journalUnits op (run F (campaignPhase RP E ctx x0 O v p)).1.journal) := by
  rw [journalCampaign, F2WitnessIdeal.run_bind, run_map, maskCampaign_run]

theorem journalCampaign_queries (F : PState → PState) :
    qs F (journalCampaign V RP toIn D coins charge sym E ctx x0 O v p) =
      qs F (maskCampaign V RP toIn D coins charge sym E ctx x0 O v p) := by
  rw [journalCampaign, qs_bind, qs_map, maskCampaign_queries]

theorem journalCampaign_no_suffix (F : PState → PState)
    (h : let z := run F (campaignPhase RP E ctx x0 O v p)
         qs F (maskContact V RP toIn D coins charge sym z).1.1.result.1 = []) :
    qs F (journalCampaign V RP toIn D coins charge sym E ctx x0 O v p) =
        qs F (campaignPhase RP E ctx x0 O v p) ∧
      (run F (journalCampaign V RP toIn D coins charge sym E ctx x0 O v p)).2 =
        fun op => journalUnits op (run F (campaignPhase RP E ctx x0 O v p)).1.journal := by
  rw [journalCampaign_run, journalCampaign_queries]
  exact ⟨maskCampaign_no_suffix V RP toIn D coins charge sym E ctx x0 O v p F h, rfl⟩

#print axioms campaignPhase_eval
#print axioms journalCampaign_run
#print axioms journalCampaign_queries
#print axioms journalCampaign_no_suffix
end AspisE2E.F2Night
