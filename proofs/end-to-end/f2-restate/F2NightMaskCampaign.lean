import F2NightMaskContact

/-! Split the same metered campaign run at its first-contact bind. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealWitnessGame
open AspisRR.RealSimSplit AspisRR.RealAssemble AspisWX
open AspisE2E.F2Count (Explicit Within forget)
open AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisR1 AspisR1.SpendRelation AspisRRFastDec
open AspisR1.GSConcreteInterpolation (initial)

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

def maskCampaign : PermQ M31Exact ((DenseCampaignOutput Public × Nat) × MaskWork × WidePackWork) :=
  (campaignPhase RP E ctx x0 O v p).bind fun z =>
    let contact := maskContact V RP toIn D coins charge sym z
    let out := contact.1.1
    out.result.1.map fun cs =>
      ((((cs, z.2), out.interpolation, out.rootRequests, out.result.2.1,
        out.result.2.2.1, out.result.2.2.2), contact.1.2), contact.2)

theorem maskCampaign_run (F : PState → PState) :
    let z := run F (campaignPhase RP E ctx x0 O v p)
    let contact := maskContact V RP toIn D coins charge sym z
    let out := contact.1.1
    run F (maskCampaign V RP toIn D coins charge sym E ctx x0 O v p) =
      ((((run F out.result.1, z.2), out.interpolation, out.rootRequests, out.result.2.1,
        out.result.2.2.1, out.result.2.2.2), contact.1.2), contact.2) := by
  rw [maskCampaign, F2WitnessIdeal.run_bind, run_map]

theorem maskCampaign_queries (F : PState → PState) :
    let campaign := campaignPhase RP E ctx x0 O v p
    let contact := maskContact V RP toIn D coins charge sym (run F campaign)
    qs F (maskCampaign V RP toIn D coins charge sym E ctx x0 O v p) =
      qs F campaign ++ qs F contact.1.1.result.1 := by
  rw [maskCampaign, qs_bind, qs_map]

theorem maskCampaign_phase_caps (F : PState → PState) (qa : Nat) (ha : Within p qa) :
    let campaign := campaignPhase RP E ctx x0 O v p
    let contact := maskContact V RP toIn D coins charge sym (run F campaign)
    (qs F campaign).length ≤ 2 * qa ∧
      (qs F contact.1.1.result.1).length ≤ 8000 := by
  dsimp only
  constructor
  · exact campaignPhase_count_le RP E ctx x0 O F v p qa ha
  · rw [maskContact_dense, (denseContact_spec V RP toIn D coins charge sym _).1]
    exact preparedContact_perm_le V RP toIn D initial denseInitial_interpOK coins charge sym F _

theorem maskCampaign_costs (F : PState → PState) (qa : Nat) (ha : Within p qa) :
    let measured := run F (maskCampaign V RP toIn D coins charge sym E ctx x0 O v p)
    measured.2.1.masks ≤ 5472595968 ∧ measured.2.1.comparisons = measured.2.1.masks ∧
      measured.2.2.wideAssemblies ≤ 42754656 := by
  have h := towerCampaignWithWork_caps V RP toIn D coins charge sym E ctx x0 O v p F qa ha
  rw [towerCampaignWithWork, F2WitnessIdeal.run_bind, run_map] at h
  rw [maskCampaign_run, maskContact_spec]
  exact ⟨h.1, rfl, h.2.2.2.2.2.1⟩

theorem maskCampaign_real :
    (run R0P.poseidonPermutation (maskCampaign V RP toIn D coins charge sym E ctx x0 O v p)).1.1.1 =
      qeval O (witnessAdversaryFirst RP E V ctx x0 (forget realKDF p)
        (extFast toIn D initial denseInitial_interpOK coins) v) := by
  rw [maskCampaign_run]
  change (run R0P.poseidonPermutation
    (maskContact V RP toIn D coins charge sym
      (run R0P.poseidonPermutation (campaignPhase RP E ctx x0 O v p))).1.1.result.1,
      (run R0P.poseidonPermutation (campaignPhase RP E ctx x0 O v p)).2) = _
  rw [maskContact_dense]
  have h := denseCampaign_run V RP toIn D coins charge sym E ctx x0 O v p
  rw [denseCampaign, F2WitnessIdeal.run_bind, run_map] at h
  exact h

#print axioms maskCampaign_run
#print axioms maskCampaign_queries
#print axioms maskCampaign_phase_caps
#print axioms maskCampaign_costs
#print axioms maskCampaign_real

end AspisE2E.F2Night
