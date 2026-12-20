import F2NightWrappedExplicit
import F2NightTableDirectCost
import F2LawConcrete
import F2CountExtScan

/-! Attach the literal width-16 extractor to the same metered journal that
drives the existing witness observation. -/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealWitnessGame
open AspisRR.RealSimSplit AspisRR.RealAssemble AspisWX
open AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.F2Law (firstObservation)
open AspisR1.SpendRelation (Wspend)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisWideTower (WideExact)
open CompPoly (CBivariate)

variable {Secrets Witness Request Publication Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RP : ProgProvider Secrets AspisRR.Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (E : Environment AspisRR.Public Witness Publication Bytes State Ctx Seed)
variable (V : PublicParser AspisRR.Public Statement Nullifier) (ctx : Ctx) (x0 : AspisRR.Public)
variable (C : Campaign AspisRR.Public Witness Request Publication Bytes State Ctx)
variable (d : Draw Secrets Bytes State Seed)

variable (toIn : Publication → Input) (D : AspisR1.LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : AspisRRFastDec.InterpOK interp) (coins : AspisRRFastDec.Bank.Coins)

set_option hygiene false in
local notation "Meter" => campaignPhaseDirect RP E ctx x0 (pubOracle RP.base d.family) (wview d) (explicitModel C)
set_option hygiene false in
local notation "Extract" => extFastQ toIn D interp hok coins

/-- The output retains the witness result, the handed list, and the metered
campaign journal. All three come from one campaign bind. -/
def widthWitness :=
  (Meter).bind fun z => (scanPhase RP V Extract (z.1.1, z.2)).map
    (fun cs => ((cs, z.2), z.1))

theorem widthWitness_observation :
    let z := run R0P.poseidonPermutation (widthWitness RP E V ctx x0 C d toIn D interp hok coins)
    let obs := firstObservation RP E V ctx x0 C (AspisRRFastDec.extFast toIn D interp hok coins) d
    z.1 = (obs.cands, obs.handed) ∧
      z.2 = (run R0P.poseidonPermutation Meter).1 := by
  dsimp only
  rw [widthWitness, F2WitnessIdeal.run_bind, run_map]
  refine ⟨?_, rfl⟩
  have hhanded := congrArg Prod.snd (campaignPhaseDirect_run RP E ctx x0
    (pubOracle RP.base d.family) (wview d) (explicitModel C) R0P.poseidonPermutation)
  dsimp only at hhanded
  rw [campaignPhaseDirect_run, hhanded]
  have h := witnessPerm_run RP E V ctx x0 (pubOracle RP.base d.family)
    R0P.poseidonPermutation (wview d) (explicitModel C) Extract
  simp only [forget_explicitModel, run_extFast] at h
  rw [witnessPerm, F2WitnessIdeal.run_bind, run_map] at h
  exact h

theorem widthWitness_orderedQueries (F : PState → PState) :
    qs F (widthWitness RP E V ctx x0 C d toIn D interp hok coins) =
      let z := run F Meter
      qs F (scanPhase RP V Extract (z.1.1, z.2)) := by
  rw [widthWitness, qs_bind, qs_map, campaignPhaseDirect_queries]
  have h := campaignPhase_count_le RP E ctx x0 (pubOracle RP.base d.family) F
    (wview d) (explicitModel C) 0 (within_explicitModel_zero C)
  have hnil : qs F (campaignPhase RP E ctx x0 (pubOracle RP.base d.family) (wview d) (explicitModel C)) = [] :=
    List.length_eq_zero_iff.mp (Nat.le_zero.mp (by simpa using h))
  rw [hnil, List.nil_append]

theorem widthWitness_queryCount (F : PState → PState) :
    (qs F (widthWitness RP E V ctx x0 C d toIn D interp hok coins)).length ≤ 8000 := by
  rw [widthWitness_orderedQueries]
  unfold scanPhase
  apply permScan_count_le
  intro t pub
  apply qs_extFast_le_8000

#print axioms widthWitness_observation
#print axioms widthWitness_orderedQueries
#print axioms widthWitness_queryCount
end AspisE2E.F2Night
