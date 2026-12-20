import F2MorningPublicOutsideEvent
import F2MorningCommonProbeBound

/-! Charge the public table-escape event once on the actual first-contact
witness term, before applying the common probe's KDF and CR4 bounds. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisWX
open AspisRR.RealWitnessGame AspisRR.RealCoupling AspisRR.RealDeliveredB
open AspisRR.RealStatement AspisRR.RealSimSplit
open AspisE2E.F2Count AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.WitnessHardnessN1 (Key)
open AspisR1.SpendRelation (Wspend)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1 AspisWideTower CompPoly AspisRRFastDec
open AspisR1.OraclePortStoredExperimentC4 (Input)

variable {Secrets Witness Req Pub Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets AspisRR.Public Witness Req Pub Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (env : Environment AspisRR.Public Witness Pub Bytes State Ctx Seed)
variable (toIn : Pub → Input) (D : LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp) (coins : Bank.Coins)
variable (ctx : Ctx) (x0 : AspisRR.Public)
variable (p : Explicit AspisRR.Public Witness Req Pub Bytes State Ctx)

def originalWitnessTest (d : Draw Secrets Bytes State Seed) : Prop :=
  WitnessGameAnyX RP.base AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
    (witnessAdversaryFirst RP env AspisRREnv.realSourceParser ctx x0 (forget realKDF p)
      (extFast toIn D interp hok coins)) d

def pureExtract : ExtractQ Bytes State Pub Wspend :=
  fun table pub => .ret (extFast toIn D interp hok coins table pub)

theorem originalWitnessTest_scan (d : Draw Secrets Bytes State Seed) :
    let O := pubOracle RP.base d.family
    let z := (advTree RP env ctx x0 (wview d) p).eval (Function.uncurry O) realKDF
    originalWitnessTest RP env toIn D interp hok coins ctx x0 p d =
      WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS z.2
        (run realKDF (extTree RP AspisRREnv.realSourceParser (pureExtract toIn D interp hok coins) z)) := by
  intro O z
  unfold originalWitnessTest WitnessGameAnyX witnessAdversaryFirst
  rw [qeval_bind_done]
  have hTrace := qeval_erase O realKDF (advTree RP env ctx x0 (wview d) p)
  unfold advTree at hTrace
  rw [erase_compileJ] at hTrace
  rw [hTrace]
  unfold extTree
  rw [AspisE2E.F2Count.run_scan]
  rfl

/-- This is a single additive campaign loss on the exact original
witness event. The escaped address test runs on the replaced table. -/
theorem originalWitnessTest_sha_charge
    (L : Law (Draw Secrets Bytes State Seed)) (dom : Finset Bytes)
    (replace : Draw Secrets Bytes State Seed → Bytes → State)
    (hReplace : ∀ d q, q ∈ dom → replace d q = d.oracle q) :
    L.mass (originalWitnessTest RP env toIn D interp hok coins ctx x0 p) ≤
      L.mass (fun d => originalWitnessTest RP env toIn D interp hok coins ctx x0 p
        {d with oracle := replace d}) +
      L.mass (fun d => campaignEscapes RP env ctx (forget realKDF p) dom {d with oracle := replace d}) := by
  have h := probe_sha_table_mass RP env AspisRREnv.realSourceParser ctx x0 p realKDF L
    (pureExtract toIn D interp hok coins) dom replace hReplace
    (fun prog handed => WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS handed
      (run realKDF prog))
  have ht := funext (originalWitnessTest_scan RP env toIn D interp hok coins ctx x0 p)
  rw [ht]
  have he := campaignEscapes_public_mass RP env ctx (forget realKDF p) L dom replace hReplace
  rw [← he]
  exact h

#print axioms originalWitnessTest_sha_charge
end AspisE2E.F2Morning.Probe
