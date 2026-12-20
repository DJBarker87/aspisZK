import F2AverageTouch

/-! Lift the recorded owner query through first contact and the
same metered campaign as the production observation. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open F2Night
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
variable (P : Provider Secrets AspisRR.Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (V : PublicParser AspisRR.Public Statement Nullifier)

variable (toIn : Publication → Input) (D : AspisR1.LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : AspisRRFastDec.InterpOK interp) (coins : AspisRRFastDec.Bank.Coins)


attribute [local irreducible] extFastQ R0P.poseidonPermutation

theorem scan_touch (F : PState → PState)
    (L : List (Entry AspisRR.Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State)) (x : AspisRR.Public) (w : Wspend)
    (h : (x,w) ∈ run F (permScan P V (extFastQ toIn D interp hok coins) L tbl)) :
    ownerState w.sk ∈ qs F (permScan P V (extFastQ toIn D interp hok coins) L tbl) := by
  rw [permScan_run] at h
  rw [permScan_queries]
  unfold candidatesFirst at h
  cases hp : firstContactPos P V L with
  | none => simp [hp] at h
  | some pos =>
    obtain ⟨j,pub,_,he,_⟩ := firstContactPos_spec P V L pos hp
    simp only [hp,he] at h ⊢
    cases hr : run F (extFastQ toIn D interp hok coins (tbl (pos+1)) pub) with
    | none => simp [hr] at h
    | some v =>
      simp only [hr,List.mem_singleton,Prod.mk.injEq] at h
      rw [h.2]
      exact ext_touch F _ _ _ _ _ _ _ _ hr

variable (RP : ProgProvider Secrets AspisRR.Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (E : Environment AspisRR.Public Witness Publication Bytes State Ctx Seed)
variable (ctx : Ctx) (x0 : AspisRR.Public)
    (C : Campaign AspisRR.Public Witness Request Publication Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed)

set_option hygiene false in
local notation "Program" => widthWitness RP E V ctx x0 C d toIn D interp hok coins

theorem width_touch (F : PState → PState) (x : AspisRR.Public) (w : Wspend)
    (h : (x,w) ∈ (run F Program).1.1) :
    ownerState w.sk ∈ qs F Program := by
  rw [widthWitness,F2WitnessIdeal.run_bind,run_map] at h
  rw [widthWitness_orderedQueries]
  exact scan_touch RP.base V toIn D interp hok coins F _ _ x w h

#print axioms scan_touch
#print axioms width_touch
end AspisE2E.F2Average
