import F2AverageSites

/-! Recover the accepted input and its decoded key from a metered candidate. -/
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

def decodeSite (F : PState → PState) (r : Site Publication) :=
  (run F (extFastQ toIn D interp hok coins r.1 r.2)).map (fun v => v.sk)

theorem scan_site (F : PState → PState)
    (L : List (Entry AspisRR.Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State)) (x : AspisRR.Public) (w : Wspend)
    (h : (x,w) ∈ run F (permScan P V (extFastQ toIn D interp hok coins) L tbl)) :
    ∃ r ∈ sites L tbl, decodeSite toIn D interp hok coins F r = some w.sk := by
  rw [permScan_run] at h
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
      refine ⟨_,sites_mem L tbl pos j pub he,?_⟩
      simp only [decodeSite,hr,Option.map_some]

variable (RP : ProgProvider Secrets AspisRR.Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (E : Environment AspisRR.Public Witness Publication Bytes State Ctx Seed)
variable (ctx : Ctx) (x0 : AspisRR.Public)
    (C : Campaign AspisRR.Public Witness Request Publication Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed)

set_option hygiene false in
local notation "Program" => widthWitness RP E V ctx x0 C d toIn D interp hok coins

theorem width_site (F : PState → PState) (x : AspisRR.Public) (w : Wspend)
    (h : (x,w) ∈ (run F Program).1.1) :
    ∃ r ∈ journalSites (run F Program).2.1.journal, decodeSite toIn D interp hok coins F r = some w.sk := by
  rw [widthWitness,F2WitnessIdeal.run_bind,run_map] at h ⊢
  exact scan_site RP.base V toIn D interp hok coins F _ _ x w h

#print axioms scan_site
#print axioms width_site
end AspisE2E.F2Average
