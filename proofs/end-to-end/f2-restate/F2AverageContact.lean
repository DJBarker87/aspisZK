import F2AverageExtract

/-! The first accepted contact fixes one projected word family before
the extractor coins are chosen. Preserve the table ending at pos+1. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.BlitzEvent AspisRR.Indep AspisWX
open AspisR1 AspisR1.SpendRelation AspisWideTower AspisR1.PartialJointList
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open CompPoly CompPoly.GuruswamiSudan AspisRRFastDec F2Law
attribute [local irreducible] Finset.univ keySet recoveredWords extFast

variable {Secrets Witness Request Publication Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)

section Journal
variable (P : Provider Secrets AspisRR.Public Witness Request Publication Bytes State Ctx
    Store SimStore Seed Sample SimSample)
    (V : PublicParser AspisRR.Public Statement Nullifier)
    (L : List (Entry AspisRR.Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State))

def contactWords : Received :=
  match firstContactPos P V L with
  | none => 0
  | some pos =>
    match L[pos]? with
    | some (.event (.submitted _ pub true)) =>
      projectWord keyLanes (recoveredWords toIn D (tbl (pos+1)) pub)
    | _ => 0

theorem contact_key (coins : Bank.Coins) (x : AspisRR.Public) (w : Wspend)
    (h : (x,w) ∈ candidatesFirst P V (extFast toIn D interp hok coins) L tbl) :
    w.sk ∈ keySet (contactWords toIn D P V L tbl) := by
  unfold candidatesFirst at h
  unfold contactWords
  cases hp : firstContactPos P V L with
  | none => simp [hp] at h
  | some pos =>
    obtain ⟨j,pub,_,he,_⟩ := firstContactPos_spec P V L pos hp
    simp only [hp,he] at h ⊢
    cases hr : extFast toIn D interp hok coins (tbl (pos+1)) pub with
    | none => simp [hr] at h
    | some v =>
      simp only [hr,List.mem_singleton,Prod.mk.injEq] at h
      rw [h.2]
      exact extFast_key _ _ _ _ _ _ _ _ hr
end Journal

variable (RP : ProgProvider Secrets AspisRR.Public Witness Request Publication Bytes State Ctx
    Store SimStore Seed Sample SimSample)
    (E : Environment AspisRR.Public Witness Publication Bytes State Ctx Seed)
    (V : PublicParser AspisRR.Public Statement Nullifier) (ctx : Ctx) (x0 : AspisRR.Public)
    (C : Campaign AspisRR.Public Witness Request Publication Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed)

def firstWords : Received :=
  let z := qeval (pubOracle RP.base d.family)
    (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)
  contactWords toIn D RP.base V (entries z.1.journal) (cTbl z.1.journal)

theorem first_key (coins : Bank.Coins) (x : AspisRR.Public) (w : Wspend)
    (h : (x,w) ∈ (firstObservation RP E V ctx x0 C (extFast toIn D interp hok coins) d).cands) :
    w.sk ∈ keySet (firstWords toIn D RP E V ctx x0 C d) := by
  simp only [firstObservation,witnessAdversaryFirst,qeval_bind_done] at h
  exact contact_key toIn D interp hok RP.base V _ _ coins x w h

#print axioms contact_key
#print axioms first_key
end AspisE2E.F2Average
