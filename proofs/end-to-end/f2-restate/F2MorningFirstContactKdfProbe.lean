import F2MorningFastKdfProbe
import F2CountWitness

/-! A KDF-only probe at the same first accepted contact and same
transcript prefix as the original fast witness extractor. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisWX
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.BlitzEvent
open AspisRR.RealDelivered AspisRR.RealAssemble AspisRR.Indep
open AspisE2E.F2Count AspisE2E.F2Reduction AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.WitnessHardnessN1 (Key HasNullifierCollision)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisR1.SpendRelation (Wspend)
open AspisR1
open AspisWideTower CompPoly AspisRRFastDec

variable {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (P : Provider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier)
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp) (coins : Bank.Coins)

/-- No extra contact is searched. The only possible probe uses the table
right after the original selected first accepted submission. -/
def contactScan (L : List (Entry Public Request Publication Bytes State Ctx)) (tbl : Nat → List (Bytes × State)) :
    KQ (Option (Key × List Answer)) :=
  match firstContactPos P V L with
  | none => .ret none
  | some pos =>
    match L[pos]? with
    | some (.event (.submitted _ pub true)) => fastScan toIn D interp hok coins (tbl (pos+1)) pub
    | _ => .ret none

theorem contactScan_count (F : Key × Option Key → Key)
    (L : List (Entry Public Request Publication Bytes State Ctx)) (tbl : Nat → List (Bytes × State)) :
    (qs F (contactScan P V toIn D interp hok coins L tbl)).length ≤ 100 := by
  unfold contactScan
  split
  · exact Nat.zero_le _
  · split
    · exact fastScan_count toIn D interp hok coins F _ _
    · exact Nat.zero_le _

theorem contactScan_hasCollision (L : List (Entry Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State))
    (h : resultLearned (run realKDF (contactScan P V toIn D interp hok coins L tbl))) :
    HasNullifierCollision := by
  unfold contactScan at h
  split at h
  · obtain ⟨_, he, _⟩ := h
    cases he
  · split at h
    · exact fastScan_hasCollision toIn D interp hok coins _ _ h
    · obtain ⟨_, he, _⟩ := h
      cases he

theorem contactScan_covers_candidate (L : List (Entry Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State)) (x : Public) (w : Wspend)
    (h : (x,w) ∈ candidatesFirst P V (extFast toIn D interp hok coins) L tbl) :
    let answer := run realKDF (contactScan P V toIn D interp hok coins L tbl)
    resultKey answer = w.sk ∨ resultLearned answer := by
  unfold contactScan candidatesFirst at *
  cases hp : firstContactPos P V L with
  | none => simp [hp] at h
  | some pos =>
    obtain ⟨j, pub, _, hx, _⟩ := firstContactPos_spec P V L pos hp
    simp only [hp, hx] at h ⊢
    cases he : extFast toIn D interp hok coins (tbl (pos+1)) pub with
    | none => simp [he] at h
    | some w' =>
      simp only [he, List.mem_singleton, Prod.mk.injEq] at h
      rw [h.2]
      exact fastScan_covers_return toIn D interp hok coins (tbl (pos+1)) pub w' he

variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Bytes State Ctx Seed)
variable (ctx : Ctx) (x0 : Public)

/-- The extractor phase consumes the actual ordered journal of the
counted adversary and the original public-query answers. -/
def contactExt (r : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    KQ (Option (Key × List Answer)) :=
  contactScan RP.base V toIn D interp hok coins (entries r.1.journal) (cTbl r.1.journal)

theorem contactExt_covers (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (x : Public) (w : Wspend)
    (h : (x,w) ∈ (qeval O (witnessAdversaryFirst RP E V ctx x0 (forget realKDF p)
      (extFast toIn D interp hok coins) v)).1) :
    let r := (advTree RP E ctx x0 v p).eval (Function.uncurry O) realKDF
    let answer := run realKDF (contactExt V toIn D interp hok coins RP r)
    resultKey answer = w.sk ∨ resultLearned answer := by
  unfold witnessAdversaryFirst at h
  rw [qeval_bind_done] at h
  have hTrace := qeval_erase O realKDF (advTree RP E ctx x0 v p)
  unfold advTree at hTrace
  rw [erase_compileJ] at hTrace
  rw [hTrace] at h
  exact contactScan_covers_candidate RP.base V toIn D interp hok coins _ _ x w h

#print axioms contactScan_count
#print axioms contactScan_hasCollision
#print axioms contactScan_covers_candidate
#print axioms contactExt_covers
end AspisE2E.F2Morning.Probe
