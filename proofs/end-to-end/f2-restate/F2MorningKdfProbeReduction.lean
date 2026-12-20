import F2MorningKdfProbeWitness
import F2CountReduction

/-! Supply an explicit driver and its prepared public-answer factor to
build the replacement keyed reduction with the KDF-only probe. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisWX
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealCoupling AspisRR.RealComposition
open AspisE2E.F2Count AspisE2E.F2Reduction AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.WitnessHardnessN1 (Key HasNullifierCollision)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1 AspisWideTower CompPoly AspisRRFastDec
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisR1.SpendRelation (Wspend)

variable {Secrets Witness Req Pub Ctx Store SimStore Sample SimSample Statement Nullifier U Tbl : Type}
variable {Seed : U → Type}
variable (RP : ∀ a : U, ProgProvider Secrets AspisRR.Public Witness Req Pub Bytes State Ctx Store SimStore
    (Seed a) Sample SimSample)
variable (E : ∀ a : U, Environment AspisRR.Public Witness Pub Bytes State Ctx (Seed a))
variable (V : PublicParser AspisRR.Public Statement Nullifier) (ctx : Ctx) (x0 : AspisRR.Public)
variable (view : ∀ a, WView Bytes State (Seed a))
variable (driver : U → Explicit AspisRR.Public Witness Req Pub Bytes State Ctx)
variable (toIn : Pub → Input) (D : LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp) (coins : Bank.Coins)
variable (salts : U → List Key) (pre : U → Key → List Key → KQ Tbl)
variable (ans : U → Tbl → Ctx × Req → Option AspisRR.Public)

private abbrev TaggedJournal (U Req Pub Ctx Store SimStore : Type) :=
  (U × Journal AspisRR.Public Req Pub Bytes State Ctx Store SimStore) × List AspisRR.Public

def keyedPhases : SimPhases U (TaggedJournal U Req Pub Ctx Store SimStore) (Option (Key × List Answer)) :=
  probePhases salts
    (fun a pk nfs => (pre a pk nfs).bind fun table =>
      (push (advTree (RP a) (E a) ctx x0 (view a) (driver a)) (Prod.mk a)).toKQ (ans a table))
    (fun r => contactExt V toIn D interp hok coins (RP r.1.1) (r.1.2,r.2))

/-- Collision information comes from the exact execution used for the
guess, before the output projection drops its query receipts. -/
def result {J : Type} (S : SimPhases U J (Option (Key × List Answer))) (nk : Key) (a : U) :
    Option (Key × List Answer) :=
  run realKDF ((S.adv a (R0P.ownerKey nk) ((S.salts a).map (R0P.nullifierHash nk))).bind S.ext)

theorem keyedPhases_count (QP NPre QA e NH : Nat) (hQ : NPre + QA ≤ QP) (he : 1 ≤ e)
    (hPre : ∀ a pk nfs F, (qs F (pre a pk nfs)).length ≤ NPre)
    (hDriver : ∀ a, F2Count.Within (driver a) QA) :
    (keyedPhases RP E V ctx x0 view driver toIn D interp hok coins salts pre ans).toQAlg.QCountLe
      (QP + 8000 * e + NH) := by
  apply probePhases_count _ _ _ QP e NH he
  · intro a pk nfs F
    refine (qs_length_bind_le F _ _ NPre QA (hPre a pk nfs F) (fun table => ?_)).trans hQ
    rw [Inter.qs_toKQ, push_queries]
    exact queries_compileJ_le (RP a) (E a) (view a) x0 F (ans a table) (driver a) ctx
      (RP a).base.initial (RP a).base.simInitial 0 0 0 OracleState.empty QA (hDriver a)
  · intro r F
    exact contactScan_count (RP r.1.1).base V toIn D interp hok coins F _ _

theorem keyedPhases_real (a : U) (d : Draw Secrets Bytes State (Seed a)) (nk : Key)
    (hView : view a = wview d)
    (hFac : Function.uncurry (pubOracle (RP a).base d.family) =
      ans a (run realKDF (pre a (R0P.ownerKey nk) ((salts a).map (R0P.nullifierHash nk))))) :
    let S := keyedPhases RP E V ctx x0 view driver toIn D interp hok coins salts pre ans
    let r := (advTree (RP a) (E a) ctx x0 (wview d) (driver a)).eval
      (Function.uncurry (pubOracle (RP a).base d.family)) realKDF
    result S nk a = run realKDF (contactExt V toIn D interp hok coins (RP a) r) := by
  dsimp only [result, keyedPhases, probePhases]
  rw [F2WitnessIdeal.run_bind, F2WitnessIdeal.run_bind, Inter.run_toKQ, eval_push, ← hFac, hView]

theorem keyedPhases_covers (a : U) (d : Draw Secrets Bytes State (Seed a)) (nk : Key)
    (hView : view a = wview d)
    (hFac : Function.uncurry (pubOracle (RP a).base d.family) =
      ans a (run realKDF (pre a (R0P.ownerKey nk) ((salts a).map (R0P.nullifierHash nk)))))
    (x : AspisRR.Public) (w : Wspend)
    (h : (x,w) ∈ (qeval (pubOracle (RP a).base d.family)
      (witnessAdversaryFirst (RP a) (E a) V ctx x0 (forget realKDF (driver a))
        (extFast toIn D interp hok coins) (wview d))).1) :
    let S := keyedPhases RP E V ctx x0 view driver toIn D interp hok coins salts pre ans
    (S.toQAlg.toAlg.output nk a).1 = w.sk ∨ resultLearned (result S nk a) := by
  intro S
  have hReplay := keyedPhases_real RP E V ctx x0 view driver toIn D interp hok coins salts pre ans
    a d nk hView hFac
  have hOut : (S.toQAlg.toAlg.output nk a).1 = resultKey (result S nk a) := by
    unfold result
    rw [F2WitnessIdeal.run_bind]
    exact probePhases_output _ _ _ _ _
  rw [hOut, hReplay]
  exact contactExt_covers V toIn D interp hok coins (RP a) (E a) ctx x0
    (pubOracle (RP a).base d.family) (wview d) (driver a) x w h

theorem keyedPhases_learned (a : U) (nk : Key)
    (h : resultLearned (result (keyedPhases RP E V ctx x0 view driver toIn D interp hok coins salts pre ans) nk a)) :
    HasNullifierCollision := by
  dsimp only [result, keyedPhases, probePhases] at h
  rw [F2WitnessIdeal.run_bind, F2WitnessIdeal.run_bind, Inter.run_toKQ, eval_push] at h
  exact contactScan_hasCollision (RP a).base V toIn D interp hok coins _ _ h

#print axioms keyedPhases_count
#print axioms keyedPhases_real
#print axioms keyedPhases_covers
#print axioms keyedPhases_learned
end AspisE2E.F2Morning.Probe
