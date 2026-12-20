import F2CountWitness
import F2LawConcrete

/-! Concrete RedData for the explicit campaigns. Seed types may vary with the auxiliary
input. Key independence and factorization of public answers are separate obligations. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Count

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.BlitzEvent AspisRR.Indep AspisWX
open AspisE2E.WitnessHardnessN1 AspisE2E.IdealKeyRecovery
open AspisE2E.F2WitnessIdeal AspisE2E.F2Reduction
open AspisE2E.F2Law
open AspisR1.SpendRelation (Wspend)

variable {Secrets Witness Request Publication Q A Ctx Store SimStore Sample SimSample
  Statement Nullifier U Tbl : Type} {Seed : U → Type}

theorem eval_push {R S : Type} (O : Ctx × Request → Option AspisRR.Public) (F : Point → Key)
    (p : Tree Ctx Request AspisRR.Public R) (f : R → S) :
    (push p f).eval O F = (f (p.eval O F).1, (p.eval O F).2) := by
  induction p with
  | done => rfl
  | pub q k ih => simp only [push, Inter.eval, ih]
  | kdf q k ih => exact ih (F q)

variable (RP : ∀ a : U, ProgProvider Secrets AspisRR.Public Witness Request Publication Q A Ctx
    Store SimStore (Seed a) Sample SimSample)
variable [DecidableEq Q]
variable (E : ∀ a : U, Environment AspisRR.Public Witness Publication Q A Ctx (Seed a))
variable (V : PublicParser AspisRR.Public Statement Nullifier) (ctx : Ctx) (x0 : AspisRR.Public)
variable (view : ∀ a, WView Q A (Seed a))
variable (p : U → Explicit AspisRR.Public Witness Request Publication Q A Ctx)
variable (ext : ExtractQ Q A Publication Wspend)
variable (salts : U → List Key) (pre : U → Key → List Key → KQ Tbl)
variable (ans : U → Tbl → Ctx × Request → Option AspisRR.Public)

/-- Tag each journal by the auxiliary input that determines the provider used to scan it. -/
def reduction : RedData U (Ctx × Request) Tbl
    (U × Journal AspisRR.Public Request Publication Q A Ctx Store SimStore) where
  salts := salts
  pre := pre
  ans := ans
  adv := fun a => push (advTree (RP a) (E a) ctx x0 (view a) (p a)) (Prod.mk a)
  ext := fun z => extTree (RP z.1.1) V ext (z.1.2, z.2)

/-- At a real draw whose auxiliary view matches, the candidates are the actual
witnessAdversaryFirst output and the handed lists agree in order. -/
theorem real_observation (a : U) (d : Draw Secrets Q A (Seed a)) (hv : view a = wview d) :
    let D := reduction RP E V ctx x0 view p ext salts pre ans
    let O := Function.uncurry (pubOracle (RP a).base d.family)
    let obs := firstObservation (RP a) (E a) V ctx x0 (forget realKDF (p a))
      (fun t pub => run realKDF (ext t pub)) d
    obs.cands = D.realCands a O ∧ obs.handed = ((D.adv a).eval O realKDF).2 := by
  dsimp only [firstObservation, RedData.realCands, reduction]
  rw [eval_push, hv, witness_eval]
  exact ⟨rfl, rfl⟩

theorem reduction_counts (nPre qa qe : Nat)
    (hpre : ∀ a pk ns F, (qs F (pre a pk ns)).length ≤ nPre)
    (hp : ∀ a, Within (p a) qa)
    (hext : ∀ t pub F, (qs F (ext t pub)).length ≤ qe) :
    PhaseCounts (reduction RP E V ctx x0 view p ext salts pre ans).toSim (nPre + qa) qe 0 := by
  apply phaseCounts_toSim _ _ _ _ _ hpre
  · intro a O F
    simp only [reduction, push_queries]
    exact queries_compileJ_le (RP a) (E a) (view a) x0 F O (p a) ctx
      (RP a).base.initial (RP a).base.simInitial 0 0 0 OracleState.empty qa (hp a)
  · intro z F
    exact qs_scan_le (RP z.1.1).base V F ext _ _ qe (fun t pub => hext t pub F)

theorem reduction_faithful {Ω : Type} (law : Law Ω) (key : Ω → Key) (aux : Ω → U)
    (draw : ∀ ω, Draw Secrets Q A (Seed (aux ω)))
    (hv : ∀ ω ∈ law.weights.map Prod.fst, view (aux ω) = wview (draw ω))
    (hFac : ∀ ω ∈ law.weights.map Prod.fst,
      Function.uncurry (pubOracle (RP (aux ω)).base (draw ω).family) =
        ans (aux ω) ((reduction RP E V ctx x0 view p ext salts pre ans).table (aux ω) (key ω))) :
    SimFaithful law key aux
      (fun ω => (firstObservation (RP (aux ω)) (E (aux ω)) V ctx x0 (forget realKDF (p (aux ω)))
        (fun t pub => run realKDF (ext t pub)) (draw ω)).cands)
      (reduction RP E V ctx x0 view p ext salts pre ans).toSim :=
  simFaithful_toSim law key aux _ _ (fun ω =>
    Function.uncurry (pubOracle (RP (aux ω)).base (draw ω).family))
    (fun ω hω => (real_observation RP E V ctx x0 view p ext salts pre ans (aux ω) (draw ω) (hv ω hω)).1)
    hFac

#print axioms eval_push
#print axioms real_observation
#print axioms reduction_counts
#print axioms reduction_faithful
end AspisE2E.F2Count
