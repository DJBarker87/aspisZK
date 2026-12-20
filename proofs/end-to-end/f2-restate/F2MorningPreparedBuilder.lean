import F2NightSchedule
import F2FacReduction

/-! Connect a successfully prepared wallet mask to the exact KDF builder
interface. The preparation's ordered delivery trace is retained. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas.Std
open AspisE2E.F2Night
open AspisE2E.F2Fac
open AspisE2E.F2CountExt (PState)
open AspisE2E.F2Reduction (Inter RedData)
open AspisE2E.F2WitnessIdeal
open AspisE2E.IdealKeyRecovery
open AspisE2E.WitnessHardnessN1 (Key)
open AspisR1.SpendRelation (Wspend)
open ManySpend.Multi (CompiledPayment)

structure PreparedWalletPlan where
  salts : List Key
  plan : Plan

def prepareWalletPlan {n : Nat} (hn : 0 < n) (rows : Fin n → ScheduleRecipe)
    (F : PState → PState) (H : List U8 → DeliveryDigest) (pk : Key) (salts : List Key) :
    List DeliveryOperation × Option PreparedWalletPlan :=
  let r := runSchedule hn rows F H pk
  (r.1, r.2.map fun plan => ⟨salts, plan⟩)

/-- This phase consumes a plan already prepared and supplied by the
auxiliary view. Its KDF query count does not include plan preparation. -/
def preparedWalletBuilder {Aux J : Type} (getPlan : Aux → PreparedWalletPlan)
    (adv : Aux → Inter Query AspisRR.Public J)
    (ext : J × List AspisRR.Public → KQ (List (AspisRR.Public × Wspend))) : Builder Aux J where
  salts a := (getPlan a).salts
  build a _ _ := .ret (getPlan a).plan
  adv := adv
  ext := ext

theorem preparedWalletBuilder_preQueries {Aux J : Type} (getPlan : Aux → PreparedWalletPlan)
    (adv : Aux → Inter Query AspisRR.Public J)
    (ext : J × List AspisRR.Public → KQ (List (AspisRR.Public × Wspend)))
    (a : Aux) (pk : Key) (nfs : List Key) (F : Key × Option Key → Key) :
    qs F ((preparedWalletBuilder getPlan adv ext).rd.pre a pk nfs) = [] := rfl

theorem prepareWalletPlan_mask (cs : List CompiledPayment) (hn : 0 < cs.length)
    (rows : Fin cs.length → ScheduleRecipe) (H : List U8 → DeliveryDigest) (nk : Key) (salts : List Key)
    (h : ∀ i : Fin cs.length, RecipeAgrees H (R0P.ownerKey nk) nk salts cs[i] (rows i)) :
    (prepareWalletPlan hn rows R0P.poseidonPermutation H (R0P.ownerKey nk) salts).2 =
      some ⟨salts, mask cs hn (fun i => (rows i).index)⟩ ∧
    ∀ i : Fin cs.length, Matches salts nk (typed cs[i]) (rows i).index := by
  obtain ⟨hm, hmatch⟩ := runSchedule_mask cs hn rows H (R0P.ownerKey nk) nk salts h
  exact ⟨by simp only [prepareWalletPlan, hm, Option.map_some], hmatch⟩

theorem preparedWalletBuilder_agrees {Aux J : Type} (getPlan : Aux → PreparedWalletPlan)
    (adv : Aux → Inter Query AspisRR.Public J)
    (ext : J × List AspisRR.Public → KQ (List (AspisRR.Public × Wspend)))
    (a : Aux) (cs : List CompiledPayment) (hn : 0 < cs.length)
    (rows : Fin cs.length → ScheduleRecipe) (H : List U8 → DeliveryDigest) (nk : Key)
    (h : ∀ i : Fin cs.length, RecipeAgrees H (R0P.ownerKey nk) nk (getPlan a).salts cs[i] (rows i))
    (hPrepared : (prepareWalletPlan hn rows R0P.poseidonPermutation H (R0P.ownerKey nk)
      (getPlan a).salts).2 = some (getPlan a)) :
    let B := preparedWalletBuilder getPlan adv ext
    (∀ i : Fin cs.length, Matches (B.salts a) nk (typed cs[i]) (rows i).index) ∧
    run realKDF (B.build a (R0P.ownerKey nk) ((B.salts a).map (R0P.nullifierHash nk))) =
      mask cs hn (fun i => (rows i).index) ∧
    B.rd.ans a (B.rd.table a nk) = answer (routed cs hn) := by
  dsimp only
  obtain ⟨hr, hm⟩ := prepareWalletPlan_mask cs hn rows H nk (getPlan a).salts h
  have hp := congrArg PreparedWalletPlan.plan (Option.some.inj (hPrepared.symm.trans hr))
  change (∀ i : Fin cs.length, Matches (getPlan a).salts nk (typed cs[i]) (rows i).index) ∧
    (getPlan a).plan = mask cs hn (fun i => (rows i).index) ∧
    answer ((getPlan a).plan.render ((getPlan a).salts.map (R0P.nullifierHash nk))) = answer (routed cs hn)
  rw [hp, render_mask cs hn _ _ nk hm]
  exact ⟨hm, rfl, rfl⟩

#print axioms preparedWalletBuilder_preQueries
#print axioms prepareWalletPlan_mask
#print axioms preparedWalletBuilder_agrees
end AspisE2E.F2Morning
