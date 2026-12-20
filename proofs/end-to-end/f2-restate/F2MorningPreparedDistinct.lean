import F2MorningWalletBuilderLaw
import F2NightAuxFibre

/-! Exact independence of the prepared projection requires every possible
challenge key to preserve the headline's distinct scheduled public rows. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas.Std HonestCall ManySpend
open ManySpend.Multi (CompiledPayment compiledRows)
open ManySpend.RrFix (fixedEntry)
open AspisE2E.F2Fac
open AspisE2E.F2Law (drawLaw)
open AspisE2E.F2Keyed
open AspisE2E.F2Night
open AspisE2E.WitnessHardnessN1
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisRRFastDec

def PreparedWalletPlan.distinctForKey (p : PreparedWalletPlan) (key : Key) : Prop :=
  Function.Injective (fun row : Fin p.plan.size =>
    p.plan.render (p.salts.map (R0P.nullifierHash key)) row.val)

theorem fixedEntry_active (n : Nat) (hn : 0 < n) (i : Fin n) :
    fixedEntry n hn i.val = i := by
  apply Fin.ext
  change min i.val (n - 1) = i.val
  exact Nat.min_eq_left (by have := i.isLt; omega)

theorem mask_distinctForKey (cs : List CompiledPayment) (hn : 0 < cs.length)
    (idx : Fin cs.length → Option Nat) (salts : List Key) (key : Key)
    (hm : ∀ i, Matches salts key (typed cs[i]) (idx i))
    (hdistinct : Function.Injective (fun i : Fin cs.length => (compiledRows cs i).publicInput)) :
    PreparedWalletPlan.distinctForKey ⟨salts, mask cs hn idx⟩ key := by
  change Function.Injective (fun row : Fin cs.length =>
    (mask cs hn idx).render (salts.map (R0P.nullifierHash key)) row.val)
  rw [render_mask cs hn idx salts key hm]
  intro a b he
  apply hdistinct
  change serial cs[fixedEntry cs.length hn a.val] = serial cs[fixedEntry cs.length hn b.val] at he
  have ha := congrArg (fun i : Fin cs.length => serial cs[i]) (fixedEntry_active _ hn a)
  have hb := congrArg (fun i : Fin cs.length => serial cs[i]) (fixedEntry_active _ hn b)
  exact ha.symm.trans (he.trans hb)

theorem preparedView_distinctForKey {I A : Type}
    (sched : I → List CompiledPayment) (hn : ∀ i, 0 < (sched i).length)
    (rows : ∀ i, Fin (sched i).length → ScheduleRecipe)
    (H : I → List U8 → DeliveryDigest) (key : I → Key) (salts : I → List Key)
    (extra : I → A) (fallback : PreparedWalletPlan) (i : I)
    (hRows : ∀ j : Fin (sched i).length,
      RecipeAgrees (H i) (R0P.ownerKey (key i)) (key i) (salts i) (sched i)[j] (rows i j))
    (hdistinct : Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput)) :
    (prepareWalletTapeView sched hn rows H key salts extra fallback i).1.distinctForKey (key i) := by
  obtain ⟨hp, hm⟩ := prepareWalletPlan_mask (sched i) (hn i) (rows i) (H i)
    (key i) (salts i) hRows
  change (Option.getD _ fallback).distinctForKey _
  rw [hp, Option.getD_some]
  exact mask_distinctForKey (sched i) (hn i) (fun j => (rows i j).index) (salts i) (key i) hm hdistinct

/-- A positive-mass event in the actual prepared view must admit every
key, including keys the sampled schedule would never use on that event. -/
theorem preparedView_badRender_mass_zero {I A : Type} (Phi : Law I)
    (key : I → Key) (v : I → PreparedWalletPlan × A)
    (hU : KeyUniformIndep Phi key v)
    (hActual : ∀ i ∈ Phi.weights.map Prod.fst, (v i).1.distinctForKey (key i))
    (badKey : Key) :
    Phi.mass (fun i => ¬ (v i).1.distinctForKey badKey) = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (AspisRR.RealHidden.mass_nonneg _ _)
  intro hpositive
  obtain ⟨e, he, _, hk, hbad⟩ := auxEvent_supports_every_key Phi key v hU
    (fun a => ¬ a.1.distinctForKey badKey) hpositive badKey
  exact hbad (hk ▸ hActual e.1 (List.mem_map_of_mem he))

/-- The hUnif premise for this concrete prepared-wallet projection
excludes every positive-mass rendered-row collision, for every key. -/
theorem drawLaw_preparedView_badRender_mass_zero {I A : Type}
    (Phi : Law I) (sched : I → List CompiledPayment) (hn : ∀ i, 0 < (sched i).length)
    (rest : ∀ i, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : Budget) (dom : Finset Bytes) (pi : Equiv.Perm State) (coins : Bank.Coins)
    (rows : ∀ i, Fin (sched i).length → ScheduleRecipe)
    (H : I → List U8 → DeliveryDigest) (key : I → Key) (salts : I → List Key)
    (extra : I → A) (fallback : PreparedWalletPlan)
    (hRows : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      RecipeAgrees (H i) (R0P.ownerKey (key i)) (key i) (salts i) (sched i)[j] (rows i j))
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
    (hU : KeyUniformIndep (Law.sigmaD Phi (drawLaw sched rest b dom pi coins)) (fun ω => key ω.1)
      (walletBuilderAux sched dom b.calls
        (prepareWalletTapeView sched hn rows H key salts extra fallback)))
    (badKey : Key) :
    Phi.mass (fun i =>
      ¬ (prepareWalletTapeView sched hn rows H key salts extra fallback i).1.distinctForKey badKey) = 0 := by
  let v := prepareWalletTapeView sched hn rows H key salts extra fallback
  have hOuter := (drawLaw_walletView_unif_iff Phi sched rest b dom pi coins key v).mp hU
  exact preparedView_badRender_mass_zero Phi key v hOuter
    (fun i hi => preparedView_distinctForKey sched hn rows H key salts extra fallback i
      (hRows i hi) (hdistinct i hi)) badKey

#print axioms mask_distinctForKey
#print axioms preparedView_distinctForKey
#print axioms preparedView_badRender_mass_zero
#print axioms drawLaw_preparedView_badRender_mass_zero
end AspisE2E.F2Morning
