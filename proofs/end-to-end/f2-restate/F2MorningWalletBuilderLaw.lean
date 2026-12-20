import F2MorningWalletView
import F2MorningPreparedBuilder

/-! Compose the certified prepared plan and the common wallet draw
projection at the supported-law interface of the keyed reduction. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas.Std
open HonestCall
open ManySpend
open ManySpend.Multi (CompiledPayment compiledRows)
open AspisE2E.F2Keyed
open AspisE2E.F2Law (TapeDraw drawLaw joint_support)
open AspisE2E.F2Fac
open AspisE2E.F2Night (ScheduleRecipe RecipeAgrees DeliveryDigest)
open AspisE2E.F2Reduction (Inter)
open AspisE2E.IdealKeyRecovery
open AspisE2E.F2WitnessIdeal (KQ realKDF)
open AspisE2E.WitnessHardnessN1
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.SpendRelation (Wspend)
open AspisRRFastDec

abbrev WalletBuilderAux (dom : Finset Bytes) (n : Nat) (A : Type) :=
  (PreparedWalletPlan × A) × ((↥dom → State) × (Fin n → PTOP.AspisPrivacyCertificate50P.PC50))

def walletBuilderAux {I A : Type} (sched : I → List CompiledPayment) (dom : Finset Bytes) (n : Nat)
    (view : I → PreparedWalletPlan × A) (ω : Σ i, TapeDraw sched i) :
    WalletBuilderAux dom n A :=
  (view ω.1, walletDrawView (MultiTable.protocols (compiledRows (sched ω.1))) dom n ω.2)

/-- The outer view takes the plan from the existing counted wallet
preparation. A total default serves only tapes without a prepared plan. -/
def prepareWalletTapeView {I A : Type} (sched : I → List CompiledPayment)
    (hn : ∀ i, 0 < (sched i).length)
    (rows : ∀ i, Fin (sched i).length → ScheduleRecipe)
    (H : I → List U8 → DeliveryDigest) (key : I → Key) (salts : I → List Key)
    (extra : I → A) (fallback : PreparedWalletPlan) (i : I) : PreparedWalletPlan × A :=
  let result := prepareWalletPlan (hn i) (rows i) R0P.poseidonPermutation
    (H i) (R0P.ownerKey (key i)) (salts i)
  (result.2.getD fallback, extra i)

theorem drawLaw_preparedWalletBuilder {I A J : Type}
    (Phi : Law I) (sched : I → List CompiledPayment) (hn : ∀ i, 0 < (sched i).length)
    (rest : ∀ i, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : Budget) (dom : Finset Bytes) (pi : Equiv.Perm State) (coins : Bank.Coins)
    (key : I → Key) (salts : I → List Key) (extra : I → A) (fallback : PreparedWalletPlan)
    (rows : ∀ i, Fin (sched i).length → ScheduleRecipe) (H : I → List U8 → DeliveryDigest)
    (adv : WalletBuilderAux dom b.calls A → Inter Query AspisRR.Public J)
    (ext : J × List AspisRR.Public → KQ (List (AspisRR.Public × Wspend)))
    (hOuter : KeyUniformIndep Phi key
      (prepareWalletTapeView sched hn rows H key salts extra fallback))
    (hRows : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      RecipeAgrees (H i) (R0P.ownerKey (key i)) (key i) (salts i) (sched i)[j] (rows i j)) :
    let view := prepareWalletTapeView sched hn rows H key salts extra fallback
    let law := Law.sigmaD Phi (drawLaw sched rest b dom pi coins)
    let aux := walletBuilderAux sched dom b.calls view
    let B := preparedWalletBuilder (fun a => a.1.1) adv ext
    KeyUniformIndep law (fun ω => key ω.1) aux ∧
    (∀ a pk nfs F, qs F (B.rd.pre a pk nfs) = []) ∧
    (∀ ω ∈ law.weights.map Prod.fst,
      (∃ idx : Fin (sched ω.1).length → Option Nat,
        (∀ i, Matches (B.salts (aux ω)) (key ω.1) (typed (sched ω.1)[i]) (idx i)) ∧
        run realKDF (B.build (aux ω) (R0P.ownerKey (key ω.1))
          ((B.salts (aux ω)).map (R0P.nullifierHash (key ω.1)))) =
            mask (sched ω.1) (hn ω.1) idx) ∧
      answer (routed (sched ω.1) (hn ω.1)) =
        B.rd.ans (aux ω) (B.rd.table (aux ω) (key ω.1))) := by
  intro view law aux B
  refine ⟨(drawLaw_walletView_unif_iff Phi sched rest b dom pi coins key view).mpr hOuter, ?_, ?_⟩
  · intro a pk nfs F
    exact preparedWalletBuilder_preQueries (fun a : WalletBuilderAux dom b.calls A => a.1.1)
      adv ext a pk nfs F
  · intro ω hω
    have hi := (joint_support Phi (drawLaw sched rest b dom pi coins) ω hω).1
    let i := ω.1
    let p := mask (sched i) (hn i) (fun j => (rows i j).index)
    have hm := (prepareWalletPlan_mask (sched i) (hn i) (rows i) (H i)
      (key i) (salts i) (hRows i hi)).1
    have hv : (aux ω).1.1 = ⟨salts i, p⟩ := by
      change ((prepareWalletPlan (hn i) (rows i) R0P.poseidonPermutation (H i)
        (R0P.ownerKey (key i)) (salts i)).2.getD fallback) = _
      rw [hm]
      rfl
    have hs : (aux ω).1.1.salts = salts i := congrArg PreparedWalletPlan.salts hv
    have hready : (prepareWalletPlan (hn i) (rows i) R0P.poseidonPermutation (H i)
        (R0P.ownerKey (key i)) (aux ω).1.1.salts).2 = some (aux ω).1.1 := by
      rw [hs, hv]
      exact hm
    have hr (j : Fin (sched i).length) : RecipeAgrees (H i) (R0P.ownerKey (key i))
      (key i) (aux ω).1.1.salts (sched i)[j] (rows i j) := by
      rw [hs]
      exact hRows i hi j
    obtain ⟨hMatches, hPlan, hFac⟩ := preparedWalletBuilder_agrees
      (fun a : WalletBuilderAux dom b.calls A => a.1.1) adv ext
      (aux ω) (sched i) (hn i) (rows i) (H i) (key i) hr hready
    exact ⟨⟨fun j => (rows i j).index, hMatches, hPlan⟩, hFac.symm⟩

#print axioms drawLaw_preparedWalletBuilder
end AspisE2E.F2Morning
