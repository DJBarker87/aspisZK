import F2MorningPreparedDistinct
import AspisRRRealSwap

/-! Exact weighted criterion for the current prepared-wallet projection.
Only the finitely many values actually represented by the outer law matter. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open scoped BigOperators
open Aeneas.Std HonestCall ManySpend AspisRRFastDec
open ManySpend.Multi (CompiledPayment compiledRows)
open AspisE2E.F2Law (drawLaw)
open AspisE2E.F2Keyed
open AspisE2E.F2Night (ScheduleRecipe DeliveryDigest)
open AspisE2E.WitnessHardnessN1
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisRR.RealSwap (mass_partition)
open AspisRR.RealHidden (mass_zero)
open HonestCall.Rev2 (mass_congr_support)

theorem keyUniformIndep_iff_fibre_balance {I A : Type}
    (Phi : Law I) (key : I → Key) (v : I → A) :
    KeyUniformIndep Phi key v ↔
      ∀ a ∈ Phi.weights.map (fun z => v z.1), ∀ k,
        Phi.mass (fun i => key i = k ∧ v i = a) = Phi.mass (fun i => v i = a) / p8 := by
  classical
  constructor
  · intro h a _ k
    exact h k (fun w => w = a)
  · intro h k E
    rw [mass_partition Phi v (fun i => key i = k ∧ E (v i)),
      mass_partition Phi v (fun i => E (v i)), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases he : E a
    · have hl : Phi.mass (fun i => (key i = k ∧ E (v i)) ∧ v i = a) =
          Phi.mass (fun i => key i = k ∧ v i = a) := by
        apply mass_congr_support
        intro i _
        exact ⟨fun hi => ⟨hi.1.1, hi.2⟩, fun hi => ⟨⟨hi.1, hi.2.symm ▸ he⟩, hi.2⟩⟩
      have hr : Phi.mass (fun i => E (v i) ∧ v i = a) = Phi.mass (fun i => v i = a) := by
        apply mass_congr_support
        intro i _
        exact ⟨And.right, fun hi => ⟨hi.symm ▸ he, hi⟩⟩
      rw [hl, hr]
      exact h a (List.mem_toFinset.mp ha) k
    · have hl : Phi.mass (fun i => (key i = k ∧ E (v i)) ∧ v i = a) = 0 := by
        apply mass_zero
        intro i hi
        exact he (hi.2 ▸ hi.1.2)
      have hr : Phi.mass (fun i => E (v i) ∧ v i = a) = 0 := by
        apply mass_zero
        intro i hi
        exact he (hi.2 ▸ hi.1)
      rw [hl, hr, zero_div]

theorem drawLaw_preparedView_unif_iff_fibre_balance {I A : Type}
    (Phi : Law I) (sched : I → List CompiledPayment) (hn : ∀ i, 0 < (sched i).length)
    (rest : ∀ i, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : Budget) (dom : Finset Bytes) (pi : Equiv.Perm State) (coins : Bank.Coins)
    (rows : ∀ i, Fin (sched i).length → ScheduleRecipe)
    (H : I → List U8 → DeliveryDigest) (key : I → Key) (salts : I → List Key)
    (extra : I → A) (fallback : PreparedWalletPlan) :
    let v := prepareWalletTapeView sched hn rows H key salts extra fallback
    KeyUniformIndep (Law.sigmaD Phi (drawLaw sched rest b dom pi coins)) (fun ω => key ω.1)
      (walletBuilderAux sched dom b.calls v) ↔
      ∀ a ∈ Phi.weights.map (fun z => v z.1), ∀ k,
        Phi.mass (fun i => key i = k ∧ v i = a) = Phi.mass (fun i => v i = a) / p8 := by
  intro v
  exact (drawLaw_walletView_unif_iff Phi sched rest b dom pi coins key v).trans
    (keyUniformIndep_iff_fibre_balance Phi key v)

#print axioms keyUniformIndep_iff_fibre_balance
#print axioms drawLaw_preparedView_unif_iff_fibre_balance
end AspisE2E.F2Morning
