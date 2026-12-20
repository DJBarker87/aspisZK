import F2MorningDriverCommonLaw
import F2MorningChronologicalSelector
import F2MorningWalletView

/-! Across the finite support of an outer experiment, use the same
independent simulator coin domain for every public protocol roster. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace AspisE2E.F2Morning.Probe

open HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.RrFix
open AspisE2E.F2Keyed AspisE2E.WitnessHardnessN1 F2Average
open PTOP.R2L PTOP.Satisfier
open PTOP.AspisPrivacyCertificate50P (PC50)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
open Classical

def rosterDemand (P : ProtSig) : Nat :=
  FiniteDraw.menuDemand (fun j => rowDraw (P.2 j))

/-- The demand is fixed by the outer law, before the run and its
challenged key. It is used symbolically as a finite domain size. -/
def campaignDemand {I : Type} (Phi : Law I) (P : I → ProtSig) : Nat :=
  ∏ i ∈ (Phi.weights.map Prod.fst).toFinset, rosterDemand (P i)

theorem campaignDemand_pos {I : Type} (Phi : Law I) (P : I → ProtSig) :
    0 < campaignDemand Phi P :=
  Finset.prod_pos (fun i _ => FiniteDraw.menuDemand_pos (fun j => rowDraw ((P i).2 j)))

theorem campaignDemand_covers {I : Type} (Phi : Law I) (P : I → ProtSig)
    (i : I) (hi : i ∈ Phi.weights.map Prod.fst) (j : Fin (P i).1) :
    (rowDraw ((P i).2 j)).Covered (campaignDemand Phi P) := by
  apply FiniteDraw.covered_of_demand_dvd
  apply Nat.dvd_trans _ (Finset.dvd_prod_of_mem (fun k => rosterDemand (P k)) (List.mem_toFinset.mpr hi))
  exact Finset.dvd_prod_of_mem (fun k : Fin (P i).1 => FiniteDraw.demand (rowDraw ((P i).2 k)))
    (Finset.mem_univ j)

abbrev ROMCoins (D n : Nat) := Fin n → PC50 × (Fin (4 * PTOP.CallLawPivot.K) → Fin D)

def romCoinLaw {I : Type} (Phi : Law I) (P : I → ProtSig) (wallet : Law PC50) (n : Nat) :
    Law (ROMCoins (campaignDemand Phi P) n) := by
  letI : Nonempty (Fin (campaignDemand Phi P)) :=
    Fin.pos_iff_nonempty.mp (campaignDemand_pos Phi P)
  exact tapeLaw (commonOrdinalLaw (campaignDemand Phi P) wallet) n

/-- Adding the common ROM coins preserves exactly the original key
uniformity/independence question for the actual outer view. -/
theorem romCoinLaw_uniform_iff {I Aux : Type}
    (Phi : Law I) (P : I → ProtSig) (wallet : Law PC50) (n : Nat)
    (key : I → Key) (aux : I → Aux) :
    KeyUniformIndep (Law.sigmaD Phi (fun _ => romCoinLaw Phi P wallet n))
      (fun w => key w.1) (fun w => (aux w.1, w.2)) ↔ KeyUniformIndep Phi key aux := by
  exact sigmaD_commonProjection_unif_iff Phi _ (romCoinLaw Phi P wallet n) (fun _ => id)
    (fun _ _ => rfl) key aux

#print axioms campaignDemand_covers
#print axioms romCoinLaw_uniform_iff
end AspisE2E.F2Morning.Probe
