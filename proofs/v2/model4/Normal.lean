import model4.Valid
import Priv3.Example
noncomputable section
namespace V2Model.Withdrawal
open V2.ZK3.P15 (swapDigits_1023 perm_number_symm)
open V2 V2.Sound V2.Sound.RO V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK3 V2.ZK3.Honest V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

def wTraceLog : IOP.Witness M := fun c i =>
  if (Payment.number i).val = 1023 then
    -(∑ r ∈ Finset.univ.erase (⟨1023, by decide⟩ : Fin 1024),
      if ZK3.Concrete.inactive (Payment.swapDigits r).val then raw table r.val c.val else 0)
  else raw table (Payment.number i).val c.val


theorem normalCovers : covers wTraceLog := by
  intro r hr c hc
  simp only [Payment.cell,Payment.ordered,wTraceLog,Equiv.symm_apply_apply,
    Equiv.apply_symm_apply,Nat.mod_eq_of_lt (show r < 1024 by omega), Nat.mod_eq_of_lt hc,
    show r ≠ 1023 by omega,↓reduceIte]
  rfl

theorem normalValid : Valid (Payment.Pin3.relation stmt Geom.v2Geometry) wTraceLog :=
  validOf normalCovers

theorem wTraceCoeff_normal : normal (coeffWitness wTraceLog) := by
  funext c
  unfold ZK3.Concrete.observe
  simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Pi.zero_apply, smul_eq_mul]
  let r1023 : Fin 1024 := ⟨1023, by decide⟩
  let π : Equiv.Perm (Fin 1024) := Payment.involution.toPerm Payment.swapDigits
  have h1023 : ZK3.Concrete.inactive (1023 : ℕ) = true := by decide
  rw [← Equiv.sum_comp π]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1023)]
  have hterm : ∀ r : Fin 1024,
      (if ZK3.Concrete.inactive (π r).val = true then (1 : M) else 0) *
        coeffWitness wTraceLog c (Payment.number.symm (π r)) =
      if ZK3.Concrete.inactive (Payment.swapDigits r).val = true then
        wTraceLog c (Payment.number.symm r) else 0 := by
    intro r
    have hpi : π r = Payment.swapDigits r := rfl
    have hcw : coeffWitness wTraceLog c (Payment.number.symm (π r)) =
        wTraceLog c (Payment.number.symm r) := by
      rw [hpi]
      unfold coeffWitness IOP.unpermute
      rw [perm_number_symm, Payment.involution]
    rw [hcw]
    by_cases h : ZK3.Concrete.inactive (Payment.swapDigits r).val = true
    · rw [ite_eq_left (by rwa [hpi]), ite_eq_left h, one_mul]
    · rw [ite_eq_right (by rwa [hpi]), ite_eq_right h, zero_mul]
  rw [hterm r1023]
  rw [Finset.sum_congr rfl fun r _ => hterm r]
  have hsw : Payment.swapDigits r1023 = r1023 := swapDigits_1023
  rw [hsw, ite_eq_left h1023]
  have h1023_val : wTraceLog c (Payment.number.symm r1023) =
      -(∑ r ∈ Finset.univ.erase r1023,
        if ZK3.Concrete.inactive (Payment.swapDigits r).val then raw table r.val c.val else 0) := by
    unfold wTraceLog; simp [r1023]
  rw [h1023_val]
  have hrest : (∑ r ∈ Finset.univ.erase r1023,
      if ZK3.Concrete.inactive (Payment.swapDigits r).val = true then wTraceLog c (Payment.number.symm r) else 0) =
      ∑ r ∈ Finset.univ.erase r1023,
        if ZK3.Concrete.inactive (Payment.swapDigits r).val = true then raw table r.val c.val else 0 := by
    apply Finset.sum_congr rfl
    intro r hr
    have hne : r.val ≠ 1023 := fun h => (Finset.ne_of_mem_erase hr) (Fin.ext h)
    unfold wTraceLog; simp [hne]
  rw [hrest, neg_add_cancel]


#print axioms normalValid
#print axioms wTraceCoeff_normal
end V2Model.Withdrawal
