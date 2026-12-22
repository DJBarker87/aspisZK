import Links11
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO
open V2.Sound.RO.Exchange V2.Prover7 V2.ProverRefine4 V2.ProverRefine5
open V2.Prover7.Withdrawal (recovered statement)
open aspis_statement.pool_v1.f5w24_trace
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

open Payment V2.Helper3
attribute [local irreducible] statement recovered fromCols Pin3.inactive rustHelperOne

theorem complete_sum (f : IOP.Row → F) (z : F × F)
    (hi : (∑ i, if Pin3.inactive (number i) then f i else 0) = 0)
    (ha : ∀ k, f (rustActiveRow k) = rustHelperOne statement unmasked z k) :
    (∑ i, f i) = 0 := by
  have e := Pin3.activeSum f
  rw [hi,sub_zero] at e
  rw [e,← Finset.sum_subset (s₁ := Finset.univ.image rustActiveRow) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun _ _ _ _ h => rustActiveRow_inj h)]
    refine Eq.trans (Finset.sum_congr rfl ?_) (rustHelperOne_sum statement unmasked linked z)
    intro k _
    have active_k : Pin3.inactive (number (rustActiveRow k)).val = false := by
      rw [Pin3.maskAt,rustActiveRow,Equiv.apply_symm_apply,rustActiveIdx_active]
    rw [Pin3.cut,active_k,ite_eq_right (by decide : ¬ false = true),ha]
  · intro i _ h
    unfold Pin3.cut
    rw [Pin3.maskAt]
    split
    · rfl
    · rename_i ne
      obtain ⟨k,hk⟩ := rustActiveIdx_surj (number i) (Bool.eq_false_iff.mpr ne)
      exfalso
      apply h
      refine Finset.mem_image.mpr ⟨k,Finset.mem_univ _,?_⟩
      rw [rustActiveRow,hk,Equiv.symm_apply_apply]

theorem helper_sums {a : SumIn} {ms} (h : AtSum a ms) :
    ∀ j, Pin3.sums (fromCols a.cols) j = 0 := by
  obtain ⟨l,r⟩ := h.2.2.2.2.2.2
  have il : (∑ i, if Pin3.inactive (number i) then fromCols a.cols 27 i else 0) = 0 := by
    rw [← Equiv.sum_comp rowOrder]
    simp only [fromCols,Equiv.symm_apply_apply]
    exact l
  have ir : (∑ i, if Pin3.inactive (number i) then fromCols a.cols 28 i else 0) = 0 := by
    rw [← Equiv.sum_comp rowOrder]
    simp only [fromCols,Equiv.symm_apply_apply]
    exact r
  have hl := complete_sum _ _ il (fun k => (active h k).1)
  have hr := complete_sum _ _ ir (fun k => (active h k).2)
  intro j
  unfold Pin3.sums
  by_cases even : j.val % 2 = 0
  · simp only [even,true_or,ite_true]
    by_cases low : j.val < 2
    · simp only [ite_eq_left low]; exact hl
    · simp only [ite_eq_right low]; exact hr
  · simp only [even,false_or]
    by_cases low : j.val < 2
    · simp only [ite_eq_left low]; exact il
    · simp only [ite_eq_right low]; exact ir

#print axioms complete_sum
#print axioms helper_sums
end
end V2.Prover11
