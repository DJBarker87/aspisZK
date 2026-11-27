import GuardModelTailSuffixBlock
import GuardSufficiencyFamilyVisit

/-! First-family tails have zero second-round suffix. This supplies the
actual family-visit premise of the inherited guard4 rank argument. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords PTOP.EndLink
open PTOP.GuardSufficiencyTail PTOP.GuardSufficiencyFamilyVisit
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

theorem fixed_family0_suffix {Ch : Type} (c : Public Ch)
    (channel : Fin 3) (d : Nat) (hd : d < 256) :
    suffix (familyTailFixed c 0 channel d) = 0 := by
  funext k
  have hi : 4*d+(channel.val+1)<1024 := by omega
  have hz : 4*d<1024 := by omega
  simp only [familyTailFixed,suffix,if_pos rfl,ite_true,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply]
  simp only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hz]
  simpa only [wire,Fin.val_mk,Fin.val_zero,Nat.add_zero] using
    sub_eq_zero.mpr (fixed_tail_suffix_block c (⟨d,hd⟩ : Fin 256)
      ⟨channel.val+1,by omega⟩ k)

theorem fixed_reduced0_suffix {Ch : Type} (c : Public Ch)
    (channel : Fin 3) (d : Nat) (hd : d < 256) :
    suffix (reducedTailFixed c 0 channel d) = 0 := by
  unfold reducedTailFixed
  rw [map_sub,map_sum,fixed_family0_suffix c channel d hd]
  have hz : ∑ i : Fin 22,
      suffix ((algebraMap M31 WideE ((interpolationMatrix c 0)⁻¹.mulVec (interpolation c 0 d) i)) •
        familyTailFixed c 0 channel i.val) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,fixed_family0_suffix c channel i.val (by omega),smul_zero]
  rw [hz,sub_self]

theorem fixed_matrix_tail0 {Ch : Type} (c : Public Ch) (ch : Fin 3) (d : Fin 234) :
    (matricesFixed c).tails0 ch d = reducedTailFixed c 0 ch (22+d.val) := by
  simp only [matricesFixed]

theorem fixed_matrix_interpolation {Ch : Type} (c : Public Ch) (family : Fin 2) :
    (matricesFixed c).interpolation family =
      (fun d : Fin 22 => interpolation c family d.val) := by
  simp only [matricesFixed,matrices]

theorem fixed_both_interpolation_charts {Ch : Type} (c : Public Ch) (passed : guard4Fixed c) :
    scheduledChart (fun d : Fin 22 => interpolation c 0 d.val) ∧
      scheduledChart (fun d : Fin 22 => interpolation c 1 d.val) := by
  have hs : ∀ ch d, suffix ((matricesFixed c).tails0 ch d) = 0 := by
    intro ch d
    rw [fixed_matrix_tail0]
    exact fixed_reduced0_suffix c ch (22+d.val) (by omega)
  have h := guard4_checks_both_families (matricesFixed c) hs passed.2.2.2.2.2
  rw [fixed_matrix_interpolation,fixed_matrix_interpolation] at h
  exact h

#print axioms fixed_family0_suffix
#print axioms fixed_reduced0_suffix
#print axioms fixed_both_interpolation_charts
end PTOP.GuardModel
