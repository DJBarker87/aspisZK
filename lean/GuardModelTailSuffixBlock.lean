import GuardModelCorrectedTail

/-! First-family tails have zero second-round suffix. This supplies the
actual family-visit premise of the inherited guard4 rank argument. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords PTOP.EndLink
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

theorem fixed_tail_suffix_block {Ch : Type} (c : Public Ch)
    (d : Fin 256) (a : Fin 4) (k : Fin 7) :
    tailColumnFixed c (wire d a) ⟨14+k.val,by omega⟩ =
      c.alpha0^a.val * tailColumnFixed c (wire d 0) ⟨14+k.val,by omega⟩ := by
  have h0 : ¬14+k.val=0 := by omega
  have h7 : ¬14+k.val<7 := by omega
  have h14 : ¬14+k.val<14 := by omega
  have hma : (4*d.val+a.val)%4=a.val := by omega
  have hda : (4*d.val+a.val)/4=d.val := by omega
  have hqa : (4*d.val+a.val)/16=d.val/4 := by omega
  have hm0 : (4*d.val+0)%4=0 := by omega
  have hd0 : (4*d.val+0)/4=d.val := by omega
  have hq0 : (4*d.val+0)/16=d.val/4 := by omega
  simp only [tailColumnFixed,wire,Fin.val_mk,Fin.val_zero,if_neg h0,dif_neg h7,if_neg h14,
    hma,hda,hqa,hm0,hd0,hq0,pow_zero,mul_one]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs
  · rw [div_eq_mul_inv,div_eq_mul_inv]
    ring
  · simp

#print axioms fixed_tail_suffix_block
end PTOP.GuardModel
