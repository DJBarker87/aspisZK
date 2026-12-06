import I3CubeSumTotal
import I3SideFoldTotal
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem base_scalar_512 : baseToQ (absM31 (512#u32))=(512 : QM31Exact) := by
  have h : absM31 (512#u32)=((512:Nat) : M31Exact) := rfl
  rw [h,map_natCast]
  rfl

theorem canon_512 : CanonM31 (512#u32) := by
  unfold CanonM31
  change 512 < P
  unfold P
  norm_num

/-- The emitted initial claim computation: row mask sum plus 512 times each side fold. -/
theorem initial_claim_arithmetic (platform : I1.PlatformWord64) (columns : QColumns)
    (hcols : ColumnShape columns) (dc : Array aspis_core.field.QM31 1024#usize)
    (hc : ∀ y ∈ dc.val, CanonQM31 y)
    (total q0 q1 q2 q3 s1 s2 : aspis_core.field.QM31)
    (htotal : host_semantic.rows_mask_sum columns=ok total)
    (hf0 : host_semantic.side_fold dc 0#usize=ok q0)
    (hm0 : aspis_core.field.QM31.mul_m31 q0 512#u32=ok q1)
    (ha0 : aspis_core.field.QM31.add total q1=ok s1)
    (hf1 : host_semantic.side_fold dc 1#usize=ok q2)
    (hm1 : aspis_core.field.QM31.mul_m31 q2 512#u32=ok q3)
    (ha1 : aspis_core.field.QM31.add s1 q3=ok s2) :
    CanonQM31 s2 ∧ absQM31 s2=absQM31 total+
      512*((extraSidePolynomial dc 0).eval 0+(extraSidePolynomial dc 0).eval 1)+
      512*((extraSidePolynomial dc 1).eval 0+(extraSidePolynomial dc 1).eval 1) := by
  obtain ⟨ct,etot,hex⟩ := rows_mask_sum_total platform columns hcols total htotal
  obtain ⟨cq0,eq0⟩ := side_fold_readback platform dc 0#usize (by decide) hc q0 hf0
  obtain ⟨cq2,eq2⟩ := side_fold_readback platform dc 1#usize (by decide) hc q2 hf1
  obtain ⟨z1,hz1,cz1,ez1⟩ := qm31_scalar q0 512#u32 cq0 canon_512
  have hz1' : q1=z1 := Result.ok_injective (hm0.symm.trans hz1)
  subst hz1'
  obtain ⟨z3,hz3,cz3,ez3⟩ := qm31_scalar q2 512#u32 cq2 canon_512
  have hz3' : q3=z3 := Result.ok_injective (hm1.symm.trans hz3)
  subst hz3'
  obtain ⟨y1,hy1,cy1,ey1⟩ := qm31_add_refines total q1 ct cz1
  have hy1' : s1=y1 := Result.ok_injective (ha0.symm.trans hy1)
  subst hy1'
  obtain ⟨y2,hy2,cy2,ey2⟩ := qm31_add_refines s1 q3 cy1 cz3
  have hy2' : s2=y2 := Result.ok_injective (ha1.symm.trans hy2)
  subst hy2'
  refine ⟨cy2,?_⟩
  rw [ey2,ey1,ez1,ez3,eq0,eq2,base_scalar_512]
  simp only [show (0#usize).val=0 from rfl,show (1#usize).val=1 from rfl]
  ring

#print axioms base_scalar_512
#print axioms canon_512
#print axioms initial_claim_arithmetic
end I3
