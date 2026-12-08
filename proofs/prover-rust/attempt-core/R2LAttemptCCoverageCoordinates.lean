import R2LAttemptCCoverageWrite
import R2LAttemptCWeightCanonical

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false


/-- Four consecutive writes replace exactly their interval. -/
theorem coverage_four_frame_core {A : Type*} (a k : Nat) (old v0 v1 v2 v3 : A) :
    (if k=a+3 then v3 else if k=a+2 then v2 else if k=a+1 then v1 else
      if k=a then v0 else old) =
    if a≤k ∧ k<a+4 then
      (if k-a=0 then v0 else if k-a=1 then v1 else if k-a=2 then v2 else v3)
    else old := by
  by_cases h0 : k=a
  · subst k; simp
  · by_cases h1 : k=a+1
    · subst k; simp
    · by_cases h2 : k=a+2
      · subst k; simp
      · by_cases h3 : k=a+3
        · subst k; simp
        · have h : ¬(a≤k ∧ k<a+4) := by omega
          simp only [h0,h1,h2,h3,h,ite_false]

def coverageRead (c : CoverageColumn) (k : Nat) : aspis_core.field.M31 :=
  (c[k/112]!)[k%112]!

def coveragePut (c : CoverageColumn) (a : Usize) (v : aspis_core.field.M31) : CoverageColumn :=
  c.set (coverageBlock a) (c[(coverageBlock a).val]!.set (coverageOffset a) v)

def coverageInstall (c : CoverageColumn) (a : Usize) (v : aspis_core.field.QM31) : CoverageColumn :=
  coveragePut (coveragePut (coveragePut (coveragePut c a v.c0.a)
    (Usize.wrapping_add a 1#usize) v.c0.b)
    (Usize.wrapping_add a 2#usize) v.c1.a) (Usize.wrapping_add a 3#usize) v.c1.b

theorem coverage_write_total (c : CoverageColumn) (a : Usize) (v : aspis_core.field.M31)
    (ha : a.val<1344) : coverageWrite c a v=ok (coveragePut c a v) := by
  exact if_pos (show a.val/112<12 by omega)

theorem coverage_put_readback (c : CoverageColumn) (a : Usize) (v : aspis_core.field.M31)
    (k : Nat) (hk : k<1344) :
    coverageRead (coveragePut c a v) k=if k=a.val then v else coverageRead c k := by
  have hq : k/112<12 := by omega
  have hm : k%112<112 := Nat.mod_lt _ (by decide)
  have equiv : k=a.val ↔ k/112=(coverageBlock a).val ∧ k%112=(coverageOffset a).val := by
    rw [(coverage_block_spec a).2,(coverage_offset_spec a).2]
    omega
  unfold coverageRead coveragePut
  by_cases same : k/112=(coverageBlock a).val
  · rw [Array.getElem!_Nat_set_eq c (coverageBlock a) (k/112) _ ⟨same.symm,by
      simpa only [Array.length,Array.property,show (12#usize).val=12 from rfl] using hq⟩]
    by_cases off : k%112=(coverageOffset a).val
    · rw [Array.getElem!_Nat_set_eq _ (coverageOffset a) (k%112) v ⟨off.symm,by
        simpa only [Array.length,Array.property,show (112#usize).val=112 from rfl] using hm⟩]
      rw [if_pos (equiv.mpr ⟨same,off⟩)]
    · rw [Array.getElem!_Nat_set_ne _ (coverageOffset a) (k%112) v (Ne.symm off)]
      rw [if_neg (fun h => off (equiv.mp h).2),same]
  · rw [Array.getElem!_Nat_set_ne c (coverageBlock a) (k/112) _ (Ne.symm same)]
    rw [if_neg (fun h => same (equiv.mp h).1)]

theorem coverage_install_total (platform : I1.PlatformWord64) (c : CoverageColumn)
    (a : Usize) (v : aspis_core.field.QM31) (ha : a.val+3<1344) :
    prover.guard3.coverage_set c a v=ok (coverageInstall c a v) := by
  have h1 := I2.wrap_add_small platform a 1#usize (by change a.val+1<65536;omega)
  have h2 := I2.wrap_add_small platform a 2#usize (by change a.val+2<65536;omega)
  have h3 := I2.wrap_add_small platform a 3#usize (by change a.val+3<65536;omega)
  have b1 : (Usize.wrapping_add a 1#usize).val<1344 := by rw [h1];change a.val+1<1344;omega
  have b2 : (Usize.wrapping_add a 2#usize).val<1344 := by rw [h2];change a.val+2<1344;omega
  have b3 : (Usize.wrapping_add a 3#usize).val<1344 := by rw [h3];exact ha
  simp only [guard3_coverage_set_spec,coverage_write_total c a _ (by omega),bind_ok,
    coverage_write_total _ _ _ b1,coverage_write_total _ _ _ b2,coverage_write_total _ _ _ b3,
    coverageInstall]

theorem coverage_install_readback (platform : I1.PlatformWord64) (c : CoverageColumn)
    (a : Usize) (v : aspis_core.field.QM31) (ha : a.val+3<1344) (k : Nat) (hk : k<1344) :
    coverageRead (coverageInstall c a v) k=
      if a.val≤k ∧ k<a.val+4 then weightLimb v (k-a.val) else coverageRead c k := by
  have h1 := I2.wrap_add_small platform a 1#usize (by change a.val+1<65536;omega)
  have h2 := I2.wrap_add_small platform a 2#usize (by change a.val+2<65536;omega)
  have h3 := I2.wrap_add_small platform a 3#usize (by change a.val+3<65536;omega)
  simp only [coverageInstall,coverage_put_readback _ _ _ k hk,h1,h2,h3,
    show (1#usize).val=1 from rfl,show (2#usize).val=2 from rfl,show (3#usize).val=3 from rfl,
    weightLimb]
  exact coverage_four_frame_core a.val k _ _ _ _ _

theorem coverage_install_canonical (platform : I1.PlatformWord64) (c : CoverageColumn)
    (a : Usize) (v : aspis_core.field.QM31) (ha : a.val+3<1344)
    (cc : ∀ k,k<1344 → CanonM31 (coverageRead c k)) (cv : CanonQM31 v) :
    ∀ k,k<1344 → CanonM31 (coverageRead (coverageInstall c a v) k) := by
  intro k hk
  rw [coverage_install_readback platform c a v ha k hk]
  split
  · exact weight_limb_canonical v cv _
  · exact cc k hk

#print axioms coverage_four_frame_core
#print axioms coverage_write_total
#print axioms coverage_put_readback
#print axioms coverage_install_total
#print axioms coverage_install_readback
#print axioms coverage_install_canonical
end PTOP.R2L.C
end
