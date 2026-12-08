import I3StdValueMap
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] UScalar.cMax

theorem bounded_selector_row_success
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) (row : Usize)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (hh : (Usize.wrapping_shr row 4#u32).val < 64) (hl : (row &&& 15#usize).val < 16) :
    ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors row=ok out ∧ CanonQM31 out := by
  have rh := I2.array_index_known12 selectors.high (Usize.wrapping_shr row 4#u32) _
    (by simpa only [Array.length,Array.property,show (64#usize).val=64 from rfl] using hh) rfl
  have rl := I2.array_index_known12 selectors.low (row &&& 15#usize) _
    (by simpa only [Array.length,Array.property,show (16#usize).val=16 from rfl] using hl) rfl
  have ca := I1.array_index_preserves CanonQM31 selectors.high ch _ _ rh
  have cb := I1.array_index_preserves CanonQM31 selectors.low cl _ _ rl
  obtain ⟨out,ho,co,eo⟩ := qm31_mul_refines _ _ ca cb
  refine ⟨out,?_,co⟩
  simp only [aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row,lift,bind_ok,rh,rl,ho]

theorem valueMapModel_success (platform : I1.PlatformWord64)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q) :
    ∃ out, valueMapModel selectors=ok out := by
  obtain ⟨q0,h0,c0⟩ := bounded_selector_row_success selectors 1008#usize ch cl (by
    change (Usize.wrapping_shr 1008#usize 4#u32).bv.toNat < 64
    simp only [Usize.wrapping_shr_bv_eq,BitVec.ushiftRight_eq',BitVec.toNat_ushiftRight,UScalar.bv_toNat]
    change (1008 >>> (4 % System.Platform.numBits)) < 64
    rcases platform with hbits | hbits <;> (rw [hbits]; decide)) (by decide)
  obtain ⟨q1,h1,c1⟩ := bounded_selector_row_success selectors 1010#usize ch cl (by
    change (Usize.wrapping_shr 1010#usize 4#u32).bv.toNat < 64
    simp only [Usize.wrapping_shr_bv_eq,BitVec.ushiftRight_eq',BitVec.toNat_ushiftRight,UScalar.bv_toNat]
    change (1010 >>> (4 % System.Platform.numBits)) < 64
    rcases platform with hbits | hbits <;> (rw [hbits]; decide)) (by decide)
  obtain ⟨q2,h2,c2⟩ := bounded_selector_row_success selectors 1012#usize ch cl (by
    change (Usize.wrapping_shr 1012#usize 4#u32).bv.toNat < 64
    simp only [Usize.wrapping_shr_bv_eq,BitVec.ushiftRight_eq',BitVec.toNat_ushiftRight,UScalar.bv_toNat]
    change (1012 >>> (4 % System.Platform.numBits)) < 64
    rcases platform with hbits | hbits <;> (rw [hbits]; decide)) (by decide)
  exact ⟨Array.make 3#usize [q0,q1,q2],by simp only [valueMapModel,h0,h1,h2,bind_ok]⟩

#print axioms bounded_selector_row_success
#print axioms valueMapModel_success
end I3
