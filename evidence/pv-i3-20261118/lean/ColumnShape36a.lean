import CompilerRowCopyHelper26
import CompilerRowSemanticColumns23
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Lanes 27 and 28 of `semantic_columns` are the (cloned) arrays `g` and `d` it was called with. -/
theorem semantic_columns_gd36 (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 g d : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (h : host_semantic.semantic_columns c1 h1 g d=ok columns) :
    (columns[27]!).val = g.val ∧ (columns[28]!).val = d.val := by
  unfold host_semantic.semantic_columns at h
  obtain ⟨a0,ha0,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b0,hb0,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a1,ha1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b1,hb1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a2,ha2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2,hb2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a3,ha3,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3,hb3,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a4,ha4,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b4,hb4,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a5,ha5,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b5,hb5,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a6,ha6,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b6,hb6,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a7,ha7,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b7,hb7,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a8,ha8,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b8,hb8,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a9,ha9,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b9,hb9,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a10,ha10,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b10,hb10,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a11,ha11,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b11,hb11,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a12,ha12,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b12,hb12,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a13,ha13,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b13,hb13,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a14,ha14,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b14,hb14,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a15,ha15,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b15,hb15,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a16,ha16,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b16,hb16,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a17,ha17,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b17,hb17,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a18,ha18,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b18,hb18,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a19,ha19,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b19,hb19,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a20,ha20,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b20,hb20,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a21,ha21,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b21,hb21,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a22,ha22,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b22,hb22,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a23,ha23,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b23,hb23,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a24,ha24,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b24,hb24,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a25,ha25,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b25,hb25,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨s0,hs0,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v52,hv52,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨s1,hs1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v53,hv53,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨s2,hs2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v54,hv54,h⟩ := I1.bind_returns _ _ _ h
  have hc := Result.ok_injective h
  have e_g : s1 = Array.to_slice g := by simpa [lift] using hs1.symm
  obtain ⟨w_g,hw_g,post_g⟩ := I2.spec_return7 _ _ (alloc.slice.Slice.to_vec_spec aspis_core.field.QM31.Insts.CoreCloneClone s1 (by intro x _; rfl))
  have ee_g : w_g = v53 := Result.ok_injective (hw_g.symm.trans hv53)
  subst ee_g
  have hv_g : w_g.val = g.val := by
    have := congrArg (fun s : Slice aspis_core.field.QM31 => s.val) post_g
    simp only [e_g] at this
    have h3 : (Array.to_slice g).val = g.val := by simp
    exact this.symm.trans h3
  have e_d : s2 = Array.to_slice d := by simpa [lift] using hs2.symm
  obtain ⟨w_d,hw_d,post_d⟩ := I2.spec_return7 _ _ (alloc.slice.Slice.to_vec_spec aspis_core.field.QM31.Insts.CoreCloneClone s2 (by intro x _; rfl))
  have ee_d : w_d = v54 := Result.ok_injective (hw_d.symm.trans hv54)
  subst ee_d
  have hv_d : w_d.val = d.val := by
    have := congrArg (fun s : Slice aspis_core.field.QM31 => s.val) post_d
    simp only [e_d] at this
    have h3 : (Array.to_slice d).val = d.val := by simp
    exact this.symm.trans h3
  rw [← hc]
  simp [Array.make]
  exact ⟨hv_g, hv_d⟩

#print axioms semantic_columns_gd36
end I3
