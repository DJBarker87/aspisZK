import CompilerRowCopyOpen26
import CompilerRowSemanticColumns23
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- Lane 26 of `semantic_columns` is the (cloned) helper array `h1` it was called with. -/
theorem semantic_columns_h1_26 (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 g d : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (h : host_semantic.semantic_columns c1 h1 g d=ok columns) :
    (columns[26]!).val = h1.val := by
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
  have e0 : s0 = Array.to_slice h1 := by simpa [lift] using hs0.symm
  obtain ⟨v,hv,post⟩ := I2.spec_return7 _ _ (alloc.slice.Slice.to_vec_spec aspis_core.field.QM31.Insts.CoreCloneClone s0 (by intro x _; rfl))
  have e : v = v52 := Result.ok_injective (hv.symm.trans hv52)
  subst e
  rw [← hc]
  have hv' : v.val = h1.val := by
    have := congrArg (fun s : Slice aspis_core.field.QM31 => s.val) post
    simp only [e0] at this
    have h3 : (Array.to_slice h1).val = h1.val := by simp
    exact this.symm.trans h3
  simpa [Array.make] using hv'

/-- Helper lane (item 3, lane half): the oracle lane polynomial of the helper column at the Boolean point of
row `r0` evaluates to the column cell. -/
theorem hhelp_lane26 (columns : QColumns) (point : Nat → Polynomial QM31Exact) (ph : Polynomial QM31Exact)
    (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i<10 → (point i).eval x = if (r0/2^(9-i))%2=0 then 0 else 1)
    (hph : ph = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 26) :
    ph.eval x = colCell23 columns 26 r0 := by
  rw [hph,claimAt_eval23 columns point x r0 hr0 hp 0 26 (by omega) (by omega),statementRow23_zero]

#print axioms semantic_columns_h1_26
#print axioms hhelp_lane26
end I3
