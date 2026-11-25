import I3Scalar
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

abbrev prepareC := aspis_core.field.PreparedQm31Multiplier.new.closure.Insts.CoreOpsFunctionFnTupleCM31ArrayM313.call
abbrev multiplyPreparedC := aspis_core.field.PreparedQm31Multiplier.mul.closure.Insts.CoreOpsFunctionFnPairArrayM313CM31CM31.call

def PreparedC (a : Array aspis_core.field.M31 3#usize) (v : CM31Exact) : Prop :=
  (∀ y ∈ a.val, CanonM31 y) ∧ absM31 a[0]! =v.re ∧ absM31 a[1]! =v.im ∧ absM31 a[2]! =v.re+v.im

theorem prepare_cm31 (x : aspis_core.field.CM31) (hx : CanonCM31 x) :
    ∃ a, prepareC () x=ok a ∧ PreparedC a (absCM31 x) := by
  obtain ⟨sum,hs,cs,es⟩ := m31_add_refines x.a x.b hx.1 hx.2
  let a := Array.make 3#usize [x.a,x.b,sum]
  refine ⟨a,?_,?_,?_,?_,?_⟩
  · simp only [prepareC,aspis_core.field.PreparedQm31Multiplier.new.closure.Insts.CoreOpsFunctionFnTupleCM31ArrayM313.call,hs,bind_ok]
    rfl
  · intro y hy
    simp only [a,Array.make_val,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact hx.1
    · exact hx.2
    · exact cs
  · simp [a,Array.getElem!_Nat_eq,absCM31]
  · simp [a,Array.getElem!_Nat_eq,absCM31]
  · simpa [a,Array.getElem!_Nat_eq,absCM31] using es

theorem prepared_cm31_mul (a : Array aspis_core.field.M31 3#usize) (v : CM31Exact)
    (hprep : PreparedC a v) (right : aspis_core.field.CM31) (hr : CanonCM31 right) :
    ∃ out, multiplyPreparedC () (a,right)=ok out ∧ CanonCM31 out ∧
      absCM31 out=v*absCM31 right := by
  obtain ⟨ca,va,vb,vs⟩ := hprep
  have h0 := I2.array_index_known12 a 0#usize a[0]! (by simp [Array.length]) rfl
  have h1 := I2.array_index_known12 a 1#usize a[1]! (by simp [Array.length]) rfl
  have h2 := I2.array_index_known12 a 2#usize a[2]! (by simp [Array.length]) rfl
  have c0 := I1.array_index_preserves CanonM31 a ca 0#usize a[0]! h0
  have c1 := I1.array_index_preserves CanonM31 a ca 1#usize a[1]! h1
  have c2 := I1.array_index_preserves CanonM31 a ca 2#usize a[2]! h2
  obtain ⟨m0,hm0,cm0,em0⟩ := m31_mul_refines a[0]! right.a c0 hr.1
  obtain ⟨m1,hm1,cm1,em1⟩ := m31_mul_refines a[1]! right.b c1 hr.2
  obtain ⟨s,hs,cs,es⟩ := m31_add_refines right.a right.b hr.1 hr.2
  obtain ⟨m2,hm2,cm2,em2⟩ := m31_mul_refines a[2]! s c2 cs
  obtain ⟨ra,hra,cra,era⟩ := m31_sub_refines m0 m1 cm0 cm1
  obtain ⟨t,ht,ct,et⟩ := m31_sub_refines m2 m0 cm2 cm0
  obtain ⟨rb,hrb,crb,erb⟩ := m31_sub_refines t m1 ct cm1
  refine ⟨⟨ra,rb⟩,?_,⟨cra,crb⟩,?_⟩
  · simp only [multiplyPreparedC,aspis_core.field.PreparedQm31Multiplier.mul.closure.Insts.CoreOpsFunctionFnPairArrayM313CM31CM31.call,
      uncurry_apply_pair,h0,h1,h2,hm0,hm1,hs,hm2,hra,ht,hrb,bind_ok]
  · have em0' : absM31 m0=v.re*absM31 right.a := by rw [em0,va]
    have em1' : absM31 m1=v.im*absM31 right.b := by rw [em1,vb]
    have em2' : absM31 m2=(v.re+v.im)*(absM31 right.a+absM31 right.b) := by rw [em2,vs,es]
    ext <;> simp [absCM31,era,erb,et,em0',em1',em2'] <;> ring

#print axioms prepare_cm31
#print axioms prepared_cm31_mul
end I3
