import I3BasisStages
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem lagrange_take_step (platform : I1.PlatformWord64)
    (b out : Array aspis_core.field.M31 28#usize) (i degree j degree' j' : Usize)
    (den den' : aspis_core.field.M31)
    (hi : i.val<28) (hj : j.val<28) (hne : i≠j) (hd : degree.val≤26)
    (hb : ∀ x ∈ b.val, CanonM31 x) (hden : CanonM31 den)
    (hdeg : (mpoly b).natDegree≤degree.val)
    (success : host_sumcheck.lagrange_basis_loop.body i b degree den j =
      ok (.cont (out,degree',den',j'))) :
    (∀ x ∈ out.val, CanonM31 x) ∧ CanonM31 den' ∧
    degree'.val=degree.val+1 ∧ j'.val=j.val+1 ∧
    mpoly out = mpoly b*(X-C (j.val : M31Exact)) ∧
    absM31 den' = absM31 den*((i.val : M31Exact)-j.val) := by
  unfold host_sumcheck.lagrange_basis_loop.body at success
  have hlt : j<28#usize := by exact hj
  have hbool : (i != j)=true := by simp [hne]
  simp only [hlt, hbool, ↓reduceIte] at success
  obtain ⟨⟨b',d',den2⟩,hpart,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b2,hb2,hpart⟩ := I1.bind_returns _ _ _ hpart
  simp only [lift,bind_ok] at hpart
  obtain ⟨diff,hdiff,hpart⟩ := I1.bind_returns _ _ _ hpart
  obtain ⟨den2',hden2,hpart⟩ := I1.bind_returns _ _ _ hpart
  cases Result.ok_injective hpart
  simp only [lift,bind_ok] at success
  cases Result.ok_injective success
  obtain ⟨cout,poly⟩ := multiply_root_refines platform b out degree j hd hj hb hdeg hb2
  obtain ⟨ci,ei⟩ := small_root i hi
  obtain ⟨cj,ej⟩ := small_root j hj
  obtain ⟨diff',hdiff',cdiff,ediff⟩ := m31_sub_refines _ _ ci cj
  have ed : diff'=diff := Result.ok_injective (hdiff'.symm.trans hdiff)
  subst diff'
  obtain ⟨dv,hdv,cdv,edv⟩ := m31_mul_refines den diff hden cdiff
  have ev : dv=den' := Result.ok_injective (hdv.symm.trans hden2)
  subst dv
  refine ⟨cout,cdv,?_,?_,poly,?_⟩
  · simpa only [show (1#usize).val=1 from rfl] using
      I2.wrap_add_small platform degree 1#usize (by simp; omega)
  · simpa only [show (1#usize).val=1 from rfl] using
      I2.wrap_add_small platform j 1#usize (by simp; omega)
  · rw [edv,ediff,ei,ej]

#print axioms lagrange_take_step
end I3
