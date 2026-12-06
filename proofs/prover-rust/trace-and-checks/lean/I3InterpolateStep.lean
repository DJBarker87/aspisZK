import I3QPolynomial
import I3BasisInitial
import ClientM31InverseRefine
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def interpolationTerm (i : Nat) (v : QM31Exact) : Polynomial QM31Exact :=
  C (v*baseToQ ((denomStage i 28)⁻¹)) * (rootStage i 28).map baseToQ

theorem interpolate_step (platform : I1.PlatformWord64)
    (values old out : Array aspis_core.field.QM31 28#usize) (i next : Usize)
    (hi : i.val<28) (hv : ∀ x ∈ values.val, CanonQM31 x)
    (ho : ∀ x ∈ old.val, CanonQM31 x)
    (success : host_sumcheck.interpolate_loop.body values old i = ok (.cont (out,next))) :
    (∀ x ∈ out.val, CanonQM31 x) ∧ next.val=i.val+1 ∧
    qpoly out=qpoly old+interpolationTerm i.val (absQM31 values[i.val]!) := by
  unfold host_sumcheck.interpolate_loop.body at success
  have hlt : i<28#usize := hi
  simp only [hlt,↓reduceIte] at success
  obtain ⟨initial,hinit,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨⟨den,basis⟩,hbasis,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨invd,hinvd,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨scale,hscale,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨acc,hacc,success⟩ := I1.bind_returns _ _ _ success
  simp only [lift,bind_ok] at success
  cases Result.ok_injective success
  obtain ⟨cb,cd,pb,pd,nd⟩ := lagrange_basis_refines platform i initial basis den hi hinit hbasis
  obtain ⟨di,hdi,cdi,edi⟩ := m31_inv_refines den cd nd
  have hedi : di=invd := Result.ok_injective (hdi.symm.trans hinvd)
  subst di
  have cq := I1.array_index_preserves CanonQM31 values hv _ q hq
  obtain ⟨s,hs,cs,es⟩ := qm31_scalar q invd cq cdi
  have hes : s=scale := Result.ok_injective (hs.symm.trans hscale)
  subst s
  obtain ⟨co,po⟩ := accumulate_polynomial platform basis scale old out cb cs ho hacc
  refine ⟨co,?_,?_⟩
  · simpa only [show (1#usize).val=1 from rfl] using
      I2.wrap_add_small platform i 1#usize (by simp; omega)
  · rw [po,es,edi,pd,pb,I2.index_read values i q hq]
    rfl

#print axioms interpolate_step
end I3
