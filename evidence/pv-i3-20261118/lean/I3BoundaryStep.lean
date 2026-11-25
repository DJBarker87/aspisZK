import I3BoundaryWords
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ControlFlow ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem boundary_body_some (iter iter1 : core.slice.iter.Iter aspis_core.field.QM31)
    (coefficient : aspis_core.field.QM31) (limbs out : Array U64 4#usize)
    (hn : core.slice.iter.IteratorSliceIter.next iter=ok (some coefficient,iter1))
    (safe : ∀ l : Fin 4, limbs[l.val]!.val+(limbWord coefficient l.val).val<2^64)
    (success : aspis_core.state_only_sumcheck.state_only_boundary_sum_loop.body iter limbs=ok (.cont (iter1,out))) :
    ∀ l : Fin 4, out[l.val]!.val=limbs[l.val]!.val+(limbWord coefficient l.val).val := by
  unfold aspis_core.state_only_sumcheck.state_only_boundary_sum_loop.body at success
  simp only [hn,bind_ok,lift] at success
  obtain ⟨v0,r0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b1,u0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v1,r1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b2,u1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v2,r2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b3,u2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v3,r3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b4,u3,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  have e0 := I2.index_read limbs 0#usize v0 r0
  have s0 := boundary_limb_update limbs b1 0#usize v0 coefficient.c0.a r0 u0 (by decide)
    (by rw [e0]; exact safe ⟨0,by decide⟩)
  have f1 : b1[1]!.val=limbs[1]!.val := by simpa using s0 ⟨1,by decide⟩
  have e1 := I2.index_read b1 1#usize v1 r1
  have s1 := boundary_limb_update b1 b2 1#usize v1 coefficient.c0.b r1 u1 (by decide)
    (by rw [e1]; simpa only [show (1#usize).val=1 from rfl,f1,limbWord] using safe ⟨1,by decide⟩)
  have f2 : b2[2]!.val=limbs[2]!.val := by
    have h1 := s1 ⟨2,by decide⟩
    have h0 := s0 ⟨2,by decide⟩
    simpa using h1.trans (by simpa using h0)
  have e2 := I2.index_read b2 2#usize v2 r2
  have s2 := boundary_limb_update b2 b3 2#usize v2 coefficient.c1.a r2 u2 (by decide)
    (by rw [e2]; simpa only [show (2#usize).val=2 from rfl,f2,limbWord] using safe ⟨2,by decide⟩)
  have f3 : b3[3]!.val=limbs[3]!.val := by
    calc
      _ = b2[3]!.val := by simpa using s2 ⟨3,by decide⟩
      _ = b1[3]!.val := by simpa using s1 ⟨3,by decide⟩
      _ = limbs[3]!.val := by simpa using s0 ⟨3,by decide⟩
  have e3 := I2.index_read b3 3#usize v3 r3
  have s3 := boundary_limb_update b3 out 3#usize v3 coefficient.c1.b r3 u3 (by decide)
    (by rw [e3]; simpa only [show (3#usize).val=3 from rfl,f3,limbWord] using safe ⟨3,by decide⟩)
  intro l
  rw [s3 l,s2 l,s1 l,s0 l]
  fin_cases l <;> simp [limbWord]

#print axioms boundary_body_some
end I3
