import I3BoundaryShape
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def boundaryNat (poly : Array aspis_core.field.QM31 28#usize) (l : Fin 4) : Nat :=
  2*(limbWord poly[0]! l.val).val+
    ∑ i ∈ Finset.range 27, (limbWord (poly.val.drop 1)[i]! l.val).val

theorem boundary_raw_readback (poly : Array aspis_core.field.QM31 28#usize) (out : aspis_core.field.QM31)
    (success : aspis_core.state_only_sumcheck.state_only_boundary_sum poly=ok out) :
    CanonQM31 out ∧ ∀ l : Fin 4, absM31 (limbWord out l.val)=(boundaryNat poly l : M31Exact) := by
  unfold aspis_core.state_only_sumcheck.state_only_boundary_sum at success
  obtain ⟨first,hfirst,success⟩ := I1.bind_returns _ _ _ success
  simp only [lift,bind_ok] at success
  obtain ⟨s,hs,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨it,hit,success⟩ := I1.bind_returns _ _ _ success
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at hit
  cases Result.ok_injective hit
  obtain ⟨limbs,hloop,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v0,r0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m0,hm0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v1,r1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m1,hm1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c0,hc0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v2,r2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m2,hm2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v3,r3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m3,hm3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c1,hc1,success⟩ := I1.bind_returns _ _ _ success
  have fst : first=poly[0]! := I2.index_read poly 0#usize first hfirst
  have tail := array_tail_readback poly s hs
  have slen : s.length=27 := by
    change s.val.length=27
    rw [tail,List.length_drop,poly.property]
    rfl
  have safe : ∀ l : Fin 4, 2*(limbWord first l.val).val+boundaryRemaining s 0 l<2^64 := by
    intro l
    have hb := boundaryRemaining_bound s l
    rw [slen] at hb
    have hw := (limbWord first l.val).bv.isLt
    change (limbWord first l.val).val<2^32 at hw
    omega
  have eLimbs := boundary_loop_readback s _ limbs (by
    intro l
    rw [boundary_initial_readback]
    exact safe l) hloop
  have enat : ∀ l : Fin 4, limbs[l.val]!.val=boundaryNat poly l := by
    intro l
    rw [eLimbs l,boundary_initial_readback,fst]
    unfold boundaryNat boundaryRemaining
    simp [slen,tail]
  obtain ⟨cm0,em0⟩ := returned_total (m31_reduce_u64_refines v0) hm0
  obtain ⟨cm1,em1⟩ := returned_total (m31_reduce_u64_refines v1) hm1
  obtain ⟨cm2,em2⟩ := returned_total (m31_reduce_u64_refines v2) hm2
  obtain ⟨cm3,em3⟩ := returned_total (m31_reduce_u64_refines v3) hm3
  simp only [aspis_core.field.CM31.new] at hc0 hc1
  cases Result.ok_injective hc0
  cases Result.ok_injective hc1
  cases Result.ok_injective success
  refine ⟨⟨⟨cm0,cm1⟩,⟨cm2,cm3⟩⟩,?_⟩
  intro l
  have e0 := I2.index_read limbs 0#usize v0 r0
  have e1 := I2.index_read limbs 1#usize v1 r1
  have e2 := I2.index_read limbs 2#usize v2 r2
  have e3 := I2.index_read limbs 3#usize v3 r3
  fin_cases l
  · change absM31 m0=_
    rw [em0,e0]
    exact congrArg (fun n : Nat => (n : M31Exact)) (enat ⟨0,by decide⟩)
  · change absM31 m1=_
    rw [em1,e1]
    exact congrArg (fun n : Nat => (n : M31Exact)) (enat ⟨1,by decide⟩)
  · change absM31 m2=_
    rw [em2,e2]
    exact congrArg (fun n : Nat => (n : M31Exact)) (enat ⟨2,by decide⟩)
  · change absM31 m3=_
    rw [em3,e3]
    exact congrArg (fun n : Nat => (n : M31Exact)) (enat ⟨3,by decide⟩)

#print axioms boundary_raw_readback
end I3
