import AspisSecondCoefficientsArithmetic

set_option maxHeartbeats 600000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.verifier.candidate.one_tx
abbrev CoeffCircle := Array aspis_core.field.QM31 4#usize
abbrev CoeffLine := Array aspis_core.field.QM31 6#usize

/-- Actual coefficient body with exact vector updates and the two line values
used by second_fold. Address/canonicality premises describe inputs only. -/
theorem second_coefficients_step (rho : aspis_core.field.QM31)
    (g : aspis_r1_cost_probe.verifier.QueryGeometry)
    (it : core.ops.range.Range Usize)
    (line : alloc.vec.Vec CoeffLine) (circle : alloc.vec.Vec CoeffCircle)
    (powers : alloc.vec.Vec aspis_core.field.QM31) (power : aspis_core.field.QM31)
    (hi : it.start.val < it.end.val) (he : it.end.val ≤ 22)
    (ll : line.val.length = 22) (lc : circle.val.length = 22) (lp : powers.val.length = 22)
    (a : Array aspis_core.field.M31 5#usize)
    (ha : aspis_r1_cost_probe.verifier.QueryGeometry.for_query g it.start = .ok a)
    (ca : ∀ k : Fin 5, CanonM31 (a.val[k.val]'(by simp)))
    (cp : CanonQM31 power) (cr : CanonQM31 rho) :
    ∃ it' l c power',
      coefficients_loop.body rho g it line circle powers power =
        .ok (ControlFlow.cont (it',alloc.vec.Vec.set line it.start l,
          alloc.vec.Vec.set circle it.start c,alloc.vec.Vec.set powers it.start power,power')) ∧
      it'.start.val = it.start.val+1 ∧ it'.end = it.end ∧
      (∀ k : Fin 6, CanonQM31 (l.val[k.val]'(by simp))) ∧
      absQM31 (l.val[0]'(by simp)) = absQM31 power / 4 ∧
      absQM31 (l.val[3]'(by simp)) = absQM31 power / 4 *
        algebraMap M31Exact QM31Exact (absM31 (a.val[4]'(by simp))) ∧
      CanonQM31 power' ∧ absQM31 power' = absQM31 power * absQM31 rho := by
  obtain ⟨it',hx,hs,he'⟩ := Final.range_next_some it hi
  obtain ⟨r,q,q1,m,q2,rz,power',hr,hq,hq1,hm,hq2,hrz,hp,cr',crz,cp',er,erz,ep⟩ :=
    second_coefficients_arithmetic power rho a cp cr ca
  let l : CoeffLine := Array.make 6#usize
    [r,aspis_core.field.QM31.ZERO,aspis_core.field.QM31.ZERO,rz,
      aspis_core.field.QM31.ZERO,aspis_core.field.QM31.ZERO]
  let c : CoeffCircle := Array.make 4#usize [r,q,q1,q2]
  have hli : alloc.vec.Vec.index_usize line it.start = .ok (line.val[it.start.val]'(by omega)) := by
    simp [alloc.vec.Vec.index_usize,ll,show it.start.val < 22 by omega]
  have hci : alloc.vec.Vec.index_usize circle it.start = .ok (circle.val[it.start.val]'(by omega)) := by
    simp [alloc.vec.Vec.index_usize,lc,show it.start.val < 22 by omega]
  have hpi : alloc.vec.Vec.index_usize powers it.start = .ok (powers.val[it.start.val]'(by omega)) := by
    simp [alloc.vec.Vec.index_usize,lp,show it.start.val < 22 by omega]
  refine ⟨it',l,c,power',?_,hs,he',?_,er,erz,cp',ep⟩
  · simp [coefficients_loop.body,hx,ha,Array.index_usize,hr,hq,hq1,hm,hq2,hrz,hp,
      alloc.vec.Vec.index_mut_slice_index,alloc.vec.Vec.index_mut_usize,hli,hci,hpi,l,c]
  · intro k
    rcases k with ⟨k,hk⟩
    interval_cases k <;> simp only [l,Array.make_val,List.getElem_cons_zero,List.getElem_cons_succ]
    all_goals first | exact cr' | exact crz | exact qm31_zero_canon

#print axioms second_coefficients_step
end AspisRefine
