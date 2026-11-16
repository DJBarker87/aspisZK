import AspisFirstCoefficientsArithmetic

set_option maxHeartbeats 600000

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

noncomputable def firstCircle (p : QM31Exact) (ix iy : M31Exact) (k : Fin 4) : QM31Exact :=
  p / 4 * match k.val with
    | 0 => 1 | 1 => firstBase iy | 2 => firstBase ix | _ => firstBase (ix*iy)

/-- Internal loop step. Geometry canonicality and vector bounds are the
constructor invariants, discharged by the range join, not coefficient facts. -/
theorem first_coefficients_step (rho power : aspis_core.field.QM31)
    (g : aspis_r1_cost_probe.verifier.QueryGeometry) (i e : Usize)
    (line : alloc.vec.Vec (Array aspis_core.field.QM31 6#usize))
    (circle : alloc.vec.Vec (Array aspis_core.field.QM31 4#usize))
    (powers : alloc.vec.Vec aspis_core.field.QM31)
    (cr : CanonQM31 rho) (cp : CanonQM31 power) (hi : i.val < e.val)
    (hs : g.start.val ≤ i.val) (hg : i.val-g.start.val < g.inverses.val.length)
    (cl : i.val < line.val.length) (cc : i.val < circle.val.length)
    (ct : i.val < powers.val.length)
    (cg : ∀ k : Fin 5, CanonM31
      ((g.inverses.val[i.val-g.start.val]'hg).val[k.val]'(by simp))) :
    ∃ (row : Array aspis_core.field.QM31 4#usize)
      (lr : Array aspis_core.field.QM31 6#usize) (next : aspis_core.field.QM31) (t : Usize),
      t.val = i.val+1 ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients_loop.body rho g
        ⟨i,e⟩ line circle powers power = Result.ok (.cont
          (⟨t,e⟩,alloc.vec.Vec.set line i lr,alloc.vec.Vec.set circle i row,
            alloc.vec.Vec.set powers i power,next)) ∧
      CanonQM31 next ∧ absQM31 next = absQM31 power * absQM31 rho ∧
      (∀ k : Fin 4, CanonQM31 (row.val[k.val]'(by simp)) ∧
        absQM31 (row.val[k.val]'(by simp)) = firstCircle (absQM31 power)
          (absM31 ((g.inverses.val[i.val-g.start.val]'hg).val[0]'(by simp)))
          (absM31 ((g.inverses.val[i.val-g.start.val]'hg).val[1]'(by simp))) k) := by
  let a := g.inverses.val[i.val-g.start.val]'hg
  let ix := a.val[0]'(by simp [a])
  let iy := a.val[1]'(by simp [a])
  let lz := a.val[4]'(by simp [a])
  obtain ⟨r,q,q1,m,q2,rz,next,hr,hq,hq1,hm,hq2,hrz,hn,
    ccr,ccq,ccq1,ccq2,ccrz,cn,er,eq,eq1,eq2,erz,en⟩ :=
    first_coefficients_arithmetic rho power ix iy lz cr cp (cg ⟨0,by decide⟩)
      (cg ⟨1,by decide⟩) (cg ⟨4,by decide⟩)
  obtain ⟨t,et,ht⟩ := usize_range_next_lt i e hi
  let row := Array.make 4#usize [r,q,q1,q2]
  let lr := Array.make 6#usize [r,aspis_core.field.QM31.ZERO,aspis_core.field.QM31.ZERO,
    rz,aspis_core.field.QM31.ZERO,aspis_core.field.QM31.ZERO]
  refine ⟨row,lr,next,t,et,?_,cn,en,?_⟩
  · have hga : aspis_r1_cost_probe.verifier.QueryGeometry.for_query g i = Result.ok a := by
      rw [query_geometry_for_query_cases]
      simp [hs,hg,a]
    have ar (j : Usize) (hj : j.val < 5) : Array.index_usize a j =
        Result.ok (a.val[j.val]'(by simp; omega)) := by simp [Array.index_usize,hj]
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients_loop.body
    simp! only [ht,bind_ok,hga]
    simp! only [ar 0#usize (by decide),ar 1#usize (by decide),ar 2#usize (by decide),
      ar 3#usize (by decide),ar 4#usize (by decide),bind_ok]
    dsimp only [ix,iy,lz] at hq hq1 hm hrz
    simp! only [hr,hq,hq1,hm,hq2,hrz,hn,bind_ok,
      alloc.vec.Vec.index_mut_slice_index,alloc.vec.Vec.index_mut_usize]
    simp [alloc.vec.Vec.index_usize,cl,cc,ct,row,lr]
    simp only [hq,hq1,hm,hq2,hrz,bind_ok]
  · intro k
    rcases k with ⟨k,hk⟩
    interval_cases k
    · simpa [row,firstCircle] using And.intro ccr er
    · simpa [row,firstCircle,ix,iy,a] using And.intro ccq eq
    · simpa [row,firstCircle,ix,iy,a] using And.intro ccq1 eq1
    · simpa [row,firstCircle,ix,iy,a] using And.intro ccq2 eq2

#print axioms first_coefficients_step
end AspisRefine
