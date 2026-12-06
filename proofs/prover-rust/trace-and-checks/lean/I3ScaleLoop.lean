import I3ScaledSuffix
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem scale_loop_readback (original : Slice aspis_core.field.QM31)
    (factor : aspis_core.field.QM31) (cf : CanonQM31 factor)
    (co : ∀ q ∈ original.val, CanonQM31 q)
    (p : Nat → Polynomial QM31Exact) (pf : Polynomial QM31Exact) (x : QM31Exact)
    (ef : absQM31 factor=pf.eval x)
    (ep : ∀ j, j < original.val.length → (p j).eval x=absQM31 original.val[j]!)
    (iter out : core.slice.iter.IterMut aspis_core.field.QM31)
    (back outback : core.slice.iter.IterMut aspis_core.field.QM31 → core.slice.iter.IterMut aspis_core.field.QM31)
    (hs : iter.slice=original) (hi : iter.i ≤ original.val.length)
    (hb : ∀ im, ScaledSuffix original p pf x iter.i im.slice → ScaledSuffix original p pf x 0 (back im).slice)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop3 iter back factor=ok (out,outback)) :
    ScaledSuffix original p pf x 0 (outback out).slice := by
  apply I1.loop_return_invariant
    (fun state => aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop3.body factor state.1 state.2)
    (fun state => state.1.slice=original ∧ state.1.i ≤ original.val.length ∧
      ∀ im, ScaledSuffix original p pf x state.1.i im.slice → ScaledSuffix original p pf x 0 (state.2 im).slice)
    (fun result => ScaledSuffix original p pf x 0 (result.2 result.1).slice)
    ?_ (iter,back) ⟨hs,hi,hb⟩ (out,outback) success
  rintro ⟨current,restore⟩ ⟨hs,hi,hb⟩ flow hh
  dsimp only at hs hi hb
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop3.body at hh
  by_cases hit : current.i < current.slice.val.length
  · have hnext : current.i < current.slice.len := by simpa [Slice.len] using hit
    have bound : current.i < original.val.length := by simpa only [hs] using hit
    simp only [core.slice.iter.IteratorIterMut.next,hnext,↓reduceDIte,lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry] at hh
    obtain ⟨value,hvalue,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have eq : current.slice.val[current.i]=original.val[current.i]! := by
      simp only [hs,List.getElem!_of_getElem? (List.getElem?_eq_getElem bound)]
    have cq : CanonQM31 current.slice.val[current.i] := by
      rw [eq]
      rw [List.getElem!_of_getElem? (List.getElem?_eq_getElem bound)]
      exact co _ (List.getElem_mem bound)
    obtain ⟨cv,ev⟩ := qm31_mul_polynomial factor current.slice.val[current.i] value cf cq pf (p current.i) x ef
      (by rw [eq]; exact (ep current.i bound).symm) hvalue
    exact ⟨hs,by change current.i+1 ≤ original.val.length; omega,fun im he => hb _ (scaled_suffix_step original p pf x im.slice current.i value bound he cv ev)⟩
  · have hnext : ¬current.i < current.slice.len := by simpa [Slice.len] using hit
    simp only [core.slice.iter.IteratorIterMut.next,hnext,↓reduceDIte,lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry] at hh
    cases Result.ok_injective hh
    apply hb current
    refine ⟨by rw [hs],?_⟩
    intro j hj hbound
    have ib : current.i ≥ original.val.length := by simpa only [hs] using Nat.le_of_not_gt hit
    omega

#print axioms scale_loop_readback
end I3
