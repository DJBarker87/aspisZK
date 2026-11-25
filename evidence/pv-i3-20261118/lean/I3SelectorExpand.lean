import I3SelectorOuterLoop
import I3SelectorTreeLine
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem selector_expand_readback (platform : I1.PlatformWord64)
    (N : Usize) (coordinates : Slice aspis_core.field.QM31) (out : Array aspis_core.field.QM31 N)
    (hN : N.val≤1024) (hsize : 2^coordinates.val.length≤N.val)
    (hc : ∀ q ∈ coordinates.val, CanonQM31 q)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand N coordinates=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j<2^coordinates.val.length →
      absQM31 out[j]! =selectorTree (fun k => absQM31 coordinates.val[k]!) coordinates.val.length j := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand at success
  obtain ⟨initial,hinitial,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨iter,hiter,success⟩ := I1.bind_returns _ _ _ success
  have eiter : iter={slice:=coordinates,i:=0} := by
    simpa only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using (Result.ok_injective hiter).symm
  rw [eiter] at success
  have positive : 0 < N.val := by have hp : 0 < 2^coordinates.val.length := pow_pos (by decide) _; omega
  obtain ⟨ci,ei⟩ := selector_initial initial positive hinitial
  exact selector_outer_loop platform coordinates initial out hN hsize hc ci ei success

#print axioms selector_expand_readback
end I3
