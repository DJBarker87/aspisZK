import I3ActivePolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem active_selector_step (platform : I1.PlatformWord64)
    (selectors selectors' : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (sum out : aspis_core.field.QM31) (block next : Usize) (hb : block.val<64)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q) (cs : CanonQM31 sum)
    (high low : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ i, (high i).eval x=absQM31 selectors.high[i]!)
    (el : ∀ i, (low i).eval x=absQM31 selectors.low[i]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop.body selectors sum block=
      ok (.cont (selectors',out,next))) :
    selectors'=selectors ∧ next.val=block.val+1 ∧ CanonQM31 out ∧
      absQM31 out=absQM31 sum+(activeCellPolynomial high low block.val).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop.body at success
  have cond : block<64#usize := hb
  simp only [cond,↓reduceIte,lift,bind_ok] at success
  obtain ⟨mask,hmask,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨⟨sel,out1⟩,hbranch,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  have emask : mask=activeRowMasks[block.val]! := I2.index_read _ _ mask hmask
  have hn : (Usize.wrapping_add block 1#usize).val=block.val+1 := by
    simpa using I2.wrap_add_small platform block 1#usize (by simp; omega)
  split at hbranch
  · rename_i hm
    obtain ⟨q,hq,hbranch⟩ := I1.bind_returns _ _ _ hbranch
    obtain ⟨s,hs,hbranch⟩ := I1.bind_returns _ _ _ hbranch
    obtain ⟨prod,hprod,hbranch⟩ := I1.bind_returns _ _ _ hbranch
    obtain ⟨added,hadded,hbranch⟩ := I1.bind_returns _ _ _ hbranch
    cases Result.ok_injective hbranch
    have cq := I1.array_index_preserves CanonQM31 selectors.high ch block q hq
    obtain ⟨csm,esm⟩ := selector_mask_sum_polynomial selectors.low mask s cl low x el hs
    obtain ⟨cp,ep⟩ := returned_total (qm31_mul_refines q s cq csm) hprod
    obtain ⟨co,eo⟩ := returned_total (qm31_add_refines sum prod cs cp) hadded
    refine ⟨rfl,hn,co,?_⟩
    rw [eo,ep,esm,I2.index_read selectors.high block q hq]
    unfold activeCellPolynomial
    have hcond : (activeRowMasks[block.val]! != 0#u16)=true := by simpa only [emask] using hm
    simp only [hcond,↓reduceIte,Polynomial.eval_mul,eh,emask]
  · rename_i hm
    cases Result.ok_injective hbranch
    refine ⟨rfl,hn,cs,?_⟩
    unfold activeCellPolynomial
    have hcond : ¬(activeRowMasks[block.val]! != 0#u16)=true := by simpa only [emask] using hm
    simp only [hcond,Bool.false_eq_true,↓reduceIte,Polynomial.eval_zero,add_zero]

#print axioms active_selector_step
end I3
