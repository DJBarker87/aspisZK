import I3CopyEndpoints
import I3CopyFoldPolynomial
import I3CopyLinkWeight
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem copy_link_step (platform : I1.PlatformWord64)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) (append : U64) (variant : CopyVariant)
    (patterns : Array aspis_core.field.QM31 14#usize) (before after : CopyNativeState) (state : CopyPolyState)
    (index next : Usize) (hi : index.val<136) (cb : CopyNativeCanonical before)
    (cp : ∀ q ∈ patterns.val, CanonQM31 q)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (high low pattern : Nat → Polynomial QM31Exact) (x : QM31Exact) (eb : CopyNativeReads before state x)
    (ep : ∀ i, (pattern i).eval x=absQM31 patterns[i]!)
    (eh : ∀ i, (high i).eval x=absQM31 selectors.high[i]!) (el : ∀ i, (low i).eval x=absQM31 selectors.low[i]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop.body selectors append variant patterns
      before.1 before.2.1 before.2.2.1 before.2.2.2 index=
      ok (.cont (after.1,after.2.1,after.2.2.1,after.2.2.2,next))) :
    next.val=index.val+1 ∧ CopyNativeCanonical after ∧ CopyNativeReads after
      (copyStepPolynomial high low pattern copyLinks[index.val]! (copyLinkWeight copyLinks[index.val]! append variant) state) x := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop.body at success
  have cond : index<aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1 := by
    change index.val<_
    simpa only [aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1,
      show (136#usize).val=136 from rfl] using hi
  simp only [cond,↓reduceIte,lift,bind_ok] at success
  obtain ⟨link,hlink,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨weight,hweight,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨⟨pv,pw⟩,hprod,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨⟨cv,cw⟩,hcons,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  have shape := I1.array_index_preserves CopyLinkShape copyLinks copy_links_shape index link hlink
  have cweight := copy_link_weight_canonical link append variant weight hweight
  obtain ⟨ca,ea⟩ := copy_endpoints_polynomial before after state link weight patterns selectors shape cweight cb cp ch cl
    high low pattern x eb ep eh el hprod hcons
  refine ⟨?_,ca,?_⟩
  · simpa using I2.wrap_add_small platform index 1#usize (by simp; omega)
  · have elink := I2.index_read copyLinks index link hlink
    rw [←elink,copyLinkWeight,successfulValue_eq _ weight hweight]
    exact ea

#print axioms copy_link_step
end I3
