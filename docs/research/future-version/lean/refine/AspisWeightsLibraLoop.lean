import AspisWeightsLibraSide

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisRefine.Relation
noncomputable section

/-- The side-specific suffix retains the emitted array-update order. -/
def weightsLibraUpdate
    (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (q : aspis_core.field.QM31) (side : Usize)
    (w : Array aspis_core.field.wide_exact.WideExact 4#usize) :
    Result (Array aspis_core.field.wide_exact.WideExact 4#usize) := do
  let (low,first2,first3,all,q4,q16) ← weightsLibraSide ap0 ap1 q
  if side = 0#usize then
    let v0 ← aspis_core.field.wide_exact.WideExact.mul low all
    let w1 ← Array.update w 0#usize v0
    let v1 ← aspis_core.field.wide_exact.WideExact.mul low first3
    let v2 ← aspis_core.field.wide_exact.WideExact.mul_qm31 v1 q16
    Array.update w1 1#usize v2
  else
    let old ← Array.index_usize w 1#usize
    let p ← Array.index_usize ap1 1#usize
    let t ← aspis_core.field.wide_exact.WideExact.mul_m31 p weights.QUARTER
    let v ← aspis_core.field.wide_exact.WideExact.mul low t
    let v1 ← aspis_core.field.wide_exact.WideExact.add old v
    let w1 ← Array.update w 1#usize v1
    let v2 ← aspis_core.field.wide_exact.WideExact.mul low all
    let v3 ← aspis_core.field.wide_exact.WideExact.mul_qm31 v2 q4
    let w2 ← Array.update w1 2#usize v3
    let v4 ← aspis_core.field.wide_exact.WideExact.mul low first2
    let q20 ← aspis_core.field.QM31.mul q16 q4
    let v5 ← aspis_core.field.wide_exact.WideExact.mul_qm31 v4 q20
    Array.update w2 3#usize v5

/-- Exact raw-domain body decomposition; no arithmetic behaviour is assumed. -/
theorem weights_libra_body_exact
    (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (extra : Array aspis_core.field.QM31 2#usize)
    (w : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (i : Usize) (hi : i.val < 2) :
    weights.factored_s2_libra_weights_loop.body ap0 ap1 extra
      {start := i, «end» := 2#usize} w = (do
      let w1 ← weightsLibraUpdate ap0 ap1 (arrayAt extra ⟨i.val,hi⟩) i w
      .ok (ControlFlow.cont (β := Array aspis_core.field.wide_exact.WideExact 4#usize)
        (({start := Usize.wrapping_add i 1#usize, «end» := 2#usize} : core.ops.range.Range Usize),w1))) := by
  have hn := small_range_next i 2#usize (by scalar_tac) (by scalar_tac)
  simp only [weights.factored_s2_libra_weights_loop.body,hn,bind_ok,uncurry,
    array_index_at extra i hi]
  by_cases h : i = 0#usize <;> simp [h,arrayAt,weightsLibraUpdate,weightsLibraSide,weightsPermWide,weights.PERM,
    Array.index_usize,bind_lift,Std.bind_assoc]

#print axioms weights_libra_body_exact
end
end AspisRefine
