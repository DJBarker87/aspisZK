import I3LiftM31
import SourceAddress7
import ColumnRead
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem host_lift_m31_23 (m : aspis_core.field.M31) :
    host_semantic.lift_m31 m=ok (nativeLiftM31 m) := by
  simp [host_semantic.lift_m31,aspis_core.field.CM31.from_m31,
    aspis_core.field.QM31.from_cm31,aspis_core.field.CM31.ZERO,aspis_core.field.M31.ZERO,nativeLiftM31]

/-- `lift_column` maps `nativeLiftM31` over the column. -/
theorem lift_column_read23 (v : alloc.vec.Vec aspis_core.field.M31) (hl : v.val.length ≤ 1024)
    (out : alloc.vec.Vec aspis_core.field.QM31)
    (h : host_semantic.lift_column v=ok out) :
    out.val=v.val.map nativeLiftM31 := by
  unfold host_semantic.lift_column at h
  dsimp only at h
  apply I1.loop_return_invariant
    (fun p => host_semantic.lift_column_loop.body v p.1 p.2)
    (fun p => p.2.val ≤ v.val.length ∧ p.1.val=(v.val.take p.2.val).map nativeLiftM31)
    (fun o => o.val=v.val.map nativeLiftM31) ?_
    (alloc.vec.Vec.with_capacity aspis_core.field.QM31 (alloc.vec.Vec.len v),0#usize)
    ⟨by simp,by simp [alloc.vec.Vec.with_capacity]⟩ out h
  rintro ⟨o,j⟩ ⟨hj,hv⟩ res hh
  dsimp only at hj hv
  unfold host_semantic.lift_column_loop.body at hh
  dsimp only at hh
  split at hh
  · rename_i hlt
    have hlt' : j.val<v.val.length := by
      have : j.val<(alloc.vec.Vec.len v).val := hlt
      simpa [alloc.vec.Vec.len] using this
    obtain ⟨m,hm,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨o1,ho1,hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift,bind_ok] at hh
    cases Result.ok_injective hh
    obtain ⟨_,hmv⟩ := I2.vec_index_read v j m hm
    rw [host_lift_m31_23] at hq
    have hq' := Result.ok_injective hq
    have hn := I1.usize_small_succ j (by omega)
    change (j.wrapping_add 1#usize).val ≤ v.val.length ∧ _
    refine ⟨by rw [hn]; omega,?_⟩
    rw [I2.vec_push_eq o o1 q ho1,hv,hn,List.take_succ_eq_append_getElem hlt',List.map_append]
    have hq'' : q=nativeLiftM31 (v.val[j.val]'hlt') := by rw [← hq',hmv,getElem!_pos v.val j.val hlt']
    simp [hq'']
  · rename_i hlt
    cases Result.ok_injective hh
    have : ¬ j.val<v.val.length := by
      intro h'
      apply hlt
      have : j.val<(alloc.vec.Vec.len v).val := by simpa [alloc.vec.Vec.len] using h'
      exact this
    have he : j.val=v.val.length := by omega
    simpa [he] using hv

#print axioms host_lift_m31_23
#print axioms lift_column_read23
end I3
