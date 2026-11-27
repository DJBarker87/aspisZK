import I3RowMaskPoint
import I3LaneCell
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem row_c1_loop (platform : I1.PlatformWord64) (columns : QColumns) (hcols : ColumnShape columns)
    (row : Usize) (hrow : row.val < 1024)
    (out : Array aspis_core.field.QM31 16#usize)
    (h : host_semantic.row_mask_value_loop1 columns row (Array.repeat 16#usize aspis_core.field.QM31.ZERO) 0#usize=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Nat, j < 16 → out[j]! =(columns[j]!).val[row.val]! := by
  unfold host_semantic.row_mask_value_loop1 at h
  apply I1.loop_return_invariant
    (fun s => host_semantic.row_mask_value_loop1.body columns row s.1 s.2)
    (fun s => s.2.val ≤ 16 ∧ (∀ q ∈ s.1.val, CanonQM31 q) ∧
      ∀ j : Nat, j < s.2.val → s.1[j]! =(columns[j]!).val[row.val]!)
    (fun r => (∀ q ∈ r.val, CanonQM31 q) ∧ ∀ j : Nat, j < 16 → r[j]! =(columns[j]!).val[row.val]!)
    ?_ (Array.repeat 16#usize aspis_core.field.QM31.ZERO,0#usize)
    ⟨by change 0 ≤ 16; omega,I1.array_repeat_preserves CanonQM31 _ _ qm31_zero_canon,
      by intro j hj; change j < 0 at hj; omega⟩
    out h
  rintro ⟨p,i⟩ ⟨hi,cp,ep⟩ flow hh
  dsimp only at hi cp ep
  unfold host_semantic.row_mask_value_loop1.body at hh
  by_cases hlt : i < 16#usize
  · have hiv : i.val < 16 := hlt
    simp only [hlt,ite_true,lift,bind_ok] at hh
    obtain ⟨v,hv,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨p1,hp1,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have hnext : (Usize.wrapping_add i 1#usize).val=i.val+1 := by
      simpa only [show (1#usize).val=1 from rfl] using
        I2.wrap_add_small platform i 1#usize (by simp; omega)
    have shape : v.length=1024 ∧ ∀ y ∈ v.val, CanonQM31 y :=
      I1.array_index_preserves _ columns hcols i v hv
    obtain ⟨hb,eq⟩ := I2.vec_index_read v row q hq
    have cq : CanonQM31 q := by
      rw [eq]; exact list_get_preserves CanonQM31 v.val shape.2 row.val hb
    have ev : v=columns[i.val]! := I2.index_read columns i v hv
    refine ⟨by change (Usize.wrapping_add i 1#usize).val ≤ 16; rw [hnext]; omega,
      array_update_predicate CanonQM31 p p1 i q cp cq hp1,?_⟩
    intro j hj
    change p1[j]! =(columns[j]!).val[row.val]!
    change j < (Usize.wrapping_add i 1#usize).val at hj
    rw [hnext] at hj
    by_cases hje : j = i.val
    · subst hje
      rw [I2.update_read_written p p1 i q (by simpa only [Array.length,Array.property,show (16#usize).val=16 from rfl] using hiv) hp1,eq,ev]
    · rw [I2.update_read_frame p p1 i q j (Ne.symm hje) hp1]
      exact ep j (by omega)
  · have hnot : ¬ i.val < 16 := hlt
    simp only [hlt,ite_false] at hh
    cases Result.ok_injective hh
    refine ⟨cp,?_⟩
    intro j hj
    exact ep j (by omega)

theorem row_mask_only_loop (platform : I1.PlatformWord64) (columns : QColumns) (hcols : ColumnShape columns)
    (row : Usize) (hrow : row.val < 1024)
    (out : Array aspis_core.field.QM31 10#usize)
    (h : host_semantic.row_mask_value_loop2 columns row (Array.repeat 10#usize aspis_core.field.QM31.ZERO) 0#usize=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 10 → out[j]! =(columns[16+j]!).val[row.val]! := by
  unfold host_semantic.row_mask_value_loop2 at h
  apply I1.loop_return_invariant
    (fun s => host_semantic.row_mask_value_loop2.body columns row s.1 s.2)
    (fun s => s.2.val ≤ 10 ∧ (∀ q ∈ s.1.val, CanonQM31 q) ∧
      ∀ j, j < s.2.val → s.1[j]! =(columns[16+j]!).val[row.val]!)
    (fun r => (∀ q ∈ r.val, CanonQM31 q) ∧ ∀ j, j < 10 → r[j]! =(columns[16+j]!).val[row.val]!)
    ?_ (Array.repeat 10#usize aspis_core.field.QM31.ZERO,0#usize)
    ⟨by change 0 ≤ 10; omega,I1.array_repeat_preserves CanonQM31 _ _ qm31_zero_canon,
      by intro j hj; change j < 0 at hj; omega⟩
    out h
  rintro ⟨p,i⟩ ⟨hi,cp,ep⟩ flow hh
  dsimp only at hi cp ep
  unfold host_semantic.row_mask_value_loop2.body at hh
  by_cases hlt : i < 10#usize
  · have hiv : i.val < 10 := hlt
    simp only [hlt,ite_true,lift,bind_ok] at hh
    obtain ⟨v,hv,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨p1,hp1,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have hnext : (Usize.wrapping_add i 1#usize).val=i.val+1 := by
      simpa only [show (1#usize).val=1 from rfl] using
        I2.wrap_add_small platform i 1#usize (by simp; omega)
    have hoff : (Usize.wrapping_add 16#usize i).val=16+i.val := by
      simpa only [show (16#usize).val=16 from rfl] using
        I2.wrap_add_small platform 16#usize i (by simp; omega)
    have shape : v.length=1024 ∧ ∀ y ∈ v.val, CanonQM31 y :=
      I1.array_index_preserves _ columns hcols (Usize.wrapping_add 16#usize i) v hv
    obtain ⟨hb,eq⟩ := I2.vec_index_read v row q hq
    have cq : CanonQM31 q := by
      rw [eq]; exact list_get_preserves CanonQM31 v.val shape.2 row.val hb
    have ev : v=columns[16+i.val]! := by
      have := I2.index_read columns (Usize.wrapping_add 16#usize i) v hv
      rwa [hoff] at this
    refine ⟨by change (Usize.wrapping_add i 1#usize).val ≤ 10; rw [hnext]; omega,
      array_update_predicate CanonQM31 p p1 i q cp cq hp1,?_⟩
    intro j hj
    change p1[j]! =(columns[16+j]!).val[row.val]!
    change j < (Usize.wrapping_add i 1#usize).val at hj
    rw [hnext] at hj
    by_cases hje : j = i.val
    · subst hje
      rw [I2.update_read_written p p1 i q (by simpa only [Array.length,Array.property,show (10#usize).val=10 from rfl] using hiv) hp1,eq,ev]
    · rw [I2.update_read_frame p p1 i q j (Ne.symm hje) hp1]
      exact ep j (by omega)
  · have hnot : ¬ i.val < 10 := hlt
    simp only [hlt,ite_false] at hh
    cases Result.ok_injective hh
    refine ⟨cp,?_⟩
    intro j hj
    exact ep j (by omega)

#print axioms row_c1_loop
#print axioms row_mask_only_loop
end I3
