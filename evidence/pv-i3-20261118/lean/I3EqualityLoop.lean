import I3EqualityCell
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ControlFlow ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def equalityPrefix (left right : Array aspis_core.field.QM31 10#usize) (n : Nat) : QM31Exact :=
  ∏ i ∈ Finset.range n, equalityCell (absQM31 left[i]!) (absQM31 right[i]!)

theorem equality_loop_readback (platform : I1.PlatformWord64)
    (left right : Array aspis_core.field.QM31 10#usize) (initial out : aspis_core.field.QM31)
    (hl : ∀ y ∈ left.val, CanonQM31 y) (hr : ∀ y ∈ right.val, CanonQM31 y)
    (ci : CanonQM31 initial) (ei : absQM31 initial=equalityPrefix left right 1)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop left right initial 1#usize=ok out) :
    CanonQM31 out ∧ absQM31 out=equalityPrefix left right 10 := by
  have len : Slice.len (Array.to_slice left)=10#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len_val,Array.to_slice,Slice.from_val,Slice.length,left.property]
  apply I1.loop_return_invariant
    (fun s => aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop.body left right s.1 s.2)
    (fun s => s.2.val≤10 ∧ CanonQM31 s.1 ∧ absQM31 s.1=equalityPrefix left right s.2.val)
    (fun v => CanonQM31 v ∧ absQM31 v=equalityPrefix left right 10) ?_
    (initial,1#usize) (by exact ⟨by simp,ci,ei⟩) out success
  rintro ⟨v,k⟩ ⟨hk,cv,ev⟩ cf hh
  dsimp only at hk cv ev
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop.body at hh
  simp only [lift,bind_ok,len] at hh
  split at hh
  · rename_i hlt
    have hkv : k.val<10 := hlt
    obtain ⟨a,ha,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b,hb,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨factor,hfactor,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v1,hv1,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    dsimp only
    have ca := I1.array_index_preserves CanonQM31 left hl k a ha
    have cb := I1.array_index_preserves CanonQM31 right hr k b hb
    obtain ⟨cfactor,efactor⟩ := returned_total (equality_cell_refines a b ca cb) hfactor
    obtain ⟨cv1,ev1⟩ := returned_total (qm31_mul_refines v factor cv cfactor) hv1
    have knext : (Usize.wrapping_add k 1#usize).val=k.val+1 := by
      simpa only [show (1#usize).val=1 from rfl] using I2.wrap_add_small platform k 1#usize (by simp; omega)
    refine ⟨by rw [knext]; omega,cv1,?_⟩
    rw [ev1,efactor,ev,I2.index_read left k a ha,I2.index_read right k b hb,knext]
    exact (Finset.prod_range_succ _ k.val).symm
  · rename_i hnot
    cases Result.ok_injective hh
    dsimp only
    have hn : ¬k.val<10 := hnot
    have ke : k.val=10 := by omega
    exact ⟨cv,by simpa only [ke] using ev⟩

#print axioms equality_loop_readback
end I3
