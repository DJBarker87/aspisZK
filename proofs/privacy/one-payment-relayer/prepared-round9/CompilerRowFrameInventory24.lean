import CompilerRowFrameFree24
import RegistryWords10
import TupleAttach7
import I3BoundedRange
import ForestRelFreeS7Core
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- A cell is mask-eligible when the emitted `pool_v1_pair_forest_relation_free_mask_cell_v1` returns true on it
(arguments as Usize). -/
def Elig24 (i r : Nat) : Prop :=
  ∃ ru cu : Usize, ru.val = r ∧ cu.val = i ∧
    aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cell_v1 ru cu = ok true

def AllElig24 (cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell) : Prop :=
  ∀ cell ∈ cells.val, Elig24 cell.column.val cell.row.val

open aspis_statement.pool_v1.pair_forest_hiding in
theorem inventory_inner_body24 (platform : I1.PlatformWord64) (column : Usize) (hcol : column.val < 16)
    (iter : core.ops.range.Range Usize) (cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell)
    (he : iter.end.val = 1024) (hs : iter.start.val ≤ 1024) (hall : AllElig24 cells) :
    I1.Returns (fun r => match r with
      | .cont p => p.1.end.val = 1024 ∧ p.1.start.val ≤ 1024 ∧ AllElig24 p.2
      | .done v => AllElig24 v)
      (pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body column iter cells) := by
  intro r hr
  unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body at hr
  obtain ⟨⟨o, iter1⟩, hnext, hr⟩ := I1.bind_returns _ _ _ hr
  cases o with
  | none =>
    cases Result.ok_injective hr
    exact hall
  | some row =>
    obtain ⟨hk, hs1, he1, hlt⟩ := I3.bounded_next_some 1024 (by omega) iter iter1 row he hs hnext
    obtain ⟨b, hb, hr⟩ := I1.bind_returns _ _ _ hr
    have hrow : row.val < 1024 := by rw [hk]; exact hlt
    have base : iter1.end.val = 1024 ∧ iter1.start.val ≤ 1024 := by
      rw [he1]; exact ⟨he, by omega⟩
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hr
      cases Result.ok_injective hr
      exact ⟨base.1, base.2, hall⟩
    | true =>
      simp only [ite_true, lift, bind_ok] at hr
      obtain ⟨cells1, hp, hr⟩ := I1.bind_returns _ _ _ hr
      cases Result.ok_injective hr
      refine ⟨base.1, base.2, ?_⟩
      refine I1.vec_push_preserves _ cells cells1 _ hall ?_ hp
      refine ⟨row, column, ?_, ?_, hb⟩
      · have := cast_small7 platform row hrow
        rcases platform with hbits | hbits <;>
          simp only [UScalar.cast_val_eq, UScalarTy.numBits, UScalarTy.Usize_numBits_eq, hbits] at * <;>
          omega
      · rcases platform with hbits | hbits <;>
          simp only [UScalar.cast_val_eq, UScalarTy.numBits, UScalarTy.Usize_numBits_eq, hbits] at * <;>
          omega

open aspis_statement.pool_v1.pair_forest_hiding in
theorem inventory_inner24 (platform : I1.PlatformWord64) (column : Usize) (hcol : column.val < 16)
    (iter : core.ops.range.Range Usize) (cells out : alloc.vec.Vec aspis_statement.trace_v4.TraceCell)
    (he : iter.end.val = 1024) (hs : iter.start.val ≤ 1024) (hall : AllElig24 cells)
    (h : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0 iter cells column = ok out) :
    AllElig24 out := by
  unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0 at h
  exact I1.loop_return_invariant (fun s => pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body column s.1 s.2)
    (fun s => s.1.end.val = 1024 ∧ s.1.start.val ≤ 1024 ∧ AllElig24 s.2) (fun v => AllElig24 v)
    (by
      rintro ⟨it, cs⟩ ⟨a, b, c⟩ r hr
      have key := inventory_inner_body24 platform column hcol it cs a b c r hr
      cases r <;> exact key)
    (iter, cells) ⟨he, hs, hall⟩ out h

open aspis_statement.pool_v1.pair_forest_hiding in
theorem inventory_outer_body24 (platform : I1.PlatformWord64)
    (iter : core.ops.range.Range Usize) (cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell)
    (he : iter.end.val = 16) (hs : iter.start.val ≤ 16) (hall : AllElig24 cells) :
    I1.Returns (fun r => match r with
      | .cont p => p.1.end.val = 16 ∧ p.1.start.val ≤ 16 ∧ AllElig24 p.2
      | .done v => AllElig24 v)
      (pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body iter cells) := by
  intro r hr
  unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body at hr
  obtain ⟨⟨o, iter1⟩, hnext, hr⟩ := I1.bind_returns _ _ _ hr
  cases o with
  | none =>
    cases Result.ok_injective hr
    exact hall
  | some column =>
    obtain ⟨hk, hs1, he1, hlt⟩ := I3.bounded_next_some 16 (by omega) iter iter1 column he hs hnext
    obtain ⟨z, hz, hr⟩ := I1.bind_returns _ _ _ hr
    obtain ⟨z', hz', vz'⟩ := pair_trace_rows23 platform
    rw [hz'] at hz
    have hzz := Result.ok_injective hz
    subst hzz
    obtain ⟨cells1, hc, hr⟩ := I1.bind_returns _ _ _ hr
    cases Result.ok_injective hr
    refine ⟨by rw [he1]; exact he, by show iter1.start.val ≤ 16; omega, ?_⟩
    exact inventory_inner24 platform column (by rw [hk]; omega) _ cells cells1 (by simpa using vz') (by simp)
      hall hc

open aspis_statement.pool_v1.pair_forest_hiding in
theorem inventory_outer24 (platform : I1.PlatformWord64)
    (iter : core.ops.range.Range Usize) (cells out : alloc.vec.Vec aspis_statement.trace_v4.TraceCell)
    (he : iter.end.val = 16) (hs : iter.start.val ≤ 16) (hall : AllElig24 cells)
    (h : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0 iter cells = ok out) : AllElig24 out := by
  unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0 at h
  exact I1.loop_return_invariant (fun s => pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body s.1 s.2)
    (fun s => s.1.end.val = 16 ∧ s.1.start.val ≤ 16 ∧ AllElig24 s.2) (fun v => AllElig24 v)
    (by
      rintro ⟨it, cs⟩ ⟨a, b, c⟩ r hr
      have key := inventory_outer_body24 platform it cs a b c r hr
      cases r <;> exact key)
    (iter, cells) ⟨he, hs, hall⟩ out h

open aspis_statement.pool_v1.pair_forest_hiding in
/-- Every cell of the emitted relation-free inventory is mask-eligible. -/
theorem inventory_elig24 (platform : I1.PlatformWord64) (cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell)
    (h : pool_v1_pair_forest_relation_free_mask_cells_v1 = ok (.Ok cells)) : AllElig24 cells := by
  unfold pool_v1_pair_forest_relation_free_mask_cells_v1 at h
  obtain ⟨schedule, hs, h⟩ := I1.bind_returns _ _ _ h
  cases schedule <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h
  case Err e => simp at h
  case Ok schedule =>
    obtain ⟨cs, hc, h⟩ := I1.bind_returns _ _ _ h
    cases Result.ok_injective h
    refine inventory_outer24 platform _ _ _ ?_ ?_ ?_ hc
    · simp [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_COLUMNS]
    · simp
    · intro c hc; simp [alloc.vec.Vec.new] at hc

#print axioms inventory_elig24
end I2
