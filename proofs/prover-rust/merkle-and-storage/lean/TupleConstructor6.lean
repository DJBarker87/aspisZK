import NativeRegistry6
import TweakCancel6
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_trace
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem small_range_some (iter : core.ops.range.Range Usize) iter1 k
    (he : iter.end.val = 8) (hs : iter.start.val ≤ 8)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (some k,iter1)) :
    k = iter.start ∧ iter1.start.val = iter.start.val+1 ∧ iter1.end = iter.end ∧ iter.start.val < 8 := by
  have hmax : iter.start.val < UScalar.max .Usize := by
    simp only [UScalar.max,UScalarTy.Usize_numBits_eq]
    have hp := Nat.pow_le_pow_right (n := 2) (by omega) System.Platform.le_numBits
    omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep,core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt,hmax,he] at h
  split at h
  · rename_i hl
    cases Result.ok_injective h
    exact ⟨rfl,by simp,rfl,hl⟩
  · simp at h

theorem small_range_none (iter : core.ops.range.Range Usize) iter1
    (he : iter.end.val = 8) (hs : iter.start.val ≤ 8)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (none,iter1)) :
    iter.start.val = 8 := by
  have hmax : iter.start.val < UScalar.max .Usize := by
    simp only [UScalar.max,UScalarTy.Usize_numBits_eq]
    have hp := Nat.pow_le_pow_right (n := 2) (by omega) System.Platform.le_numBits
    omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep,core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt,hmax,he] at h
  split at h <;> simp_all
  all_goals omega

def pathTupleLimb (row start : Usize) (tweak : Bool) (bank : PoolV1PairTraceBankV1)
    (lane : Usize) : PoolV1PairTupleLimbV1 :=
  .Cell {bank := bank, cell := {row := UScalar.cast .U16 row, column := UScalar.cast .U8 (Usize.wrapping_add start lane)}}
    (if tweak ∧ lane.val = 7 then 1051521018#u32 else aspis_core.field.M31.ZERO)

theorem tuple_constructor_step (platform : I1.PlatformWord64) row start tweak bank iter limbs
    iter1 iterOut lane out
    (hl : lane.val < 8)
    (hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (some lane,iter1))
    (h : aspis_statement.pool_v1.pair_forest_trace.tuple_cells_loop.body row start 8#usize tweak bank iter limbs = ok (ControlFlow.cont (iterOut,out))) :
    iterOut = iter1 ∧ out[lane.val]! = pathTupleLimb row start tweak bank lane ∧
      ∀ j, lane.val ≠ j → out[j]! = limbs[j]! := by
  unfold aspis_statement.pool_v1.pair_forest_trace.tuple_cells_loop.body at h
  rw [hn] at h
  simp only [bind_ok,lift] at h
  have succ := wrap_add_small platform lane 1#usize (by simp; omega)
  have last : (Usize.wrapping_add lane 1#usize = 8#usize) ↔ lane.val = 7 := by
    constructor
    · intro he; have ev := congrArg UScalar.val he; rw [succ] at ev; change lane.val+1=8 at ev; omega
    · intro he; apply UScalar.eq_of_val_eq; rw [succ]; change lane.val+1=8; omega
  have hoff : (do
      if tweak then do
        let m ← if Usize.wrapping_add lane 1#usize = 8#usize then
          aspis_core.field.M31.sub aspis_core.field.M31.ZERO
            aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
          else ok aspis_core.field.M31.ZERO
        ok (iter1,m)
      else ok (iter1,aspis_core.field.M31.ZERO)) =
      ok (iter1,if tweak ∧ lane.val=7 then 1051521018#u32 else aspis_core.field.M31.ZERO) := by
    cases tweak <;> by_cases he : lane.val=7 <;> simp [last,he,negative_tweak,bind_ok]
  change (do
    let (iter2,offset) ← (if tweak then do
      let m ← if Usize.wrapping_add lane 1#usize = 8#usize then
        aspis_core.field.M31.sub aspis_core.field.M31.ZERO
          aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
        else ok aspis_core.field.M31.ZERO
      ok (iter1,m)
      else ok (iter1,aspis_core.field.M31.ZERO))
    let a ← Array.update limbs lane
      (.Cell {bank := bank,cell := {row := UScalar.cast .U16 row, column := UScalar.cast .U8 (Usize.wrapping_add start lane)}} offset)
    ok (ControlFlow.cont (iter2,a))) = ok (ControlFlow.cont (iterOut,out)) at h
  rw [hoff] at h
  simp only [bind_ok,lift] at h
  obtain ⟨out',hu,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  exact ⟨rfl,update_read_written _ _ lane _ (by simpa [Array.length] using (show lane.val<16 by omega)) hu,
    fun j hj => update_read_frame _ _ lane _ j hj hu⟩

#print axioms tuple_constructor_step
end I2
