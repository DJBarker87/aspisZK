import AspisPoolHashSboxStep3
import AspisPoolHashInternalProbe3

/-! One-step loop rewrite rules consume named body certificates. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2

theorem index_bound3 (n : Nat) (bound : n ≤ 20) : n ≤ UScalar.cMax .Usize := by
  have size := (20#usize).hrBounds
  scalar_tac

def index3 (n : Nat) (bound : n ≤ 20) : Usize := Usize.ofNat n (index_bound3 n bound)

@[simp] theorem index_val3 (n : Nat) (bound : n ≤ 20) : (index3 n bound).val = n := by
  simp only [index3,UScalar.ofNatCore_val_eq]

theorem loop_cont3 {α β : Type} (body : α → Result (ControlFlow α β)) (x next : α)
    (step : body x = .ok (.cont next)) : loop body x = loop body next := by
  rw [loop.eq_1]
  simp only [step,bind_ok,bind_tc_eq]

theorem loop_done3 {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (out : β)
    (step : body x = .ok (.done out)) : loop body x = .ok out := by
  rw [loop.eq_1]
  simp only [step,bind_ok,bind_tc_eq]

theorem sbox_bodies_same3 (constants state : Array U32 16#usize) (it : core.ops.range.Range Usize) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0.body constants it state =
      aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body constants it state := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0.body
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body
  rfl

theorem sbox_loops_same3 (constants state : Array U32 16#usize) (it : core.ops.range.Range Usize) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0 it state constants =
      aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 it state constants := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
  congr 1

theorem sbox_continue3 (constants state next : Array U32 16#usize)
    (it it' : core.ops.range.Range Usize)
    (step : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body constants it state = .ok (.cont (it',next))) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 it state constants =
      aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 it' next constants := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
  apply loop_cont3
  simpa only [uncurry_apply_pair] using step

theorem sbox_finished3 (constants state : Array U32 16#usize) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
      ⟨(Usize.ofNat 16 width16_bound3),(Usize.ofNat 16 width16_bound3)⟩ state constants = .ok state := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
  apply loop_done3
  simp only [uncurry_apply_pair]
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body
  rw [range_none3 _ (by scalar_tac)]
  simp only [bind_ok,uncurry_apply_pair]

#print axioms index_bound3
#print axioms index_val3
#print axioms sbox_continue3
#print axioms sbox_finished3
#print axioms loop_cont3
#print axioms loop_done3
#print axioms sbox_bodies_same3
#print axioms sbox_loops_same3
end AspisRefine.PoolHash3
end
