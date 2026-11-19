import AspisPoolHashSboxStep3
import AspisPoolHashInternalProbe3

/-! One-step loop rewrite rules consume named body certificates. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2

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
  funext ⟨iter,node⟩
  exact sbox_bodies_same3 constants node iter

#print axioms loop_cont3
#print axioms loop_done3
#print axioms sbox_bodies_same3
#print axioms sbox_loops_same3
end AspisRefine.PoolHash3
end
