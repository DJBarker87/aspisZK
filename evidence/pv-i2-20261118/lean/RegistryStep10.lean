import RegistryLoop10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding

theorem loop_cont_step10 {α β : Type} (body : α → Result (ControlFlow α β))
    (x y : α) (z : Result β) (h : body x = ok (.cont y))
    (rest : loop body y = z) : loop body x = z := by
  unfold loop
  rw [h]
  simpa only [bind_tc_eq,bind_ok] using rest

#print axioms loop_cont_step10
end I2
