import Schedule11
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine4
open Result ControlFlow alloc.vec aspis_statement.pool_v1 aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.pool_v1.pair_tree_hiding
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def pairEnds (edge : Link) : List U16 := [edge.producer_row,edge.consumer_row]

theorem advance (i : Usize) (h : i.val < 1024) :
    (i.wrapping_add 1#usize).val = i.val+1 := by
  rw [Usize.wrapping_add_val_eq,UScalar.size_def]
  exact Nat.mod_eq_of_lt (usize_lt_pow_w (i.val+1) (by omega))

theorem enumerate_pairs (v : Vec Link) (len : v.val.length = 136) (i : Usize) (w : Vec U16)
    (xs : List Link) (e : v.val.drop i.val = xs) (l : w.val.length = 2*i.val)
    (hi : i.val ≤ 136) :
    ∃ z, pool_v1_pair_forest_copy_active_rows_v1_loop v w i = ok z ∧
      z.val = w.val ++ xs.flatMap pairEnds := by
  induction xs generalizing i w with
  | nil =>
    have lt := congrArg List.length e
    rw [List.length_drop,len,List.length_nil] at lt
    have he : ¬ i < v.len := by change ¬ i.val < v.val.length; omega
    refine ⟨w,?_,by simp⟩
    unfold pool_v1_pair_forest_copy_active_rows_v1_loop
    rw [loop]
    dsimp only [pool_v1_pair_forest_copy_active_rows_v1_loop.body]
    rw [ite_eq_right he,bind_ok]
  | cons x xs ih =>
    have lt := congrArg List.length e
    rw [List.length_drop,len,List.length_cons] at lt
    have bound : i.val < v.val.length := by omega
    rw [List.drop_eq_getElem_cons bound] at e
    obtain ⟨ex,et⟩ := List.cons.inj e
    obtain ⟨a,ha,ea⟩ := push_vec_ok w x.producer_row (by omega)
    have la : a.val.length = w.val.length+1 := by rw [ea,List.length_append,List.length_singleton]
    obtain ⟨b,hb,eb⟩ := push_vec_ok a x.consumer_row (by omega)
    have lb : b.val.length = a.val.length+1 := by rw [eb,List.length_append,List.length_singleton]
    have step := advance i (by omega)
    obtain ⟨z,hz,ez⟩ := ih (i.wrapping_add 1#usize) b (by rw [step,et]) (by omega) (by omega)
    refine ⟨z,?_,by simp only [ez,eb,ea,List.flatMap_cons,pairEnds,List.append_assoc,List.cons_append,List.nil_append]⟩
    unfold pool_v1_pair_forest_copy_active_rows_v1_loop
    rw [loop]
    dsimp only [pool_v1_pair_forest_copy_active_rows_v1_loop.body]
    rw [ite_eq_left (show i < v.len from bound),vec_index_usize_eq v i bound,ex,bind_ok,ha,
      bind_ok,hb,bind_ok,bind_lift,bind_ok]
    exact hz

#print axioms enumerate_pairs
end
end V2.Prover11
