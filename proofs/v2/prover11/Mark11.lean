import Ends11
import Layout10
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine4
open Result ControlFlow alloc.vec aspis_statement.pool_v1 aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.pool_v1.pair_tree_hiding
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open V2.Prover9.Fill aspis_prover.state_only_hiding

theorem inactive (a : Flags) (i : Usize) (n : ℕ) (endAt : i.val + n = 1024) :
    inactiveCount a n i = (a.val.drop i.val).countP Bool.not := by
  induction n generalizing i with
  | zero =>
    rw [inactiveCount,List.drop_eq_nil_of_le (by rw [a.property]; exact endAt.symm.le)]
    rfl
  | succ n ih =>
    have step := advance i (by omega)
    have lt : i.val < a.val.length := by rw [a.property]; change _ < 1024; omega
    rw [inactiveCount,List.getElem?_eq_getElem lt,Option.getD_some,ih _ (by omega),step,
      List.drop_eq_getElem_cons lt,List.countP_cons]
    cases a.val[i.val] <;> simp [Nat.add_comm]

def clearAt (a : Flags) (x : U16) := a.val[x.val]? = some false

theorem mark (v : Slice U16) (i : Usize) (a : Flags) (xs : List U16)
    (len : v.val.length ≤ 1024) (tail : v.val.drop i.val = xs) (nd : xs.Nodup)
    (free : ∀ x ∈ xs, clearAt a x) :
    ∃ z, active_rows_loop v a i = ok z ∧
      z.val.countP Bool.not + xs.length = a.val.countP Bool.not := by
  induction xs generalizing i a with
  | nil =>
    have le := List.drop_eq_nil_iff.mp tail
    refine ⟨a,?_,rfl⟩
    unfold active_rows_loop
    rw [loop]
    dsimp only [active_rows_loop.body]
    rw [ite_eq_right (show ¬ i < v.len from Nat.not_lt.mpr le),bind_ok]
  | cons x xs ih =>
    have lt := congrArg List.length tail
    rw [List.length_drop,List.length_cons] at lt
    have bound : i.val < v.val.length := by omega
    rw [List.drop_eq_getElem_cons bound] at tail
    obtain ⟨ex,et⟩ := List.cons.inj tail
    obtain ⟨hx,nt⟩ := List.nodup_cons.mp nd
    let r := widen x
    have rv : r.val = x.val := rfl
    have here : a.val[r.val]? = some false := free x (by simp)
    have hr : r.val < a.val.length := List.getElem?_eq_some_iff.mp here |>.choose
    have rb : r.val < (1024#usize).val := by rw [a.property] at hr; exact hr
    have upd := writeArray_ok a r true _ (show writeArray a r true = some (a.set r true)
      by rw [writeArray,ite_eq_left rb])
    have fresh : ∀ y ∈ xs, clearAt (a.set r true) y := by
      intro y hy
      have ne : r.val ≠ y.val := fun h => hx ((UScalar.val_eq_imp x y h).symm ▸ hy)
      unfold clearAt
      rw [Array.set_val_eq,List.getElem?_set_ne ne]
      exact free y (List.mem_cons_of_mem _ hy)
    have step := advance i (by omega)
    obtain ⟨z,hz,ez⟩ := ih (i.wrapping_add 1#usize) (a.set r true) (by rw [step,et]) nt fresh
    refine ⟨z,?_,?_⟩
    · unfold active_rows_loop
      rw [loop]
      dsimp only [active_rows_loop.body]
      rw [ite_eq_left (show i < v.len from bound),slice_index_usize_eq v i bound,ex,bind_ok,
        bind_lift,widen_eq,upd,bind_ok,bind_lift,bind_ok]
      exact hz
    · have hfalse := (List.getElem?_eq_some_iff.mp here).choose_spec
      have pos : 0 < a.val.countP Bool.not := List.countP_pos_iff.mpr
        ⟨false, List.mem_of_getElem? here,rfl⟩
      rw [Array.set_val_eq,List.countP_set hr,hfalse] at ez
      simp only [Bool.not_false,ite_true,Bool.not_true,Bool.false_eq_true,ite_false] at ez
      rw [List.length_cons]; omega

theorem flag_count (v : Slice U16) (len : v.val.length = 214)
    (bound : ∀ x ∈ v.val, x.val < 1024) (nd : v.val.Nodup) :
    ∃ a, active_rows v = ok a ∧ inactiveCount a 1024 0#usize = 810 := by
  let f := Array.repeat 1024#usize false
  have clean : f.val = List.replicate 1024 false := by simp [f]
  have free : ∀ x ∈ v.val, clearAt f x := by
    intro x hx
    rw [clearAt,clean,List.getElem?_eq_getElem (by rw [List.length_replicate]; exact bound x hx),
      List.getElem_replicate]
  obtain ⟨a,ha,eq⟩ := mark v 0#usize f v.val (by omega) (by simp) nd free
  refine ⟨a,ha,?_⟩
  rw [clean,len,List.countP_replicate] at eq
  rw [inactive _ _ _ rfl,show (0#usize).val = 0 from rfl,List.drop_zero]
  simp only [Bool.not_false,ite_true] at eq
  omega

#print axioms inactive
#print axioms mark
#print axioms flag_count
end
end V2.Prover11
