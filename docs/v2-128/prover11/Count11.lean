import Free11
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine4
open Result ControlFlow alloc.vec aspis_statement.pool_v1 aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.pool_v1.pair_tree_hiding
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open aspis_statement.trace_v4

def idx (i : ℕ) := small (i % 65536) (by have := Nat.mod_lt i (by decide : 0 < 65536); omega)

theorem idx_val {i : ℕ} (h : i ≤ 1024) : (idx i).val = i :=
  Nat.mod_eq_of_lt (by omega)

theorem step_idx {i : ℕ} (h : i < 1024) : plus (idx i) 1#usize = idx (i+1) := by
  apply UScalar.val_eq_imp
  rw [← add_eq,Usize.wrapping_add_val_eq,UScalar.size_def,idx_val h.le,idx_val (by omega)]
  exact Nat.mod_eq_of_lt (usize_lt_pow_w (i+1) (by omega))

def countCells (c : Usize) : ℕ → ℕ → Option ℕ
  | 0,_ => some 0
  | n+1,i => do
    let b ← freeCell (idx i) c
    let v ← countCells c n (i+1)
    some (v + b.toNat)

def countColumns : ℕ → ℕ → Option ℕ
  | 0,_ => some 0
  | n+1,i => do
    let k ← countCells (idx i) 1024 0
    let v ← countColumns n (i+1)
    some (k+v)

theorem count_column (lib : AnySpec) (c : Usize) (n i : ℕ) (v : Vec TraceCell)
    (stop : i + n = 1024) (room : v.val.length + n ≤ 16384)
    {k} (e : countCells c n i = some k) :
    ∃ w, pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
      ⟨idx i,1024#usize⟩ v c = ok w ∧ w.val.length = v.val.length + k ∧ k ≤ n := by
  induction n generalizing i v k with
  | zero =>
    have hk : k = 0 := (Option.some.inj e).symm
    subst k
    refine ⟨v,?_,rfl,le_rfl⟩
    unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
    rw [loop]
    dsimp only [pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body]
    rw [next_eq,next,ite_eq_right (show ¬ (idx i).val < (1024#usize).val by
      rw [idx_val (by omega)]; change ¬ i < 1024; omega),bind_ok]
    exact bind_ok _ _
  | succ n ih =>
    have lt : i < 1024 := by omega
    rw [countCells] at e
    cases eb : freeCell (idx i) c with
    | none => rw [eb] at e; cases e
    | some b =>
      rw [eb] at e
      cases et : countCells c n (i+1) with
      | none => simp [et] at e
      | some m =>
        simp only [et] at e
        have ek : k = m + b.toNat := by simpa [et] using e.symm
        subst k
        have run := freeCell_ok lib (idx i) c b eb
        unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
        rw [loop]
        dsimp only [pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body]
        rw [next_eq,next,ite_eq_left (show (idx i).val < (1024#usize).val by
          rw [idx_val lt.le]; exact lt),step_idx lt,bind_ok]
        change ∃ w, Aeneas.Std.bind
          (Aeneas.Std.bind (pool_v1_pair_forest_relation_free_mask_cell_v1 (idx i) c)
            (fun b => if b then do
              let a ← lift (UScalar.cast .U16 (idx i))
              let d ← lift (UScalar.cast .U8 c)
              let u ← Vec.push v (⟨a,d⟩ : TraceCell)
              ok (cont ((⟨idx (i+1),1024#usize⟩ : core.ops.range.Range Usize),u))
            else ok (cont (⟨idx (i+1),1024#usize⟩,v)))) _ = ok w ∧ _
        rw [run,bind_ok]
        cases b
        · obtain ⟨w,hw,l,s⟩ := ih (i+1) v (by omega) (by omega) et
          exact ⟨w, (bind_ok _ _).trans hw,l,by change m+0 ≤ n+1; omega⟩
        · obtain ⟨u,hu,eu⟩ := push_vec_ok v
            (⟨UScalar.cast .U16 (idx i),UScalar.cast .U8 c⟩ : TraceCell) (by omega)
          have lu := congrArg List.length eu
          rw [List.length_append,List.length_singleton] at lu
          obtain ⟨w,hw,l,s⟩ := ih (i+1) u (by omega) (by omega) et
          rw [ite_eq_left (show true = true by rfl),bind_lift,bind_lift,hu,bind_ok,bind_ok]
          exact ⟨w,hw,by change _ = _ + (m+1); omega,by change m+1 ≤ _; omega⟩

#print axioms count_column
end
end V2.Prover11
