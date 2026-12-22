import Capacity11
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine4
open Result ControlFlow alloc.vec aspis_statement.pool_v1 aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.pool_v1.pair_tree_hiding
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

abbrev Link := PoolV1PairCopyRowLinkV1
abbrev Table := Array U8 1024#usize
abbrev Counts := ℕ → U8
abbrev Cursor := core.slice.iter.Iter Link
abbrev Check := core.result.Result (Table × Table) PoolV1PairHidingLayoutErrorV1

def table (f : Counts) : Table :=
  Array.from (List.ofFn fun i : Fin 1024 => f i.val) (by rw [List.length_ofFn]; rfl)

theorem fetch (f : Counts) (r : Usize) (h : r.val < 1024) :
    readArray (table f) r = some (f r.val) := by
  unfold readArray table
  rw [Array.from_val,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact h), List.getElem_ofFn]

def bump (f : Counts) (j : ℕ) : Counts :=
  fun i => if i = j then (f j).wrapping_add 1#u8 else f i

theorem bump_eq (f : Counts) (r : Usize) :
    (table f).set r ((f r.val).wrapping_add 1#u8) = table (bump f r.val) := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [Array.set_val_eq,table,Array.from_val,List.getElem_set,List.getElem_ofFn,bump]
  split_ifs <;> first | rfl | omega

theorem zero_table : Array.repeat 1024#usize 0#u8 = table (fun _ => 0#u8) := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [Array.repeat,table,Array.from_val,List.getElem_replicate,List.getElem_ofFn]

def sparse : ℕ → Cursor → Counts → Counts → Option Check
  | 0,_,_,_ => none
  | n+1,it,p,c => do
    let (x,t) ← iterStep it
    match x with
    | none => some (.Ok (table p,table c))
    | some edge =>
      let r := widen edge.producer_row
      let s := widen edge.consumer_row
      if r ≥ 1024#usize ∨ s ≥ 1024#usize ∨ p r.val ≥ 2#u8 ∨ c s.val ≥ 2#u8 then none
      else sparse n t (bump p r.val) (bump c s.val)

theorem sparse_ok (n : ℕ) (it : Cursor) (p c : Counts) (z : Check)
    (e : sparse n it p c = some z) :
    iterateN (fun (t,a,b) => capLoopStep t a b) n (it,table p,table c) = some z := by
  induction n generalizing it p c with
  | zero => cases e
  | succ n ih =>
    rw [sparse] at e
    rw [iterateN]
    cases h : iterStep it with
    | none => rw [h] at e; cases e
    | some xt =>
      rcases xt with ⟨_|x,t⟩
      · simpa [capLoopStep,h] using e
      · let r := widen x.producer_row
        let s := widen x.consumer_row
        rw [h] at e
        change (if r ≥ 1024#usize ∨ s ≥ 1024#usize ∨ p r.val ≥ 2#u8 ∨ c s.val ≥ 2#u8 then none
          else sparse n t (bump p r.val) (bump c s.val)) = some z at e
        split at e
        · cases e
        rename_i good
        simp only [not_or] at good
        obtain ⟨hr,hs,hp,hc⟩ := good
        have lr : r.val < 1024 := lt_of_not_ge hr
        have ls : s.val < 1024 := lt_of_not_ge hs
        simp only [capLoopStep,h,Option.bind_eq_bind,Option.bind_some,← show r = widen x.producer_row from rfl,
          ← show s = widen x.consumer_row from rfl,ite_eq_right hr,ite_eq_right hs,fetch p r lr,fetch c s ls,
          ite_eq_right hp,ite_eq_right hc,readMut,writeArray,ite_eq_left (show s.val < (1024#usize).val from ls),bump_eq]
        exact ih t _ _ e

def checkCapacity (s : Slice Link) : Option Check :=
  sparse 137 ⟨s,0⟩ (fun _ => 0#u8) (fun _ => 0#u8)

theorem checkCapacity_ok (s : Slice Link) :
    Sim (pair_tree_hiding.endpoint_counts s) (checkCapacity s) := by
  intro z e
  apply capacity_ok
  unfold capacity
  rw [zero_table]
  exact sparse_ok 137 ⟨s,0⟩ _ _ z e

#print axioms sparse_ok
#print axioms checkCapacity_ok
end
end V2.Prover11
