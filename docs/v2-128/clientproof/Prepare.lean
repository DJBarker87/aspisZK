import Forest
import Interval
namespace V2.ClientProof.Forest
open Aeneas Aeneas.Std Result AspisV2Client aspis_statement.pool_v1.f5w24_types
open f5w24_prover.client_wallet aspis_statement.poseidon24
open V2.Funds5P.InitState (array_index_usize_eq)
open V2.ClientProof.Interval (number inc more ended)
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

-- List comparison from funds5p/InitState, specialised below to the client instance.
private theorem allM_zip_eq_decide {α : Type} [DecidableEq α]
    (inst : core.cmp.PartialEq α α)
    (hne : ∀ x y : α, inst.ne x y = .ok (decide (x ≠ y))) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      List.allM (fun (xy : α × α) => do let b ← inst.ne xy.1 xy.2; ok (¬ b)) (List.zip l1 l2) =
        .ok (decide (l1 = l2))
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have hLen : xs.length = ys.length := Nat.succ.inj h
    simp only [List.zip_cons_cons, List.allM]
    rw [hne x y, bind_tc_ok, bind_tc_ok]
    by_cases hxy : x = y
    · subst hxy
      simp only [ne_eq, not_true_eq_false, decide_false, List.cons.injEq, true_and]
      exact allM_zip_eq_decide inst hne xs ys hLen
    · simp [hxy]; rfl

theorem compareRoots (a b : Words) :
    core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      .ok (decide (a ≠ b)) := by
  unfold core.array.equality.PartialEqArray.ne core.array.equality.PartialEqArray.eq
  rw [ite_eq_left (show a.length = b.length by simp)]
  have h := allM_zip_eq_decide aspis_core.field.M31.Insts.CoreCmpPartialEqM31
    (fun x y => by
      unfold aspis_core.field.M31.Insts.CoreCmpPartialEqM31 core.cmp.PartialEq.ne.default
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
      dsimp only
      rw [bind_tc_ok]
      by_cases hxy : x = y <;> simp [hxy]) a.val b.val (by rw [a.property,b.property])
  rw [h,bind_tc_ok]
  by_cases eq : a = b
  · subst b; simp
  · have ne : a.val ≠ b.val := fun hv => eq ((Array.eq_iff a b).mpr hv)
    simp [ne,eq]

abbrev Roots := Array Words 8#usize

def computed (t : Tree) (roots : Roots) :=
  ∀ j < 8, ∃ v : Lane, ∃ root path, t.val[j]? = some v ∧
    root_and_path_24 v.deref 0#usize = .ok (root,path) ∧ roots.val[j]? = some root

private theorem collect (t : Tree) (roots : Roots) (h : computed t roots)
    (n : Nat) (i : Usize) (acc : Roots) (rem : i.val+n = 8)
    (prev : ∀ j < i.val, acc.val[j]? = roots.val[j]?) :
    prepare_24_loop ⟨i,8#usize⟩ t acc = .ok roots := by
  induction n generalizing i acc with
  | zero =>
    have stop := UScalar.val_eq_imp i 8#usize (show i.val = 8 by omega)
    have eq : acc = roots := by
      apply (Array.eq_iff _ _).mpr
      apply List.ext_getElem?
      intro j
      by_cases lt : j < i.val
      · exact prev _ lt
      rw [List.getElem?_eq_none (by rw [acc.property]; change 8 ≤ j; omega),
          List.getElem?_eq_none (by rw [roots.property]; change 8 ≤ j; omega)]
    subst i acc
    unfold prepare_24_loop
    rw [loop.eq_1]
    simp only [prepare_24_loop.body,ended,uncurry,bind_ok]
  | succ n ih =>
    have lt : i.val < 8 := by omega
    obtain ⟨v,r,path,idx,read,hr⟩ := h i.val lt
    have write : ∃ w : Roots, Array.update acc i r = .ok w ∧ w.val = acc.val.set i.val r := by
      simp [Array.update,acc.property,lt,Array.from_val]
    obtain ⟨w,hw,data⟩ := write
    have next := number i 8#usize lt
    unfold prepare_24_loop
    rw [loop.eq_1]
    simp only [prepare_24_loop.body,more i 8#usize lt,uncurry,bind_ok,
      array_index_usize_eq t i v idx,read,hw]
    apply ih (inc i) w (by omega)
    intro j hj
    rw [data,List.getElem?_set]
    by_cases e : i.val = j
    · subst j
      rw [hr]
      simp [lt,acc.property]
    · simpa [e,Ne.symm e] using prev j (by omega)

theorem prepare (t : Tree) (roots : Roots) (ck : PairForestCheckpoint24) (seq : U64)
    (i j : Usize) (second : Bool) (nk : Words) (val : U32) (salt : Words)
    (pool domain : Array U8 32#usize) (live : PairForestLaneState24)
    (allRoots : computed t roots) (global : Words)
    (root : pair_forest_global_root_24 roots = .ok global)
    (v : Lane) (hv : t.val[i.val]? = some v)
    (leaf : PairLeafWitness24) (hl : v.val[j.val]? = some leaf)
    (r : Words) (mem : Array Words 20#usize) (upper : Array Words 3#usize)
    (path : root_and_path_24 v.deref j = .ok (r,mem))
    (siblings : super_root_siblings_24 roots i = .ok upper) :
    prepare_24 t ck seq i j second nk val salt pool domain live =
      if ck.global_root = global ∧ ck.sequence = seq then
        .ok (.Ok (⟨nk,val,salt,leaf,second,mem,UScalar.cast .U32 j,UScalar.cast .U8 i,upper⟩,
          ⟨pool,domain,live.tree.next_leaf_index,live.tree.next_leaf_index,
            live.tree.root,live.tree.frontier⟩))
      else .ok (.Err ()) := by
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PairLeafWitness24) v j =
      .ok leaf := by
    simp [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,hl]
  have init := collect t roots allRoots 8 0#usize
    (Array.repeat 8#usize (Array.repeat 10#usize aspis_core.field.M31.ZERO)) rfl (by simp)
  simp only [prepare_24,init,bind_ok,root,compareRoots,array_index_usize_eq t i v hv,path,
    uncurry,siblings,read,lift]
  by_cases a : ck.global_root = global <;> by_cases b : ck.sequence = seq <;> simp [a,b]

#print axioms compareRoots
#print axioms prepare
end V2.ClientProof.Forest
