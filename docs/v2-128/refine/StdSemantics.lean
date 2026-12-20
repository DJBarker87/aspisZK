import AspisV2.Funs
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic
noncomputable section

theorem scratch_drop (v : alloc.vec.Vec (Array U64 5#usize)) :
    core.mem.drop v = Result.ok () := rfl

theorem slice_contents (v : alloc.vec.Vec Quintic) :
    ∃ s, alloc.vec.Vec.as_slice alloc.alloc.Global v = Result.ok s ∧ s.val = v.val :=
  ⟨_,rfl,Slice.from_val _ _⟩

theorem chunk_rows (s : Slice Quintic) (len : s.val.length = 90) :
    ∃ (rows : Slice (Array Quintic 30#usize)) (rem : Slice Quintic), core.slice.Slice.as_chunks 30#usize s = Result.ok (rows,rem) ∧
      rem.val = [] ∧ rows.val.length = 3 ∧
      ∀ i : Fin 3, ∃ r : Array Quintic 30#usize, rows.val[i.val]? = some r ∧ r.val = (s.val.drop (30*i.val)).take 30 := by
  rw [core.slice.Slice.as_chunks,ite_eq_right (by decide : (30#usize).val ≠ 0)]
  refine ⟨_,_,rfl,?_,?_,?_⟩
  · simp only [Slice.from_val]
    apply List.drop_eq_nil_of_le
    rw [len]
    decide
  · simp only [Slice.from_val,List.length_ofFn,len]
    rfl
  intro i
  simp only [Slice.from_val]
  have hi : i.val < s.val.length / (30#usize).val := by rw [len]; exact i.isLt
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hi),List.getElem_ofFn]
  exact ⟨_,rfl,by rw [Array.make_val,Nat.mul_comm 30 i.val]; rfl⟩

variable {T F U : Type} (f : core.ops.function.FnMut F T U)

/-- The state of the mutable closure after each successful call becomes the
input of the next call. -/
inductive MapRun : F → List T → List U → Prop where
  | nil (c : F) : MapRun c [] []
  | cons {c c' x xs y ys} (head : f.call_mut c x = Result.ok (y,c'))
      (tail : MapRun c' xs ys) : MapRun c (x::xs) (y::ys)

theorem map_run {xs ys c} (run : MapRun f c xs ys) :
    verifierMap f xs c = Result.ok ys ∧ ys.length = xs.length := by
  induction run with
  | nil => simp [verifierMap]
  | cons head _ ih => simp only [verifierMap,head,bind_ok,ih.1,List.length_cons,ih.2,and_self]

theorem mapped {N : Usize} (x : Array T N) (c : F) (ys : List U)
    (run : MapRun f c x.val ys) :
    ∃ y, core.array.Array.map f x c = Result.ok y ∧ y.val = ys := by
  obtain ⟨ev,len⟩ := map_run f run
  rw [core.array.Array.map,ev,bind_ok,dite_eq_left (len.trans x.property)]
  exact ⟨_,rfl,Array.make_val _ _ _⟩

open f5w24_one_tx.query_weight_mle_pairs_f5.closure
open f5w24_weights.PointWeightsF5W24.at_table_g

def Widens (op : core.ops.function.FnMut Unit U32 U64) :=
  ∀ x : Array U32 5#usize, ∃ y, core.array.Array.map op x () = Result.ok y ∧
    y.val = x.val.map (UScalar.cast .U64)

theorem widens (op : core.ops.function.FnMut Unit U32 U64)
    (act : ∀ x, op.call_mut () x = Result.ok (UScalar.cast .U64 x,())) : Widens op := by
  intro x
  apply mapped
  generalize x.val = xs
  induction xs with
  | nil => exact .nil _
  | cons x xs ih => exact .cons (act x) ih

theorem three_maps :
    Widens closure.Insts.CoreOpsFunctionFnMutTupleU32U64 ∧
    Widens f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U64 ∧
    Widens closure_2.Insts.CoreOpsFunctionFnMutTupleU32U64 :=
  ⟨widens _ (fun _ => by simp [closure.Insts.CoreOpsFunctionFnMutTupleU32U64.call_mut,Aeneas.Std.lift]),
   widens _ (fun _ => by simp [f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U64.call_mut,Aeneas.Std.lift]),
   widens _ (fun _ => by simp [closure_2.Insts.CoreOpsFunctionFnMutTupleU32U64.call_mut,Aeneas.Std.lift])⟩

def factorOp := f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnMutTupleQuinticQuintic

theorem factor_step (x twice factor : Quintic)
    (add : Quintic.add x x = Result.ok twice)
    (sub : Quintic.sub twice Quintic.ONE = Result.ok factor) :
    factorOp.call_mut () x = Result.ok (factor,()) := by
  simp only [factorOp,
    f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnMutTupleQuinticQuintic.call_mut,
    add,sub,bind_ok]

theorem factors_map (x : Array Quintic 6#usize) (ys : List Quintic)
    (pairs : List.Forall₂ (fun a b => ∃ t, Quintic.add a a = Result.ok t ∧
      Quintic.sub t Quintic.ONE = Result.ok b) x.val ys) :
    ∃ y, core.array.Array.map factorOp x () = Result.ok y ∧ y.val = ys := by
  apply mapped
  generalize x.val = xs at *
  induction pairs with
  | nil => exact .nil _
  | cons h _ ih =>
    obtain ⟨t,add,sub⟩ := h
    exact .cons (factor_step _ _ _ add sub) ih

def instantiated := f5w24_one_tx.verify_unobserved_with_slices
  SolanaDigest.Insts.Aspis_coreDigestDigest32

#print axioms factor_step
#print axioms factors_map
#print axioms widens
#print axioms three_maps
#print axioms instantiated
#print axioms scratch_drop
#print axioms slice_contents
#print axioms chunk_rows
#print axioms map_run
#print axioms mapped
#print axioms f5w24_one_tx.verify_unobserved_with_slices
end
end V2.Refine
