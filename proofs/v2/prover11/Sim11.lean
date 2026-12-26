import Basic11
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine4
open Result ControlFlow alloc.vec aspis_statement.pool_v1 aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.pool_v1.pair_tree_hiding
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {α β : Type}

/-- A successful finite evaluation gives the identical result in the translation. -/
def Sim (r : Result α) (v : Option α) := ∀ a, v = some a → r = ok a

theorem ret (a : α) : Sim (ok a) (some a) := fun _ h => congrArg ok (Option.some.inj h)

theorem seq {r : Result α} {v : Option α} {f : α → Result β} {g : α → Option β}
    (hr : Sim r v) (hf : ∀ a, Sim (f a) (g a)) :
    Sim (r >>= f) (v >>= g) := by
  intro b hb
  cases v with
  | none => cases hb
  | some a =>
    rw [hr a rfl]
    exact (bind_ok a f).trans (hf a b hb)

def iterateN (b : α → Option (ControlFlow α β)) : ℕ → α → Option β
  | 0, _ => none
  | n+1, x => b x >>= fun v => match v with
    | .cont y => iterateN b n y
    | .done z => some z

theorem repeat_ok {f : α → Result (ControlFlow α β)} {g : α → Option (ControlFlow α β)}
    {n : ℕ} (h : ∀ x, Sim (f x) (g x)) (x : α) :
    Sim (loop f x) (iterateN g n x) := by
  rw [loop_eq n]
  induction n generalizing x with
  | zero => intro a e; cases e
  | succ n ih =>
    rw [steps,iterateN]
    apply seq (h x)
    intro v
    cases v with
    | cont y => exact ih y
    | done z => exact ret z

def narrow (t : UScalarTy) (x : Usize) : UScalar t :=
  UScalar.ofNatCore (x.val % 2^t.numBits) (Nat.mod_lt _ (by positivity))

theorem narrow_eq (t : UScalarTy) (x : Usize) : UScalar.cast t x = narrow t x :=
  UScalar.val_eq_imp _ _ (UScalar.cast_val_eq _ _)

theorem range_ok (r : core.ops.range.Range Usize) :
    Sim (core.iter.range.IteratorRange.next core.iter.range.StepUsize r)
      (if r.start.val < r.end.val then some (some r.start, ⟨plus r.start 1#usize,r.end⟩)
       else some (none,r)) := by
  rw [next_eq,next]; split <;> exact ret _

def push (v : Vec α) (a : α) : Option (Vec α) :=
  if h : v.val.length + 1 ≤ 2^31 then some (Vec.from (v.val ++ [a]) (by
    rw [List.length_append,List.length_singleton]
    have := usize_lt_pow_w _ h
    scalar_tac)) else none

theorem push_ok (v : Vec α) (a : α) : Sim (Vec.push v a) (push v a) := by
  unfold push
  split
  · rename_i h
    intro z hz
    rw [← Option.some.inj hz]
    have hlt : v.length < Usize.max := by have := usize_lt_pow_w _ h; scalar_tac
    unfold Vec.push
    simp [hlt]
  · intro z hz; cases hz

theorem arr {n} (v : Array α n) (i : Usize) :
    Sim (Array.index_usize v i) v.val[i.val]? := by
  intro a h
  simp [Array.index_usize,h]

theorem sl (v : Slice α) (i : Usize) :
    Sim (Slice.index_usize v i) v.val[i.val]? := by
  intro a h
  simp [Slice.index_usize,h]

theorem get (v : Vec α) (i : Usize) :
    Sim (Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i) v.val[i.val]? := by
  exact sl v.slice i

theorem put (v : Vec α) (i : Usize) :
    Sim (Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i)
      (v.val[i.val]?.map fun a => (a,v.set i)) := by
  intro a h
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Vec.index_mut
  change v.slice.val[i.val]? = some x at hx
  simp [Slice.index_mut_usize,Slice.index_usize,hx]
  exact bind_ok _ _

#print axioms repeat_ok
#print axioms push_ok
end
end V2.Prover11
