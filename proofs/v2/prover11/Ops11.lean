import Bases11
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine4
open Result ControlFlow alloc.vec aspis_statement.pool_v1 aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.pool_v1.pair_tree_hiding
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open core.slice.iter
variable {α β : Type}

def start (s : Slice α) : Option (Iter α) := some ⟨s,0⟩

def iterStep (it : Iter α) : Option (Option α × Iter α) :=
  if h : it.i < it.slice.len then some (some it.slice[it.i], { it with i := it.i+1 })
  else some (none,it)

theorem iterStep_ok (it : Iter α) : Sim (IteratorSliceIter.next it) (iterStep it) := by
  unfold IteratorSliceIter.next iterStep
  split <;> exact ret _

def readMut {n} (v : Array α n) (i : Usize) : Option (α × (α → Array α n)) := do
  let x ← readArray v i
  some (x,v.set i)

theorem readMut_ok {n} (v : Array α n) (i : Usize) :
    Sim (Array.index_mut_usize v i) (readMut v i) :=
  seq (readArray_ok v i) (fun _ => ret _)

def writeArray {n} (v : Array α n) (i : Usize) (x : α) : Option (Array α n) :=
  if i.val < n.val then some (v.set i x) else none

theorem writeArray_ok {n} (v : Array α n) (i : Usize) (x : α) :
    Sim (Array.update v i x) (writeArray v i x) := by
  intro a h
  unfold writeArray at h
  split at h
  · rw [← Option.some.inj h]
    have lt : i.val < v.val.length := by rw [v.property]; assumption
    simp [Array.update,List.getElem?_eq_getElem lt]
    rfl
  · cases h

def readSlice (v : Slice α) (i : Usize) := v.val[i.val]?
def readVec (v : Vec α) (i : Usize) := v.val[i.val]?
def changeVec (v : Vec α) (i : Usize) := v.val[i.val]?.map fun a => (a,v.set i)

def branch (r : core.result.Result α β) :
    Option (core.ops.control_flow.ControlFlow (core.result.Result Never β) α) :=
  match r with
  | .Ok x => some (.Continue x)
  | .Err e => some (.Break (.Err e))

theorem branch_ok (r : core.result.Result α β) :
    Sim (core.result.Result.Insts.CoreOpsTry.branch r) (branch r) := by
  cases r <;> exact ret _

theorem skip {r : Result α} : Sim r none := by intro _ e; cases e

def reserve (v : Vec PoolV1PairCopyRowLinkV1) (i : Usize) :
    Option (core.result.Result Unit alloc.collections.TryReserveError × Vec PoolV1PairCopyRowLinkV1) :=
  if (v.val.length + i.val) * 8 ≤ reserveByteBound then some (.Ok (), v) else none

theorem reserve_ok (h : TryReserveExactSpec) (v : Vec PoolV1PairCopyRowLinkV1) (i : Usize) :
    Sim (Vec.try_reserve_exact alloc.alloc.Global v i) (reserve v i) := by
  unfold reserve
  split
  · rw [h v i .copyLink ‹_›]; exact ret _
  · exact skip

#print axioms iterStep_ok
#print axioms writeArray_ok
#print axioms reserve_ok
end
end V2.Prover11
