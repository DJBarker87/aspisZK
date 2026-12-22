import Ranges
import Client15
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open Coupling Coupling.Fourteen.Worker Coupling.Fifteen.Client
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

def worker : Phase → RangeCall
  | .c1 => c1_subtrees_range_24
  | .c2 => c2_subtrees_range_24
  | .folded => folded_subtrees_range_24

theorem cuts (p : Phase) : Joins (worker p) (stride p) := by
  cases p
  · exact c1Join
  · exact c2Join
  · exact foldedJoin

def pos (n : Nat) : Usize :=
  if h : n < UScalar.size .Usize then UScalar.ofNatCore n (by rwa [UScalar.size_def] at h) else 0#usize

theorem pos_val (p : Phase) (n : Nat) (h : n ≤ units p) : (pos n).val = n := by
  have max : units p ≤ 8192 := by cases p <;> decide
  have sz : 8192 < UScalar.size .Usize := UScalar.hSize 8192#usize
  rw [pos,dite_eq_left (by omega),UScalar.ofNatCore_val_eq]

structure Job (p : Phase) where
  ws : WorkerScratch24
  bytes : Slice U8
  seed : Seed
  out : Output
  last : WorkerScratch24
  size : ws.shared1024.len = 1024#usize
  full : worker p ws bytes seed 0#usize (pos (units p)) = .ok (.Ok out,last)

abbrev Answer := core.result.Result Output verifier.Error × WorkerScratch24
abbrev Task := WorkerScratch24 × Slice U8 × Seed × Usize × Usize

def runTask (p : Phase) (a : Task) :=
  worker p a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

def readByte (o : Output) (n : Nat) : UInt8 :=
  ProverRefine2.byte (o.val[n]?.getD 0#u8)

def unpack (p : Phase) : Answer → Option (Fin (width p) → UInt8)
  | (.Ok o,_) => if o.val.length = width p then some (fun j => readByte o j.val) else none
  | (.Err _,_) => none

-- Start a ticket with the scratch returned by its prefix.
def args (p : Phase) (job : Job p) (a b : Nat) : Task :=
  let before := worker p job.ws job.bytes job.seed 0#usize (pos a)
  let ws := match before.match with
    | .ok (_,w) => w
    | _ => job.ws
  (ws,job.bytes,job.seed,pos a,pos b)

theorem tickets (p : Phase) :
    ranges p (fun job : Job p => fun i => readByte job.out i.val)
      (args p) (runTask p) (unpack p) := by
  intro job k
  let a := k.val * chunk p
  let b := (k.val+1) * chunk p
  have step : b = a + chunk p := Nat.succ_mul _ _
  have le : b ≤ units p := by
    rw [← (partition p).1]
    exact Nat.mul_le_mul_right _ k.isLt
  have va := pos_val p a (by omega)
  have vb := pos_val p b le
  have size := pos_val p (units p) le_rfl
  obtain ⟨after,front,_,pre,_,allBytes,frontLen⟩ :=
    cuts p job.ws job.bytes job.seed 0#usize (pos b) (pos (units p))
      (Nat.zero_le _) (by omega) _ _ job.full
  obtain ⟨mid,left,part,first,second,frontBytes,leftLen⟩ :=
    cuts p job.ws job.bytes job.seed 0#usize (pos a) (pos b)
      (Nat.zero_le _) (by omega) _ _ pre
  specialize frontLen job.size
  specialize leftLen job.size
  change left.val.length = ((pos a).val - 0) * stride p at leftLen
  change front.val.length = ((pos b).val - 0) * stride p at frontLen
  rw [va,Nat.sub_zero] at leftLen
  rw [vb,Nat.sub_zero,step,Nat.add_mul,frontBytes,List.length_append,leftLen] at frontLen
  have len : part.val.length = width p := Nat.add_left_cancel frontLen
  refine ⟨(.Ok part,after),fun j => readByte part j.val,?_,?_,?_⟩
  · change runTask p (args p job a b) = _
    simp only [args,first,Result.match.ok,runTask]
    exact second
  · simp only [unpack,len,ite_true]
  intro l i atByte
  change a * stride p + l.val = i.val at atByte
  dsimp only [readByte]
  rw [allBytes,frontBytes,List.append_assoc,← atByte,← leftLen,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left (by rw [len]; exact l.isLt)]

theorem reassembled (p : Phase) (job : Job p) (order : Order p) :
    order.done.foldl (write (sweepOf (tickets p) job)) order.previous =
      fun i => readByte job.out i.val :=
  sweep (sweepOf (tickets p) job) order

#print axioms reassembled
#print axioms cuts
#print axioms tickets
end V2.ClientProof.Interval
