import SharedClient
import Coordinator
noncomputable section
namespace V2.ClientProof.Dispatch
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
open V2.ClientProof.Interval (pos pos_val Seed Output readByte Answer unpack)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable (H : MultiRho3.Hash)
def work := ClientHash.V2.ClientProof.Interval.worker (host H) (fast H)
theorem cuts (p : Phase) : V2.ClientProof.Interval.Joins (work H p) (stride p) :=
  ClientHash.V2.ClientProof.Interval.cuts (host H) (fast H) p

-- Each ticket receives private scratch, with no dependence on the prefix call.
structure Resources (p : Phase) where
  initial : WorkerScratch24
  scratch : Fin (count p) → WorkerScratch24

variable {p : Phase}
def active (p : Phase) (a : Nat) := p ≠ .folded ∨ a < 2048
def transfer (p : Phase) (data : Slice U8) (s : Seed) (a b : Nat)
    (u v : WorkerScratch24) : Prop :=
  ∀ out last, work H p u data s (pos a) (pos b) = .ok (.Ok out,last) →
    ∃ last', work H p v data s (pos a) (pos b) = .ok (.Ok out,last')

def Ready (r : Resources p) (data : Slice U8) (s : Seed) : Prop :=
  r.initial.shared1024.len = 1024#usize ∧
  (∃ out last, work H p r.initial data s 0#usize (pos (units p)) = .ok (.Ok out,last)) ∧
  ∀ k : Fin (count p), ∀ front mid,
    work H p r.initial data s 0#usize (pos (k.val*chunk p)) = .ok (.Ok front,mid) →
      if active p (k.val*chunk p) then
        transfer H p data s (k.val*chunk p) ((k.val+1)*chunk p) mid (r.scratch k)
      else mid.sub_buf.slice.val.length = (r.scratch k).sub_buf.slice.val.length

variable (r : Resources p) (data : Slice U8) (s : Seed)
def ticket (k : Fin (count p)) :=
  work H p (r.scratch k) data s (pos (k.val*chunk p)) (pos ((k.val+1)*chunk p))

def whole (ready : Ready H r data s) := ready.2.1.choose

theorem exactTicket (ready : Ready H r data s) (k : Fin (count p)) :
    ∃ o last, ticket H r data s k = .ok (.Ok o,last) ∧ o.val.length = width p ∧
      ∀ (l : Fin (width p)) (i : Fin 262144), k.val * chunk p * stride p + l.val = i.val →
        readByte o l.val = readByte (whole H r data s ready) i.val := by
  let a := k.val * chunk p
  let b := (k.val+1) * chunk p
  have step : b = a + chunk p := Nat.succ_mul _ _
  have le : b ≤ units p := by
    rw [← (partition p).1]
    exact Nat.mul_le_mul_right _ k.isLt
  have va := pos_val p a (by omega)
  have vb := pos_val p b le
  have size := pos_val p (units p) le_rfl
  obtain ⟨last,full⟩ := ready.2.1.choose_spec
  obtain ⟨after,front,_,pre,_,allBytes,frontLen⟩ :=
    cuts H p r.initial data s 0#usize (pos b) (pos (units p))
      (Nat.zero_le _) (by omega) _ _ full
  obtain ⟨mid,left,part,first,second,frontBytes,leftLen⟩ :=
    cuts H p r.initial data s 0#usize (pos a) (pos b)
      (Nat.zero_le _) (by omega) _ _ pre
  specialize frontLen ready.1
  specialize leftLen ready.1
  change left.val.length = ((pos a).val - 0) * stride p at leftLen
  change front.val.length = ((pos b).val - 0) * stride p at frontLen
  rw [va,Nat.sub_zero] at leftLen
  rw [vb,Nat.sub_zero,step,Nat.add_mul,frontBytes,List.length_append,leftLen] at frontLen
  have len : part.val.length = width p := Nat.add_left_cancel frontLen
  have replay : transfer H p data s a b mid (r.scratch k) := by
    have h := ready.2.2 k left mid first
    split at h
    · exact h
    rename_i outside
    obtain ⟨eq,hi⟩ := not_or.mp outside
    have lower : 2048 ≤ (pos a).val := va.symm ▸ Nat.le_of_not_lt hi
    have e := not_not.mp eq
    subst p
    exact fun o w hw => ClientHash.V2.ClientProof.Interval.foldedIndependent (host H) (fast H)
      mid (r.scratch k) data s (pos a) (pos b) o w h lower hw
  obtain ⟨final,hf⟩ := replay _ _ second
  refine ⟨part,final,hf,len,?_⟩
  intro l i atByte
  change a * stride p + l.val = i.val at atByte
  dsimp only [whole,readByte]
  rw [allBytes,frontBytes,List.append_assoc,← atByte,← leftLen,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left (by rw [len]; exact l.isLt)]

def sweepJob (h : Ready H r data s) : Sweep p where
  sequential i := readByte (whole H r data s h) i.val
  part k l := readByte (exactTicket H r data s h k).choose l.val
  same k := (exactTicket H r data s h k).choose_spec.choose_spec.2.2

theorem deliver (h : Ready H r data s) (order : Order p) :
    Coordinator.slice (order.done.foldl (write (sweepJob H r data s h)) order.previous) =
      (whole H r data s h).deref := by
  rw [sweep]
  have m := pos_val p (units p) le_rfl
  obtain ⟨last,full⟩ := h.2.1.choose_spec
  obtain ⟨_,front,_,pre,_,_,n⟩ := cuts H p r.initial data s 0#usize (pos (units p))
    (pos (units p)) (Nat.zero_le _) le_rfl _ _ full
  specialize n h.1
  rw [full,Result.ok.injEq] at pre
  have eq := core.result.Result.Ok.inj (congrArg Prod.fst pre)
  change whole H r data s h = front at eq
  subst front
  have len : (whole H r data s h).val.length = 262144 := by
    change _ = ((pos (units p)).val - 0) * stride p at n
    rw [n,m,Nat.sub_zero]
    cases p <;> decide
  apply (Slice.eq_iff _ _).mpr
  simp only [Coordinator.slice,Slice.from_val,alloc.vec.Vec.deref]
  apply List.ext_getElem
  · rw [List.length_ofFn,len]
  intro k hk h'
  rw [List.getElem_ofFn]
  apply UScalar.val_eq_imp
  simp only [sweepJob,readByte,UScalar.ofNatCore_val_eq,List.getElem?_eq_getElem h',
    Option.getD_some,ProverRefine2.byte_val]

#print axioms exactTicket
#print axioms deliver
end V2.ClientProof.Dispatch
