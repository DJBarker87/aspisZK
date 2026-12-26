import PlanLoop13
import Output
namespace V2.KeysProof.R13.Split
open Aeneas Aeneas.Std Result AspisPlan13
open V2.ClientProof.Interval (inc number more ended returned)
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option linter.concreteInstances false

abbrev Pick (T : Type) := core.ops.function.FnMut T Usize (core.result.Result Usize String)

def Available (notes : Notes) (fee : U32) (index : Usize → Note) (i : Usize) :=
  ∃ cm v, Slice.index_usize notes i = .ok (cm,v) ∧ fee.val < v.val ∧ index i = ⟨cm,v.val⟩

/-- Indexed reads in the translated planner determine the only notes
that enter the selection. The default is unreachable on a successful read. -/
def indexed (notes : Notes) (i : Usize) : Note :=
  let n := notes.val[i.val]?.getD ("",0#u32)
  ⟨n.1,n.2.val⟩

theorem indexed_read (notes : Notes) (i : Usize) (cm : String) (x : U32)
    (ok : Slice.index_usize notes i = .ok (cm,x)) : indexed notes i = ⟨cm,x.val⟩ := by
  unfold Slice.index_usize at ok
  unfold indexed
  cases e : notes.val[i.val]? <;> simp [e] at ok ⊢
  subst_vars
  exact ⟨rfl,rfl⟩

#print axioms indexed_read
variable [Lib13] {T : Type} (draw : Pick T) (notes : Notes) (fee : U32) (k : Usize)

def Swap : Prop := ∀ (a b : Indices) (pos i : Usize),
  Lib13.swap_remove alloc.alloc.Global a pos = .ok (i,b) → a.val.Perm (i :: b.val)

omit [Lib13] in
private theorem sat (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  change (BitVec.ofNat 64 (max 0 (a.val - b.val))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.max_eq_right (Nat.zero_le _), Nat.mod_eq_of_lt]
  have : a.val < 2^64 := by scalar_tac
  omega

omit [Lib13] in
private theorem pushed {α : Type} (v w : alloc.vec.Vec α) (i : α)
    (h : alloc.vec.Vec.push v i = .ok w) : w.val = v.val ++ [i] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · rw [← Result.ok_injective h]
    simp [alloc.vec.Vec.from_val]
  simp at h

/-- The candidate loop can choose any position. The success branch still
removes exactly one entry, even for a non-uniform draw. -/
theorem selection (swap : Swap) (index : Usize → Note) (target : Nat)
    (j : Usize) (below final : T) (free chosen result : Indices) (need rem left : U64)
    (m : Nat) (steps : j.val + m = k.val) (count : chosen.val.length = j.val)
    (valid : ∀ i ∈ free.val, Available notes fee index i)
    (due : need.val = target - total fee.val (chosen.val.map index))
    (last : j = k → (chosen.val ≠ [] ∧ rem.val =
      target - total fee.val (chosen.val.map index).dropLast) ∨ rem = 0#u64)
    (ok : plan_split_loop2 draw ⟨j,k⟩ notes fee below k free chosen need rem =
        .ok (final,result,left,none)) :
    result.val.length = k.val ∧
      (∃ unused, (chosen.val ++ free.val).Perm (result.val ++ unused)) ∧
      ((result.val ≠ [] ∧ left.val = target - total fee.val (result.val.map index).dropLast) ∨
        left = 0#u64) := by
  induction m generalizing j below free chosen need rem with
  | zero =>
    have eq := UScalar.val_eq_imp j k (by omega)
    subst j
    unfold plan_split_loop2 at ok
    rw [loop.eq_1] at ok
    simp only [plan_split_loop2.body, ended, uncurry, bind_ok, Result.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨_,r,h,_⟩ := ok
    subst result
    subst left
    exact ⟨count,⟨free.val,.refl _⟩,last rfl⟩
  | succ m ih =>
    have lt : j.val < k.val := by omega
    have plus := number j k lt
    unfold plan_split_loop2 at ok
    rw [loop.eq_1] at ok
    obtain ⟨cf,hcf,ok⟩ := returned ok
    simp only [plan_split_loop2.body,more j k lt, bind_ok,uncurry,lift] at hcf
    obtain ⟨cands,_,hcf⟩ := returned hcf
    obtain ⟨empty,_,hcf⟩ := returned hcf
    split at hcf
    · obtain ⟨_,_,hcf⟩ := returned hcf
      rw [← Result.ok_injective hcf] at ok
      simp at ok
    obtain ⟨⟨ans,below'⟩,_,hcf⟩ := returned hcf
    cases ans with
    | Err e =>
      rw [← Result.ok_injective hcf] at ok
      simp at ok
    | Ok rank =>
      obtain ⟨pos,_,hcf⟩ := returned hcf
      obtain ⟨⟨i,free'⟩,sw,hcf⟩ := returned hcf
      have perm := swap _ _ _ _ sw
      obtain ⟨cm,v,read,u,idx⟩ := valid i (perm.symm.subset (by simp))
      obtain ⟨c,capEq,vc,_⟩ := capacity notes fee i cm v read u
      have amount : room fee.val (index i) = c.val := by rw [idx]; simp only [room]; omega
      simp only [uncurry] at hcf
      have e : (if Usize.wrapping_add j 1#usize = k then Result.ok need else Result.ok rem) =
          Result.ok (if inc j = k then need else rem) := by unfold inc; split <;> rfl
      rw [e,bind_ok,capEq,bind_ok] at hcf
      obtain ⟨chosen',pc,hcf⟩ := returned hcf
      have w := pushed _ _ _ pc
      rw [← Result.ok_injective hcf] at ok
      have count' : chosen'.val.length = (inc j).val := by simp [w,plus,count]
      have valid' : ∀ a ∈ free'.val, Available notes fee index a :=
        fun a ha => valid a (perm.symm.subset (by simp [ha]))
      have due' : (core.num.U64.saturating_sub need c).val =
          target - total fee.val (chosen'.val.map index) := by
        simp [sat,w,total,amount,due,Nat.sub_sub]
      have last' : inc j = k → (chosen'.val ≠ [] ∧ (if inc j = k then need else rem).val =
          target - total fee.val (chosen'.val.map index).dropLast) ∨
          (if inc j = k then need else rem) = 0#u64 := by
        intro eq
        left
        simp [w,eq,due]
      obtain ⟨size,⟨unused,per⟩,remaining⟩ :=
        ih (inc j) below' free' chosen' _ _ (by omega) count' valid' due' last' ok
      refine ⟨size,⟨unused, ?_⟩,remaining⟩
      apply List.Perm.trans _ per
      rw [w,List.append_assoc]
      exact perm.append_left _
omit [Lib13] in
theorem eligible (index : Usize → Note)
    (lookup : ∀ i cm v, Slice.index_usize notes i = .ok (cm,v) → index i = ⟨cm,v.val⟩)
    (j top : Usize) (m : Nat) (steps : j.val + m = top.val)
    (before result : Indices) (caps sums : alloc.vec.Vec U64)
    (small : ∀ i ∈ before.val, i.val < j.val)
    (unique : before.val.Nodup)
    (valid : ∀ i ∈ before.val, Available notes fee index i)
    (ok : plan_split_loop0 ⟨j,top⟩ notes fee before caps = .ok (result,sums)) :
    result.val.Nodup ∧ ∀ i ∈ result.val, Available notes fee index i := by
  induction m generalizing j before caps with
  | zero =>
    have e := UScalar.val_eq_imp j top (by omega)
    subst j
    unfold plan_split_loop0 at ok
    rw [loop.eq_1] at ok
    simp only [plan_split_loop0.body, ended, uncurry, bind_ok, Result.ok.injEq, Prod.mk.injEq] at ok
    rw [← ok.1]
    exact ⟨unique,valid⟩
  | succ m ih =>
    have lt : j.val < top.val := by omega
    have plus := number j top lt
    have small' : ∀ i ∈ before.val, i.val < (inc j).val := fun i hi => by
      have := small i hi
      omega
    unfold plan_split_loop0 at ok
    rw [loop.eq_1] at ok
    obtain ⟨cf,h,ok⟩ := returned ok
    simp only [plan_split_loop0.body, more j top lt, bind_ok, uncurry] at h
    obtain ⟨⟨cm,v⟩,read,h⟩ := returned h
    simp only [uncurry] at h
    split at h
    · rename_i good
      obtain ⟨b,push,h⟩ := returned h
      obtain ⟨_,_,h⟩ := returned h
      obtain ⟨c,_,h⟩ := returned h
      rw [← Result.ok_injective h] at ok
      have e := pushed _ _ _ push
      refine ih (inc j) (by omega) b c ?_ ?_ ?_ ok
      · rw [e]
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact small' i hi
        have := List.mem_singleton.mp hi
        subst i
        omega
      · rw [e,List.nodup_append]
        exact ⟨unique, by simp, by simp; exact fun i hi => Nat.ne_of_lt (small i hi)⟩
      · rw [e]
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact valid i hi
        rw [List.mem_singleton.mp hi]
        exact ⟨cm,v,read,good,lookup j cm v read⟩
    · rw [← Result.ok_injective h] at ok
      exact ih (inc j) (by omega) before caps small' unique valid ok

#print axioms eligible
#print axioms selection
end V2.KeysProof.R13.Split
