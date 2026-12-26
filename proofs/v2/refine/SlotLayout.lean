import Enforced
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run

theorem slot_step (s a i z j : Usize)
    (step : slot_offset_loop.body s a i = Result.ok (.cont (z,j))) :
    slot_offset_loop s a i = slot_offset_loop s z j := by
  unfold slot_offset_loop
  rw [loop]
  simp only [step,bind_ok]

theorem slot_end (s a : Usize) : slot_offset_loop s a s = Result.ok a := by
  unfold slot_offset_loop
  rw [loop]
  simp only [slot_offset_loop.body,lt_irrefl,↓reduceIte,bind_ok]

theorem slot_addresses :
    slot_offset 0#usize = Result.ok 32440#usize ∧ slot_offset 1#usize = Result.ok 43544#usize ∧
    slot_offset 2#usize = Result.ok 54648#usize ∧ slot_offset 3#usize = Result.ok 64472#usize := by
  have base := nodes_start
  have plus (x y z : Usize) (e : x.val+y.val = z.val) : Usize.wrapping_add x y = z := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq,e,Nat.mod_eq_of_lt (UScalar.hSize z)]
  have times (x y z : Usize) (e : x.val*y.val = z.val) : Usize.wrapping_mul x y = z := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_mul_val_eq,e,Nat.mod_eq_of_lt (UScalar.hSize z)]
  have m := times 32#usize 347#usize 11104#usize (by simp)
  have k := times 32#usize 307#usize 9824#usize (by simp)
  have a (s : Usize) (h : 0#usize < s) :=
    slot_step s 32440#usize 0#usize 43544#usize 1#usize
      (by
          simp [slot_offset_loop.body,h,SLOT_NODES,Array.index_usize,bind_lift,m]
          constructor <;> apply plus <;> simp)
  have b (s : Usize) (h : 1#usize < s) :=
    slot_step s 43544#usize 1#usize 54648#usize 2#usize
      (by
          simp [slot_offset_loop.body,h,SLOT_NODES,Array.index_usize,bind_lift,m]
          constructor <;> apply plus <;> simp)
  have c := slot_step 3#usize 54648#usize 2#usize 64472#usize 3#usize
    (by
          simp [slot_offset_loop.body,SLOT_NODES,Array.index_usize,bind_lift,k]
          constructor <;> apply plus <;> simp)
  simp only [slot_offset,base,bind_ok,a 1#usize (by decide),a 2#usize (by decide),
    a 3#usize (by decide),b 2#usize (by decide),b 3#usize (by decide),c,slot_end,and_self]

theorem keys_done (x : RowKeys) :
    core.slice.iter.IteratorSliceIter.next (keyIter x 21) =
      Result.ok (none,keyIter x 21) := by
  simp [core.slice.iter.IteratorSliceIter.next,keyIter,x.property]

#print axioms slot_step
#print axioms slot_end
#print axioms slot_addresses
#print axioms keys_done
end
end V2.Refine
