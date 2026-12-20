import OpeningArea
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_format

open scoped Classical

def openWords (x : Bytes) (j : ℕ) :=
  wordsOK (slice x (928*j) 672) 672 ∧ wordsOK (slice x (928*j+736) 160) 160

def openSuffix (x : Bytes) (i : ℕ) := ∀ j, i ≤ j → j < 21 → openWords x j

theorem opening_scan_body (b : Slice U8) (len : b.val.length = 19488)
    (i : Usize) (hi : i.val < 21) :
    canonical_scan_f5_loop.body b (openRange i) = Result.ok
      (if openWords (bytes b.val) i.val then ControlFlow.cont (openRange (inc i))
       else ControlFlow.done (.Err .Parse)) := by
  obtain ⟨q,u,v,get,eu,ev,lu,lv,hu,hv⟩ := opening_slices b len i hi
  unfold openPos inc at get
  simp only [canonical_scan_f5_loop.body,next_opening i hi,Aeneas.Std.uncurry,opening_size,
    first_len,second_len,folded_len,bind_lift,bind_ok,get,
    usize_wrapping_add_eq 512#usize 160#usize 672#usize rfl,
    usize_wrapping_add_eq 672#usize 64#usize 736#usize rfl,
    usize_wrapping_add_eq 736#usize 160#usize 896#usize rfl,eu,ev,
    scan_canonical u _ lu (by decide),scan_canonical v _ lv (by decide),hu,hv,
    decide_eq_true_eq]
  by_cases a : wordsOK (slice (bytes b.val) (928*i.val) 672) 672
  · by_cases c : wordsOK (slice (bytes b.val) (928*i.val+736) 160) 160
    · rw [ite_eq_left a,ite_eq_left c,ite_eq_left (show openWords (bytes b.val) i.val from ⟨a,c⟩)]
    · rw [ite_eq_left a,ite_eq_right c,ite_eq_right (show ¬openWords (bytes b.val) i.val from fun e => c e.2)]
  · rw [ite_eq_right a,ite_eq_right (show ¬openWords (bytes b.val) i.val from fun e => a e.1)]

theorem opening_scan (b : Slice U8) (len : b.val.length = 19488)
    (i : Usize) (hi : i.val ≤ 21) :
    canonical_scan_f5_loop (openRange i) b =
      Result.ok (if openSuffix (bytes b.val) i.val then .Ok () else .Err .Parse) := by
  generalize hf : 21-i.val = fuel
  induction fuel generalizing i with
  | zero =>
    have e : i = 21#usize := UScalar.val_eq_imp _ _ (show i.val = 21 by omega)
    subst i
    have done : core.iter.range.IteratorRange.next core.iter.range.StepUsize (openRange 21#usize) =
        Result.ok (none,openRange 21#usize) := by
      simp [core.iter.range.IteratorRange.next,openRange,core.iter.range.StepUsize,
        core.iter.range.UScalarStep,core.cmp.PartialOrdUsize,core.cmp.impls.PartialOrdUsize.lt]
    have vac : openSuffix (bytes b.val) (21#usize).val := fun j lo up => (Nat.not_lt.mpr lo up).elim
    unfold canonical_scan_f5_loop
    rw [loop,ite_eq_left vac]
    simp only [canonical_scan_f5_loop.body,done,bind_ok,Aeneas.Std.uncurry]
  | succ fuel ih =>
    have lt : i.val < 21 := by omega
    have nxt := opening_inc i lt
    have tail := ih (inc i) (by omega) (by omega)
    have eq : openSuffix (bytes b.val) i.val ↔
        openWords (bytes b.val) i.val ∧ openSuffix (bytes b.val) (inc i).val := by
      constructor
      · intro ok
        exact ⟨ok _ le_rfl lt,fun j lo up => ok j (by omega) up⟩
      · rintro ⟨now,more⟩ j lo up
        by_cases e : j = i.val
        · exact e ▸ now
        exact more _ (by omega) up
    unfold canonical_scan_f5_loop at tail ⊢
    rw [loop,opening_scan_body b len i lt,eq]
    by_cases ok : openWords (bytes b.val) i.val
    · simp only [ok,true_and,↓reduceIte,bind_ok]; exact tail
    · simp only [ok,false_and,↓reduceIte,bind_ok]

#print axioms opening_scan_body
#print axioms opening_scan
end
end V2.Refine
