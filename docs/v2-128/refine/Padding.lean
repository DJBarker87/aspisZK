import PaddingWord
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_r1_cost_probe.verifier
open scoped Classical

abbrev Verdict := core.result.Result Unit aspis_r1_cost_probe.verifier.Error
def paddingVerdict (p : Prop) : Verdict := if p then .Ok () else .Err .Parse

theorem first_word (a : Slice U8) (h : 8 ≤ a.val.length) :
    core.num.U64.from_le_bytes (Array.make 8#usize
      [atByte a 0,atByte a 1,atByte a 2,atByte a 3,
      atByte a 4,atByte a 5,atByte a 6,atByte a 7]) = 0#u64 ↔ zeroPad (a.val.take 8) := by
  have e : [atByte a 0,atByte a 1,atByte a 2,atByte a 3,
      atByte a 4,atByte a 5,atByte a 6,atByte a 7] = a.val.take 8 := by
    apply List.ext_getElem
    · simp [h]
    intro i hi hj
    have lt : i < 8 := by simpa using hi
    rw [List.getElem_take]
    have ib : i < a.val.length := by omega
    interval_cases i <;> simp [atByte,List.getElem?_eq_getElem ib]
  rw [word64_zero,zeroPad,List.length_take,Nat.min_eq_left h]
  simpa using congrArg (fun l => l = List.replicate 8 0#u8) e

theorem pad_one (a : Slice U8) (n : ℕ) (len : a.val.length = 8*n) :
    padding_check_loop a = Result.ok (paddingVerdict (zeroPad a.val)) := by
  induction n generalizing a with
  | zero =>
    have stop : ¬ Slice.len a ≥ 8#usize := Nat.not_le.mpr (show a.val.length < 8 by omega)
    have z : zeroPad a.val := by simp [zeroPad, List.eq_nil_of_length_eq_zero (show a.val.length = 0 by omega)]
    unfold padding_check_loop
    rw [loop]
    simp only [padding_check_loop.body,stop,↓reduceIte,bind_ok,paddingVerdict,z]
  | succ n ih =>
    have ha : 8 ≤ a.val.length := by omega
    have live : Slice.len a ≥ 8#usize := ha
    obtain ⟨t,et,vt⟩ := padding_tail a 8#usize ha
    have rec' := ih t (by rw [vt,List.length_drop,UScalar.ofNatCore_val_eq]; omega)
    rw [vt,UScalar.ofNatCore_val_eq] at rec'
    unfold padding_check_loop at rec' ⊢
    rw [loop,padding_check_loop.body]
    simp only [live,↓reduceIte,slice_at a 0#usize (by simp; omega),
      slice_at a 1#usize (by simp; omega),
      slice_at a 2#usize (by simp; omega),
      slice_at a 3#usize (by simp; omega),
      slice_at a 4#usize (by simp; omega),
      slice_at a 5#usize (by simp; omega),
      slice_at a 6#usize (by simp; omega),
      slice_at a 7#usize (by simp; omega),bind_ok,bind_lift,
      UScalar.ofNatCore_val_eq,bne_iff_ne,ne_eq,first_word a ha,et,zero_split a.val ha]
    by_cases h : zeroPad (a.val.take 8)
    · simp only [h,not_true_eq_false,↓reduceIte,true_and,bind_ok]
      exact rec'
    · simp only [h,paddingVerdict,not_false_eq_true,↓reduceIte,false_and,bind_ok]

#print axioms first_word
#print axioms pad_one
end
end V2.Refine
