import Padding
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

theorem pad_two (a b : Slice U8) (n : ℕ) (len : a.val.length = 8*n) (len' : b.val.length = 8*n) :
    padding_pair_check_loop a b = Result.ok (paddingVerdict (zeroPad a.val ∧ zeroPad b.val)) := by
  induction n generalizing a b with
  | zero =>
    have stop : ¬ Slice.len a ≥ 8#usize := Nat.not_le.mpr (show a.val.length < 8 by omega)
    have z : zeroPad a.val := by simp [zeroPad, List.eq_nil_of_length_eq_zero (show a.val.length = 0 by omega)]
    have y : zeroPad b.val := by simp [zeroPad, List.eq_nil_of_length_eq_zero (show b.val.length = 0 by omega)]
    unfold padding_pair_check_loop
    rw [loop]
    simp only [padding_pair_check_loop.body,stop,↓reduceIte,bind_ok,paddingVerdict,z,y,and_self]
  | succ n ih =>
    have ha : 8 ≤ a.val.length := by omega
    have hb : 8 ≤ b.val.length := by omega
    have live : Slice.len a ≥ 8#usize := ha
    obtain ⟨t,et,vt⟩ := padding_tail a 8#usize ha
    obtain ⟨u,eu,vu⟩ := padding_tail b 8#usize hb
    have rec' := ih t u (by rw [vt,List.length_drop,UScalar.ofNatCore_val_eq]; omega)
      (by rw [vu,List.length_drop,UScalar.ofNatCore_val_eq]; omega)
    rw [vt,vu,UScalar.ofNatCore_val_eq] at rec'
    unfold padding_pair_check_loop at rec' ⊢
    rw [loop]
    dsimp only
    rw [padding_pair_check_loop.body]
    simp only [live,↓reduceIte,slice_at a 0#usize (by simp; omega),
      slice_at a 1#usize (by simp; omega),
      slice_at a 2#usize (by simp; omega),
      slice_at a 3#usize (by simp; omega),
      slice_at a 4#usize (by simp; omega),
      slice_at a 5#usize (by simp; omega),
      slice_at a 6#usize (by simp; omega),
      slice_at a 7#usize (by simp; omega),
      slice_at b 0#usize (by simp; omega),
      slice_at b 1#usize (by simp; omega),
      slice_at b 2#usize (by simp; omega),
      slice_at b 3#usize (by simp; omega),
      slice_at b 4#usize (by simp; omega),
      slice_at b 5#usize (by simp; omega),
      slice_at b 6#usize (by simp; omega),
      slice_at b 7#usize (by simp; omega),bind_ok,bind_lift,
      UScalar.ofNatCore_val_eq,bne_iff_ne,ne_eq,or_zero,
      et,eu,zero_split a.val ha,zero_split b.val hb]
    split
    · rename_i h
      rw [first_word a ha,first_word b hb] at h
      have ne : ¬ ((zeroPad (a.val.take 8) ∧ zeroPad (a.val.drop 8)) ∧
          (zeroPad (b.val.take 8) ∧ zeroPad (b.val.drop 8))) := fun e => h ⟨e.1.1,e.2.1⟩
      simp only [paddingVerdict,ne,↓reduceIte,bind_ok]
    · rename_i h
      rw [not_not,first_word a ha,first_word b hb] at h
      simp only [h.1,h.2,true_and,bind_ok]
      exact rec'

theorem padding (a b : Slice U8) (k : Usize) (len : a.val.length = b.val.length)
    (le : k.val ≤ a.val.length) (div : 8 ∣ a.val.length - k.val) :
    padding_check a k = Result.ok (paddingVerdict (zeroPad (a.val.drop k.val))) ∧
    padding_pair_check a b k =
      Result.ok (paddingVerdict (zeroPad (a.val.drop k.val) ∧ zeroPad (b.val.drop k.val))) := by
  obtain ⟨n,hn⟩ := div
  obtain ⟨t,et,vt⟩ := padding_tail a k le
  obtain ⟨u,eu,vu⟩ := padding_tail b k (by omega)
  have ht : t.val.length = 8*n := by rw [vt,List.length_drop,hn]
  have hu : u.val.length = 8*n := by rw [vu,List.length_drop,← len,hn]
  simp only [padding_check,padding_pair_check,et,eu,bind_ok,pad_one t n ht,pad_two t u n ht hu,vt,vu,and_self]

#print axioms pad_two
#print axioms padding
end
end V2.Refine
