import ValueBitsFrame12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem value_raw_loop12 (platform : I1.PlatformWord64) values block out
    (h : write_value_block_loop0 values block 0#usize = ok out) :
    ∀ k, k < 3 → out[32*k+10]! = values[k]! := by
  apply I1.loop_return_invariant
    (fun s => write_value_block_loop0.body values s.1 s.2)
    (fun s => s.2.val ≤ 3 ∧ ∀ k, k < s.2.val → s.1[32*k+10]! = values[k]!)
    (fun b => ∀ k, k < 3 → b[32*k+10]! = values[k]!)
    ?_ (block,0#usize) ⟨by simp,by intro k hk; simp at hk⟩ out h
  rintro ⟨b,i⟩ ⟨hi,old⟩ cf hh
  dsimp only at hi old
  unfold write_value_block_loop0.body at hh
  split at hh
  · rename_i hit
    change i.val < 3 at hit
    obtain ⟨raw,hr,hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift,bind_ok] at hh
    obtain ⟨bits,hbits,hh⟩ := I1.bind_returns _ _ _ hh
    try simp only [lift,bind_ok] at hh
    obtain ⟨b',hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have bv : (Usize.wrapping_mul 2#usize i).val = 2*i.val := by
      rw [wrap_mul_small platform 2#usize i (by simp; omega)]
      rfl
    have bc : Usize.wrapping_mul 2#usize i = 0#usize ∨ Usize.wrapping_mul 2#usize i = 2#usize ∨ Usize.wrapping_mul 2#usize i = 4#usize := by
      have options : 2*i.val=0 ∨ 2*i.val=2 ∨ 2*i.val=4 := by omega
      rcases options with he | he | he
      · left; apply UScalar.eq_of_val_eq; rw [bv]; exact he
      · right; left; apply UScalar.eq_of_val_eq; rw [bv]; exact he
      · right; right; apply UScalar.eq_of_val_eq; rw [bv]; exact he
    have mul := wrap_mul_small platform (Usize.wrapping_mul 2#usize i) 16#usize (by rw [bv]; simp; omega)
    have add := wrap_add_small platform (Usize.wrapping_mul (Usize.wrapping_mul 2#usize i) 16#usize) 10#usize (by rw [mul,bv]; simp; omega)
    have addr : (Usize.wrapping_add (Usize.wrapping_mul (Usize.wrapping_mul 2#usize i) 16#usize) 10#usize).val = 32*i.val+10 := by
      rw [add,mul,bv]
      change 2*i.val*16+10=32*i.val+10
      omega
    have step := wrap_add_small platform i 1#usize (by simp; omega)
    refine ⟨by rw [step]; change i.val+1 ≤ 3; omega,?_⟩
    intro k hk
    rw [step] at hk
    change k < i.val+1 at hk
    by_cases he : k=i.val
    · subst k
      have read := update_read_written bits b' _ raw (by rw [addr]; simpa [Array.length] using (show 32*i.val+10<256 by omega)) hu
      rw [addr] at read
      exact read.trans (index_read _ _ _ hr)
    · have frame := value_bits_frame12 platform b raw (Usize.wrapping_mul 2#usize i) 0#u32 bits (32*k+10) bc (by omega) hbits
      have update := update_read_frame bits b' _ raw (32*k+10) (by rw [addr]; omega) hu
      exact update.trans (frame.trans (old k (by omega)))
  · cases Result.ok_injective hh
    intro k hk
    have endi : i.val=3 := by change ¬i.val<3 at *; omega
    exact old k (by omega)

#print axioms value_raw_loop12
end I2
