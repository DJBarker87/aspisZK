import CompilerRowValueBits22
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

set_option maxRecDepth 16384 in
theorem valueBitPos22_not_conservation : ∀ j, j<3 → ∀ k, k<30 →
    valueBitPos22 (2*j) k≠96 ∧ valueBitPos22 (2*j) k≠97 ∧ valueBitPos22 (2*j) k≠98 ∧
    valueBitPos22 (2*j) k≠112 ∧ valueBitPos22 (2*j) k≠113 := by decide

set_option maxRecDepth 16384 in
theorem value_zero_free_a22 : ∀ j, j<3 →
    (∀ j', j'<3 → ∀ k, k<30 → valueBitPos22 (2*j') k≠16*(2*j+1)+10) ∧
    (∀ j', j'<3 → ∀ k, k<30 → valueBitPos22 (2*j') k≠16*((2*j) ^^^ 12)+10) := by decide

set_option maxRecDepth 16384 in
theorem value_zero_free_b22 : ∀ j, j<3 →
    (∀ j', j'<3 → 32*j'+10≠16*(2*j+1)+10) ∧ (∀ j', j'<3 → 32*j'+10≠16*((2*j) ^^^ 12)+10) := by decide

set_option maxRecDepth 16384 in
theorem value_zero_free_c22 : ∀ j, j<3 →
    (16*(2*j+1)+10≠96 ∧ 16*(2*j+1)+10≠97 ∧ 16*(2*j+1)+10≠98 ∧ 16*(2*j+1)+10≠112 ∧ 16*(2*j+1)+10≠113) ∧
    (16*((2*j) ^^^ 12)+10≠96 ∧ 16*((2*j) ^^^ 12)+10≠97 ∧ 16*((2*j) ^^^ 12)+10≠98 ∧
      16*((2*j) ^^^ 12)+10≠112 ∧ 16*((2*j) ^^^ 12)+10≠113) ∧
    16*(2*j+1)+10<256 ∧ 16*((2*j) ^^^ 12)+10<256 := by decide

theorem repeat_zero22 (idx : Nat) (h : idx<256) : (Aeneas.Std.Array.repeat 256#usize 0#u32)[idx]! = 0#u32 := by
  simp only [Array.getElem!_Nat_eq,Array.repeat_val,show (256#usize).val=256 from rfl,List.getElem!_replicate,h,↓reduceIte]

/-- Cell contents of the emitted value block: bit cells, raw cells, and the zero cells of the
`succ` and `xor12` rows in column 10. -/
theorem value_block_range22 (platform : I1.PlatformWord64) (values : Aeneas.Std.Array U32 3#usize) out
    (h : write_value_block values = ok out) :
    (∀ j k, j<3 → k<30 → (out[valueBitPos22 (2*j) k]!).val=(values[j]!.val >>> k) &&& 1) ∧
    (∀ j, j<3 → out[32*j+10]! = values[j]!) ∧
    (∀ j, j<3 → out[16*(2*j+1)+10]! = 0#u32 ∧ out[16*((2*j) ^^^ 12)+10]! = 0#u32) := by
  have mul6 : Usize.wrapping_mul 6#usize 16#usize = 96#usize := by
    apply UScalar.eq_of_val_eq
    rw [wrap_mul_small platform 6#usize 16#usize (by decide)]
    rfl
  have mul7 : Usize.wrapping_mul 7#usize 16#usize = 112#usize := by
    apply UScalar.eq_of_val_eq
    rw [wrap_mul_small platform 7#usize 16#usize (by decide)]
    rfl
  have add1 : Usize.wrapping_add 96#usize 1#usize = 97#usize := by
    apply UScalar.eq_of_val_eq
    rw [wrap_add_small platform 96#usize 1#usize (by decide)]
    rfl
  have add2 : Usize.wrapping_add 96#usize 2#usize = 98#usize := by
    apply UScalar.eq_of_val_eq
    rw [wrap_add_small platform 96#usize 2#usize (by decide)]
    rfl
  have add3 : Usize.wrapping_add 112#usize 1#usize = 113#usize := by
    apply UScalar.eq_of_val_eq
    rw [wrap_add_small platform 112#usize 1#usize (by decide)]
    rfl
  unfold write_value_block at h
  obtain ⟨block,hloop,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨hb1,hb2,hb3⟩ := value_bits_outer22 platform values (Aeneas.Std.Array.repeat 256#usize 0#u32) block hloop
  obtain ⟨v0,h0,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v1,h1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨part,hpart,h⟩ := I1.bind_returns _ _ _ h
  simp only [lift,bind_ok,mul6,mul7,add1,add2,add3] at h
  obtain ⟨b2,h96,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3,h97,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b4,h98,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b5,h112,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v2,h2,h⟩ := I1.bind_returns _ _ _ h
  try simp only [lift,bind_ok,mul6,mul7,add1,add2,add3] at h
  have reads j (hj : j < 256) : out[j]! =
      if (113:Nat)=j then v2 else if (112:Nat)=j then part else if (98:Nat)=j then part else
      if (97:Nat)=j then v1 else if (96:Nat)=j then v0 else block[j]! := by
    rw [update_read_if12 b5 out 113#usize v2 j (by simpa [Array.length] using hj) h,
      update_read_if12 b4 b5 112#usize part j (by simpa [Array.length] using hj) h112,
      update_read_if12 b3 b4 98#usize part j (by simpa [Array.length] using hj) h98,
      update_read_if12 b2 b3 97#usize v1 j (by simpa [Array.length] using hj) h97,
      update_read_if12 block b2 96#usize v0 j (by simpa [Array.length] using hj) h96]
    rfl
  have fin (idx : Nat) (hidx : idx<256) (n96 : idx≠96) (n97 : idx≠97) (n98 : idx≠98) (n112 : idx≠112) (n113 : idx≠113) :
      out[idx]! = block[idx]! := by
    rw [reads idx hidx]
    simp [Ne.symm n96,Ne.symm n97,Ne.symm n98,Ne.symm n112,Ne.symm n113]
  refine ⟨?_,?_,?_⟩
  · intro j k hj hk
    obtain ⟨a1,a2,a3,a4,a5⟩ := valueBitPos22_not_conservation j hj k hk
    rw [fin _ (valueBitPos22_lt _ (by omega) _ hk) a1 a2 a3 a4 a5]
    exact hb1 j k hj hk
  · intro j hj
    rw [fin _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hb2 j hj
  · intro j hj
    obtain ⟨f1,f2⟩ := value_zero_free_a22 j hj
    obtain ⟨f3,f4⟩ := value_zero_free_b22 j hj
    obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4,d5⟩,lt1,lt2⟩ := value_zero_free_c22 j hj
    refine ⟨?_,?_⟩
    · rw [fin _ lt1 c1 c2 c3 c4 c5,hb3 _ (fun j' k' hj' hk' => f1 j' hj' k' hk') (fun j' hj' => f3 j' hj')]
      rw [repeat_zero22 _ lt1]
    · rw [fin _ lt2 d1 d2 d3 d4 d5,hb3 _ (fun j' k' hj' hk' => f2 j' hj' k' hk') (fun j' hj' => f4 j' hj')]
      rw [repeat_zero22 _ lt2]

#print axioms value_block_range22
end I2
