import CompilerRowValueTerminal22
import ValueRawLoop12
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- Position of bit `k` of value `j` in the auxiliary block (rows `2j`, `2j+1`, `2j xor 12`). -/
def valueBitPos22 (base k : Nat) : Nat :=
  16*(if k<10 then base else if k<20 then base+1 else base ^^^ 12)+k%10

theorem u32_shr_val22 (x bit : U32) (hb : bit.val<32) : (U32.wrapping_shr x bit).val=x.val >>> bit.val := by
  have hmod : bit.val % 32=bit.val := Nat.mod_eq_of_lt hb
  have hbv : (U32.wrapping_shr x bit).bv=x.bv.ushiftRight bit.val := by
    show (UScalar.wrapping_shr x bit).bv=_
    unfold UScalar.wrapping_shr
    simp only [UScalarTy.numBits,UScalarTy.U32_numBits_eq,hmod]
  show (U32.wrapping_shr x bit).bv.toNat=x.bv.toNat >>> bit.val
  rw [hbv]
  show (x.bv >>> bit.val).toNat=_
  rw [BitVec.toNat_ushiftRight]

theorem valueBitPos22_inj (base : Nat) (hb : base=0 ∨ base=2 ∨ base=4) :
    ∀ k, k<30 → ∀ k', k'<30 → valueBitPos22 base k=valueBitPos22 base k' → k=k' := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem valueBitPos22_lt (base : Nat) (hb : base=0 ∨ base=2 ∨ base=4) (k : Nat) (hk : k<30) :
    valueBitPos22 base k<256 := by
  rcases hb with rfl | rfl | rfl <;> revert k <;> decide

theorem value_bits_inner22 (platform : I1.PlatformWord64) (block : Aeneas.Std.Array U32 256#usize) raw base
    (bit0 : U32) out (hb : base=0#usize ∨ base=2#usize ∨ base=4#usize) (h0 : bit0.val≤30)
    (h : write_value_block_loop0_loop0 block raw base bit0=ok out) :
    (∀ k, bit0.val≤k → k<30 → (out[valueBitPos22 base.val k]!).val=(raw.val >>> k) &&& 1) ∧
    (∀ i, (∀ k, bit0.val≤k → k<30 → valueBitPos22 base.val k≠i) → out[i]! = block[i]!) := by
  have hbn : base.val=0 ∨ base.val=2 ∨ base.val=4 := by
    rcases hb with h | h | h <;> simp [h]
  apply I1.loop_return_invariant
    (fun s => write_value_block_loop0_loop0.body raw base s.1 s.2)
    (fun s => bit0.val≤s.2.val ∧ s.2.val≤30 ∧
      (∀ k, bit0.val≤k → k<s.2.val → (s.1[valueBitPos22 base.val k]!).val=(raw.val >>> k) &&& 1) ∧
      (∀ i, (∀ k, bit0.val≤k → k<s.2.val → valueBitPos22 base.val k≠i) → s.1[i]! = block[i]!))
    (fun b => (∀ k, bit0.val≤k → k<30 → (b[valueBitPos22 base.val k]!).val=(raw.val >>> k) &&& 1) ∧
      (∀ i, (∀ k, bit0.val≤k → k<30 → valueBitPos22 base.val k≠i) → b[i]! = block[i]!))
    ?_ (block,bit0) ⟨le_refl _,h0,by intro k hk hk2; simp only at hk2; omega,by intro i _; rfl⟩ out h
  rintro ⟨b,i⟩ ⟨hlo,hhi,hbits,hframe⟩ cf hh
  dsimp only at hlo hhi hbits hframe
  unfold write_value_block_loop0_loop0.body at hh
  split at hh
  · rename_i hit
    have hi30 : i.val<30 := hit
    obtain ⟨row,hr,hh⟩ := I1.bind_returns _ _ _ hh
    have hrow : row.val=(if i.val<10 then base.val else if i.val<20 then base.val+1 else base.val ^^^ 12) := by
      split at hr
      · rename_i hlt
        cases Result.ok_injective hr
        have h10 : i.val<10 := hlt
        simp [h10]
      · rename_i hlt
        have h10 : ¬ i.val<10 := hlt
        split at hr
        · rename_i hlt2
          have h20 : i.val<20 := hlt2
          have hadd := wrap_add_small platform base 1#usize (by rcases hbn with h | h | h <;> simp [h])
          cases Result.ok_injective hr
          simp only [h10,h20,hadd]
          simp
        · rename_i hlt2
          have h20 : ¬ i.val<20 := hlt2
          cases Result.ok_injective hr
          simp only [h10,h20,UScalar.val_xor]
          simp
    have hrow16 : row.val<16 := by
      rw [hrow]
      rcases hbn with h | h | h <;> rw [h] <;> split_ifs <;> decide
    try simp only [lift,bind_ok] at hh
    obtain ⟨col,hcol,hh⟩ := I1.bind_returns _ _ _ hh
    have rs := UScalar.rem_spec i (y := 10#u32) (by decide : (10#u32).val ≠ 0)
    rw [hcol] at rs
    have cv : col.val=i.val%10 := (Aeneas.Std.WP.spec_ok col).mp rs
    have cast : (UScalar.cast .Usize col).val=col.val := by
      simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
      rw [Nat.mod_eq_of_lt (by omega)]
    try simp only [lift,bind_ok] at hh
    obtain ⟨b',hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have mul := wrap_mul_small platform row 16#usize (by simp; omega)
    have add := wrap_add_small platform (Usize.wrapping_mul row 16#usize) (UScalar.cast .Usize col)
      (by rw [mul,cast]; change row.val*16+col.val<65536; omega)
    have hpos : (Usize.wrapping_add (Usize.wrapping_mul row 16#usize) (UScalar.cast .Usize col)).val=
        valueBitPos22 base.val i.val := by
      rw [add,mul,cast]
      change row.val*16+col.val=_
      unfold valueBitPos22
      rw [hrow,cv,Nat.mul_comm]
    have hn : (U32.wrapping_add i 1#u32).val=i.val+1 := by
      rw [U32.wrapping_add_val_eq]
      apply Nat.mod_eq_of_lt
      have h32 : (2:Nat)^U32.numBits=4294967296 := by simp [U32.numBits,UScalarTy.U32_numBits_eq]
      have h1 : (1#u32).val=1 := rfl
      first | omega | (simp [U32.size,UScalarTy.numBits]; omega)
    have hshr := u32_shr_val22 raw i (by omega)
    dsimp only
    refine ⟨?_,?_,?_,?_⟩
    · show bit0.val ≤ (U32.wrapping_add i 1#u32).val
      rw [hn]; omega
    · show (U32.wrapping_add i 1#u32).val ≤ 30
      rw [hn]; omega
    · intro k hk hk2
      change k < (U32.wrapping_add i 1#u32).val at hk2
      rw [hn] at hk2
      by_cases hki : k=i.val
      · subst hki
        rw [← hpos,I2.update_read_written b b' _ _ (by simpa [Array.length] using (by rw [hpos]; exact valueBitPos22_lt _ hbn _ hi30 : (Usize.wrapping_add (Usize.wrapping_mul row 16#usize) (UScalar.cast .Usize col)).val<256)) hu]
        rw [UScalar.val_and,hshr]
        rfl
      · have hk3 : k < i.val := by omega
        have hne : (Usize.wrapping_add (Usize.wrapping_mul row 16#usize) (UScalar.cast .Usize col)).val≠valueBitPos22 base.val k := by
          rw [hpos]
          intro he
          exact hki (valueBitPos22_inj _ hbn _ hi30 _ (by omega) he).symm
        rw [I2.update_read_frame b b' _ _ _ hne hu]
        exact hbits k hk hk3
    · intro idx hidx
      have hidx' : ∀ k, bit0.val ≤ k → k < i.val+1 → valueBitPos22 base.val k ≠ idx := by
        intro k hk hk2
        exact hidx k hk (by change k < (U32.wrapping_add i 1#u32).val; rw [hn]; exact hk2)
      have hne : (Usize.wrapping_add (Usize.wrapping_mul row 16#usize) (UScalar.cast .Usize col)).val≠idx := by
        rw [hpos]
        exact hidx' i.val hlo (by omega)
      rw [I2.update_read_frame b b' _ _ _ hne hu]
      exact hframe idx (fun k hk hk2 => hidx' k hk (by omega))
  · rename_i hit
    cases Result.ok_injective hh
    dsimp only
    have hi : i.val=30 := by
      have : ¬ i.val<30 := by exact hit
      omega
    refine ⟨?_,?_⟩
    · intro k hk hk2
      exact hbits k hk (by omega)
    · intro idx hidx
      exact hframe idx (fun k hk hk2 => hidx k hk (by omega))


set_option maxRecDepth 16384 in
theorem valueBitPos22_distinct : ∀ j, j<3 → ∀ j', j'<3 → j≠j' → ∀ k, k<30 → ∀ k', k'<30 →
    valueBitPos22 (2*j) k≠valueBitPos22 (2*j') k' := by decide

set_option maxRecDepth 16384 in
theorem valueBitPos22_special : ∀ j, j<3 → ∀ j', j'<3 → ∀ k, k<30 → valueBitPos22 (2*j) k≠32*j'+10 := by decide

theorem value_bits_outer22 (platform : I1.PlatformWord64) (values : Aeneas.Std.Array U32 3#usize)
    (block out : Aeneas.Std.Array U32 256#usize)
    (h : write_value_block_loop0 values block 0#usize=ok out) :
    (∀ j k, j<3 → k<30 → (out[valueBitPos22 (2*j) k]!).val=(values[j]!.val >>> k) &&& 1) ∧
    (∀ j, j<3 → out[32*j+10]! = values[j]!) ∧
    (∀ idx, (∀ j k, j<3 → k<30 → valueBitPos22 (2*j) k≠idx) → (∀ j, j<3 → 32*j+10≠idx) → out[idx]! = block[idx]!) := by
  apply I1.loop_return_invariant
    (fun s => write_value_block_loop0.body values s.1 s.2)
    (fun s => s.2.val≤3 ∧
      (∀ j k, j<s.2.val → k<30 → (s.1[valueBitPos22 (2*j) k]!).val=(values[j]!.val >>> k) &&& 1) ∧
      (∀ j, j<s.2.val → s.1[32*j+10]! = values[j]!) ∧
      (∀ idx, (∀ j k, j<s.2.val → k<30 → valueBitPos22 (2*j) k≠idx) → (∀ j, j<s.2.val → 32*j+10≠idx) →
        s.1[idx]! = block[idx]!))
    (fun b => (∀ j k, j<3 → k<30 → (b[valueBitPos22 (2*j) k]!).val=(values[j]!.val >>> k) &&& 1) ∧
      (∀ j, j<3 → b[32*j+10]! = values[j]!) ∧
      (∀ idx, (∀ j k, j<3 → k<30 → valueBitPos22 (2*j) k≠idx) → (∀ j, j<3 → 32*j+10≠idx) → b[idx]! = block[idx]!))
    ?_ (block,0#usize) ⟨by simp,by intro j k hj; simp at hj,by intro j hj; simp at hj,by intro idx _ _; rfl⟩ out h
  rintro ⟨b,i⟩ ⟨hj0,hbits,hspec,hframe⟩ cf hh
  dsimp only at hj0 hbits hspec hframe
  unfold write_value_block_loop0.body at hh
  split at hh
  · rename_i hit
    change i.val<3 at hit
    obtain ⟨raw,hr,hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift,bind_ok] at hh
    obtain ⟨bits,hbl,hh⟩ := I1.bind_returns _ _ _ hh
    try simp only [lift,bind_ok] at hh
    obtain ⟨b',hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have bv : (Usize.wrapping_mul 2#usize i).val=2*i.val := by
      rw [wrap_mul_small platform 2#usize i (by simp; omega)]
      rfl
    have bc : Usize.wrapping_mul 2#usize i=0#usize ∨ Usize.wrapping_mul 2#usize i=2#usize ∨ Usize.wrapping_mul 2#usize i=4#usize := by
      have options : 2*i.val=0 ∨ 2*i.val=2 ∨ 2*i.val=4 := by omega
      rcases options with he | he | he
      · left; apply UScalar.eq_of_val_eq; rw [bv]; exact he
      · right; left; apply UScalar.eq_of_val_eq; rw [bv]; exact he
      · right; right; apply UScalar.eq_of_val_eq; rw [bv]; exact he
    have mul := wrap_mul_small platform (Usize.wrapping_mul 2#usize i) 16#usize (by rw [bv]; simp; omega)
    have add := wrap_add_small platform (Usize.wrapping_mul (Usize.wrapping_mul 2#usize i) 16#usize) 10#usize
      (by rw [mul,bv]; simp; omega)
    have addr : (Usize.wrapping_add (Usize.wrapping_mul (Usize.wrapping_mul 2#usize i) 16#usize) 10#usize).val=32*i.val+10 := by
      rw [add,mul,bv]
      change 2*i.val*16+10=32*i.val+10
      omega
    have step := wrap_add_small platform i 1#usize (by simp; omega)
    have eraw : raw=values[i.val]! := index_read values i raw hr
    obtain ⟨ibits,iframe⟩ := value_bits_inner22 platform b raw (Usize.wrapping_mul 2#usize i) 0#u32 bits bc (by simp) hbl
    rw [bv] at ibits iframe
    rw [eraw] at ibits
    have hlt : 32*i.val+10<256 := by omega
    have wr := update_read_written bits b' _ raw (by rw [addr]; simpa [Array.length] using hlt) hu
    rw [addr] at wr
    have fr (idx : Nat) (hne : 32*i.val+10 ≠ idx) := update_read_frame bits b' _ raw idx (by rw [addr]; exact hne) hu
    have hn : (Usize.wrapping_add i 1#usize).val=i.val+1 := step
    dsimp only
    refine ⟨?_,?_,?_,?_⟩
    · show (Usize.wrapping_add i 1#usize).val ≤ 3
      rw [hn]; omega
    · intro j k hj hk
      change j < (Usize.wrapping_add i 1#usize).val at hj
      rw [hn] at hj
      have hne : 32*i.val+10 ≠ valueBitPos22 (2*j) k := fun he => valueBitPos22_special j (by omega) i.val (by omega) k hk he.symm
      rw [fr _ hne]
      by_cases hji : j=i.val
      · subst hji
        exact ibits k (by simp) hk
      · rw [iframe _ (fun k' _ hk' => valueBitPos22_distinct i.val (by omega) j (by omega) (Ne.symm hji) k' hk' k hk)]
        exact hbits j k (by omega) hk
    · intro j hj
      change j < (Usize.wrapping_add i 1#usize).val at hj
      rw [hn] at hj
      by_cases hji : j=i.val
      · subst hji
        rw [wr,eraw]
      · have hne : 32*i.val+10 ≠ 32*j+10 := by omega
        rw [fr _ hne,iframe _ (fun k' _ hk' he => valueBitPos22_special i.val (by omega) j (by omega) k' hk' he)]
        exact hspec j (by omega)
    · intro idx hid1 hid2
      change ∀ j k, j < (Usize.wrapping_add i 1#usize).val → k < 30 → _ at hid1
      change ∀ j, j < (Usize.wrapping_add i 1#usize).val → _ at hid2
      rw [hn] at hid1 hid2
      have hne : 32*i.val+10 ≠ idx := hid2 i.val (by omega)
      rw [fr _ hne,iframe _ (fun k' _ hk' => hid1 i.val k' (by omega) hk')]
      exact hframe idx (fun j k hj hk => hid1 j k (by omega) hk) (fun j hj => hid2 j (by omega))
  · rename_i hit
    cases Result.ok_injective hh
    dsimp only
    have endi : i.val=3 := by change ¬i.val<3 at hit; omega
    refine ⟨fun j k hj hk => hbits j k (by omega) hk,fun j hj => hspec j (by omega),fun idx h1 h2 => hframe idx (fun j k hj hk => h1 j k (by omega) hk) (fun j hj => h2 j (by omega))⟩

#print axioms value_bits_inner22
#print axioms value_bits_outer22
end I2
