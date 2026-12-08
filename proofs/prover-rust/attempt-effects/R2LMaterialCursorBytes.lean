import R2LMaterialSeedPrograms
import R2LMaterialMaskWord
import I3ArraySlice

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep PVSim.Prelude
namespace PTOP.R2L.Material
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem pack_byte {n : Nat} (b : BitVec 8) (tail : BitVec n) :
    ((b.setWidth (8+n)) ||| ((tail.setWidth (8+n)) <<< 8)).toNat =
      b.toNat + 256*tail.toNat := by
  have hb := b.isLt
  have ht := tail.isLt
  have hn : 2^(8+n) = 256*2^n := by simp [Nat.pow_add]
  have hm : b.toNat < 2^(8+n) := by rw [hn]; have := Nat.two_pow_pos n; omega
  have htm : tail.toNat < 2^(8+n) := by rw [hn]; have := Nat.two_pow_pos n; omega
  have hshift : tail.toNat * 2^8 < 2^(8+n) := by rw [hn]; norm_num; omega
  simp only [BitVec.toNat_or,BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt htm,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hshift]
  rw [Nat.or_comm,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt hb]
  norm_num
  omega
theorem four_take {α : Type} [Inhabited α] (xs : List α) (lo : Nat)
    (bound : lo+4 ≤ xs.length) :
    (xs.drop lo).take 4 = [xs[lo]!,xs[lo+1]!,xs[lo+2]!,xs[lo+3]!] := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_cons,List.length_nil]
    omega
  · intro i hi hj
    have his : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by simp only [List.length_cons,List.length_nil] at hj; omega
    rcases his with rfl | rfl | rfl | rfl <;>
      simp [List.getElem_take,List.getElem_drop,getElem!_pos,show lo < xs.length by omega,
        show lo+1 < xs.length by omega,show lo+2 < xs.length by omega,show lo+3 < xs.length by omega]

/-- Exactly the four source bytes at a cached word position. -/
def cachedBytes (block : Array U8 32#usize) (word : Nat) : Array U8 4#usize :=
  Array.make 4#usize [block.val[4*word]!,block.val[4*word+1]!,
    block.val[4*word+2]!,block.val[4*word+3]!]

/-- Pure byte fold, isolated before the translated scalar representation. -/
theorem four_bits_value (a b c d : BitVec 8) :
    (BitVec.fromLEBytes [a,b,c,d]).toNat =
      a.toNat+256*b.toNat+65536*c.toNat+16777216*d.toNat := by
  simp only [BitVec.fromLEBytes,List.length_cons,List.length_nil,Nat.reduceMul,
    BitVec.setWidth_zero,BitVec.zero_shiftLeft,BitVec.or_zero,BitVec.setWidth_eq]
  rw [pack_byte (n := 24),pack_byte (n := 16),pack_byte (n := 8)]
  omega

/-- The native scalar wrapper contributes no arithmetic change. -/
theorem four_bytes_value (a b c d : U8) :
    (core.num.U32.from_le_bytes (Aeneas.Std.Array.make 4#usize [a,b,c,d])).val =
      a.val + 256*b.val + 65536*c.val + 16777216*d.val := by
  change (BitVec.fromLEBytes [a.bv,b.bv,c.bv,d.bv]).toNat = _
  exact four_bits_value a.bv b.bv c.bv d.bv

/-- All source byte positions used by a valid cached word are in bounds. -/
theorem source_cached_byte (block : State) (word offset : Nat)
    (hw : word < 8) (ho : offset < 4) :
    ((sourceState block).val[4*word+offset]!).val = byteAt block (4*word+offset) := by
  have hi : 4*word+offset < 32 := by omega
  have hlen : 4*word+offset < (sourceState block).val.length := by
    simpa only [(sourceState block).property,show (32#usize).val=32 from rfl] using hi
  rw [getElem!_pos (sourceState block).val (4*word+offset) hlen]
  simp only [sourceState,Aeneas.Std.Array.make_val,List.getElem_ofFn,U8.ofNatCore_val_eq,byteAt]
  apply congrArg (fun i : Fin 32 => (block i).val)
  apply Fin.ext
  exact (Nat.mod_eq_of_lt hi).symm

/-- The native masked candidate is the model's little-endian candidate. -/
theorem cached_candidate (block : State) (word : Nat) (hw : word < 8) :
    ((core.num.U32.from_le_bytes (cachedBytes (sourceState block) word)) &&&
      2147483647#u32).val = candidate block word := by
  rw [UScalar.val_and]
  change (core.num.U32.from_le_bytes (cachedBytes (sourceState block) word)).val &&&
    (2^31-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold cachedBytes
  rw [four_bytes_value]
  have h0 := source_cached_byte block word 0 hw (by omega)
  have h1 := source_cached_byte block word 1 hw (by omega)
  have h2 := source_cached_byte block word 2 hw (by omega)
  have h3 := source_cached_byte block word 3 hw (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0,h1,h2,h3]
  rfl

/-- Checked native slice, copy conversion and unwrap all return at word<8. -/
theorem cached_slice_decode (platform : I1.PlatformWord64)
    (block : Array U8 32#usize) (word : Usize) (hw : word.val < 8) :
    (do
      let s ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) block
        {start := Usize.wrapping_mul 4#usize word,
         «end» := Usize.wrapping_add (Usize.wrapping_mul 4#usize word) 4#usize}
      let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
      core.result.Result.unwrap core.fmt.DebugTryFromSliceError r) =
      ok (cachedBytes block word.val) := by
  have hm : (Usize.wrapping_mul 4#usize word).val = 4*word.val := by
    simpa using I2.wrap_mul_small platform 4#usize word (by simp; omega)
  have ha : (Usize.wrapping_add (Usize.wrapping_mul 4#usize word) 4#usize).val = 4*word.val+4 := by
    have h := I2.wrap_add_small platform (Usize.wrapping_mul 4#usize word) 4#usize (by rw [hm]; simp; omega)
    rw [hm] at h
    exact h
  obtain ⟨s,hs,hv⟩ := I3.array_slice_total block (Usize.wrapping_mul 4#usize word)
    (Usize.wrapping_add (Usize.wrapping_mul 4#usize word) 4#usize)
    (by rw [hm,ha]; omega) (by rw [ha]; have hl := block.property; change block.val.length=32 at hl; change 4*word.val+4 ≤ block.val.length; omega)
  have values : s.val = (cachedBytes block word.val).val := by
    rw [hv,hm,ha]
    change (block.val.drop (4*word.val)).take (4*word.val+4-4*word.val) = _
    rw [show 4*word.val+4-4*word.val=4 by omega]
    exact four_take block.val (4*word.val) (by have := block.property; change block.val.length=32 at this; omega)
  have len : s.length = 4#usize := by
    change s.val.length = 4
    rw [values]
    rfl
  rw [hs]
  simp only [bind_ok,core.array.TryFromArrayCopySlice.try_from,dif_pos len,
    core.result.Result.unwrap]
  congr 1
  apply Aeneas.Std.Array.ext
  simpa only [Aeneas.Std.Array.from_val] using values

#print axioms pack_byte
#print axioms four_take
#print axioms four_bits_value
#print axioms four_bytes_value
#print axioms source_cached_byte
#print axioms cached_candidate
#print axioms cached_slice_decode
end PTOP.R2L.Material
end
