import AspisSemanticByteCodec
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1 AspisR1

/-- Symbolic byte extraction for a word made of n complete bytes. -/
theorem le_byte_nat (n : Nat) (v : BitVec (8*n)) (i : Nat) (hi : i < n) :
    (v.toLEBytes[i]!).toNat =
      (v.toNat / 256^i) % 256 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hw : 8 * (n + 1) > 0 := by omega
    have hw' : 8 * (n + 1) - 8 = 8 * n := by omega
    have hv : v.toNat / 256 < 2^(8*n) := by
      apply Nat.div_lt_of_lt_mul
      have h := v.isLt
      have he : 2^(8*(n+1)) = 2^(8*n) * 256 := by
        simp [Nat.mul_add, Nat.pow_add]
      omega
    have hval : ((v >>> 8).setWidth (8*n)).toNat = v.toNat / 256 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt hv
    unfold BitVec.toLEBytes
    simp only [hw, ↓reduceIte]
    cases i with
    | zero => simp [BitVec.toNat_setWidth]
    | succ i =>
      simp only [List.getElem!_cons_succ]
      have hs : ((v >>> 8).setWidth (8*(n+1)-8)).toLEBytes =
          ((v >>> 8).setWidth (8*n)).toLEBytes :=
        congrArg (fun w => ((v >>> 8).setWidth w).toLEBytes) hw'
      rw [hs]
      have h := ih ((v >>> 8).setWidth (8*n)) i (by omega)
      simpa only [hw', hval, Nat.pow_succ, Nat.div_div_eq_div_mul,
        Nat.mul_comm 256] using h

def absIndex (x : U64) : PublicIndexCodec.Index :=
  ⟨x.val, by simpa [UScalar.size_def] using x.hSize⟩

theorem u64_le_bytes_model (x : U64) :
    (core.num.U64.to_le_bytes x).val.map byteAbs = PublicIndexListCodec.encode (absIndex x) := by
  apply List.ext_getElem
  · simp [PublicIndexListCodec.encode, core.num.U64.to_le_bytes, BitVec.toLEBytes_length]
  · intro i hi hj
    have hb : i < 8 := by
      simpa [core.num.U64.to_le_bytes, BitVec.toLEBytes_length] using hi
    simp only [List.getElem_map, PublicIndexListCodec.encode, List.getElem_ofFn]
    apply Fin.ext
    dsimp only [byteAbs]
    simp only [core.num.U64.to_le_bytes, Array.from_val, List.getElem_map, UScalar.val]
    have h := le_byte_nat 8 x.bv i hb
    change (x.bv.toLEBytes[i]'(by simpa [BitVec.toLEBytes_length] using hb)).toNat = _
    rw [List.Inhabited_getElem_eq_getElem! _ _ (by simpa [BitVec.toLEBytes_length] using hb), h]
    interval_cases i
    · change x.val / 1 % 256 = (x.val % 4294967296) % 256
      omega
    · change x.val / 256 % 256 = ((x.val % 4294967296) / 256) % 256
      omega
    · change x.val / 65536 % 256 = ((x.val % 4294967296) / 65536) % 256
      omega
    · change x.val / 16777216 % 256 = ((x.val % 4294967296) / 16777216) % 256
      omega
    · change x.val / 4294967296 % 256 = (x.val / 4294967296) % 256
      omega
    · change x.val / 1099511627776 % 256 = ((x.val / 4294967296) / 256) % 256
      omega
    · change x.val / 281474976710656 % 256 = ((x.val / 4294967296) / 65536) % 256
      omega
    · change x.val / 72057594037927936 % 256 = ((x.val / 4294967296) / 16777216) % 256
      omega

#print axioms le_byte_nat
#print axioms u64_le_bytes_model
end AspisRefine.Semantic
