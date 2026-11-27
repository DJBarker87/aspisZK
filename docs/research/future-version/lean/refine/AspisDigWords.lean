import AspisDig
import AspisDigSamplerBounds
import AspisDigDivisionRank
import AspisV8R19.SamplerWords

/-! Symbolic byte-to-word identification for the two identical emitted loops. -/
set_option autoImplicit false
namespace AspisRefine.SamplerWords
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.SourceDuplexStep

def atByte (b : DigestBytes) (n : Fin 32) : U8 := b.val[n.val]'(by simpa using n.isLt)
def word (b : DigestBytes) (j : Fin 8) : U32 :=
  core.num.U32.from_le_bytes (Array.make 4#usize
    [atByte b ⟨4*j.val,by omega⟩, atByte b ⟨4*j.val+1,by omega⟩,
      atByte b ⟨4*j.val+2,by omega⟩, atByte b ⟨4*j.val+3,by omega⟩])

private theorem fromLE_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    (BitVec.fromLEBytes (b :: bs)).toNat =
      b.toNat + 256 * (BitVec.fromLEBytes bs).toNat := by
  rw [BitVec.fromLEBytes, BitVec.or_comm,
    ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  have hw : 8 * (b :: bs).length = 8 * bs.length + 8 := by simp [Nat.mul_add]
  have hb := (BitVec.fromLEBytes bs ++ b).isLt
  rw [BitVec.toNat_setWidth, hw, Nat.mod_eq_of_lt hb,
    BitVec.toNat_append_eq_mul_add]
  simp only [Nat.reducePow]
  omega

theorem word_value (b : DigestBytes) (j : Fin 8) :
    (word b j).val = (atByte b ⟨4*j.val,by omega⟩).val +
      256*(atByte b ⟨4*j.val+1,by omega⟩).val +
      65536*(atByte b ⟨4*j.val+2,by omega⟩).val +
      16777216*(atByte b ⟨4*j.val+3,by omega⟩).val := by
  unfold word core.num.U32.from_le_bytes
  rw [UScalar.val]
  rw [BitVec.toNat_cast]
  change (BitVec.fromLEBytes [(atByte b ⟨4*j.val,by omega⟩).bv,
    (atByte b ⟨4*j.val+1,by omega⟩).bv, (atByte b ⟨4*j.val+2,by omega⟩).bv,
    (atByte b ⟨4*j.val+3,by omega⟩).bv]).toNat = _
  rw [fromLE_cons, fromLE_cons, fromLE_cons, fromLE_cons]
  rw [show (BitVec.fromLEBytes []).toNat = 0 from rfl]
  simp only [UScalar.val]
  ring

theorem atByte_bytesOf (s : State) (i : Fin 32) : atByte (bytesOf s) i = u8Of (s i) := by
  simp only [atByte, bytesOf, Array.from_val, List.getElem_ofFn]

theorem word_model (s : State) (j : Fin 8) :
    (word (bytesOf s) j).val = AspisV8R19.SamplerWords.word s j := by
  rw [word_value]
  simp only [atByte_bytesOf, u8Of, UScalar.val, UScalar.ofNatCore, BitVec.toNat_ofNatLT]
  rfl

theorem index32 (b : DigestBytes) (i : Usize) (hi : i.val < 32) :
    Array.index_usize b i = .ok (atByte b ⟨i.val,hi⟩) := by
  have hl : i.val < b.val.length := by simpa using hi
  simp [Array.index_usize, atByte, List.getElem?_eq_getElem hl]

theorem body (b : DigestBytes) (a : SamplerDivision.Words) (i : Usize) (hi : i.val < 8) :
    aspis_r1_cost_probe.sampler.qm31_digits_loop0.body b a i =
      .ok (.cont (Array.from (a.val.set i.val (word b ⟨i.val,hi⟩)) (by simp),
        Usize.wrapping_add i 1#usize)) := by
  have hguard : i < 8#usize := hi
  have h0 := SamplerBounds.word_offset i hi
  have h1 := SamplerBounds.word_byte_offset i 1#usize hi (by simp)
  have h2 := SamplerBounds.word_byte_offset i 2#usize hi (by simp)
  have h3 := SamplerBounds.word_byte_offset i 3#usize hi (by simp)
  have hl : i.val < a.val.length := by simpa using hi
  simp only [aspis_r1_cost_probe.sampler.qm31_digits_loop0.body, if_pos hguard,
    lift, bind_ok]
  rw [index32 b _ (by rw [h0]; omega), index32 b _ (by rw [h1.1]; exact h1.2),
    index32 b _ (by rw [h2.1]; exact h2.2), index32 b _ (by rw [h3.1]; exact h3.2)]
  simp only [bind_ok, h0, h1.1, h2.1, h3.1, word, Array.update,
    Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl]
  rfl

def fill (b : DigestBytes) : (n i : Nat) → i+n ≤ 8 → SamplerDivision.Words → SamplerDivision.Words
  | 0, _, _, a => a
  | n+1, i, h, a => fill b n (i+1) (by omega)
      (Array.from (a.val.set i (word b ⟨i,by omega⟩)) (by simp))

theorem loop_fill (b : DigestBytes) (n : Nat) (a : SamplerDivision.Words)
    (i : Usize) (h : i.val+n=8) :
    aspis_r1_cost_probe.sampler.qm31_digits_loop0 b a i =
      .ok (fill b n i.val (by omega) a) := by
  induction n generalizing a i with
  | zero =>
    have hn : ¬i < 8#usize := by change ¬i.val < 8; omega
    rw [aspis_r1_cost_probe.sampler.qm31_digits_loop0, loop]
    simp only [aspis_r1_cost_probe.sampler.qm31_digits_loop0.body, if_neg hn,
      bind_tc_eq, bind_ok, fill]
  | succ n ih =>
    have hi : i.val < 8 := by omega
    have hs := SamplerBounds.small_increment i (by omega)
    rw [aspis_r1_cost_probe.sampler.qm31_digits_loop0, loop]
    dsimp only
    rw [body b a i hi]
    simp only [bind_tc_eq, bind_ok]
    have hh := ih (Array.from (a.val.set i.val (word b ⟨i.val,hi⟩)) (by simp))
      (Usize.wrapping_add i 1#usize) (by rw [hs]; omega)
    simpa only [aspis_r1_cost_probe.sampler.qm31_digits_loop0, fill, hs] using hh

theorem low_loop_eq (b : DigestBytes) (a : SamplerDivision.Words) (i : Usize) :
    aspis_r1_cost_probe.sampler.low_base_p_digits_loop0 b a i =
      aspis_r1_cost_probe.sampler.qm31_digits_loop0 b a i := rfl

#print axioms word_value
#print axioms atByte_bytesOf
#print axioms word_model
#print axioms index32
#print axioms body
#print axioms loop_fill
#print axioms low_loop_eq
end AspisRefine.SamplerWords
