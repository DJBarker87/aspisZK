import AspisDigTranscript

set_option autoImplicit false
namespace AspisRefine.Transcript
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

def arrayBytes (a : DigestBytes) : Bytes := a.val.map byteOf

theorem byte_roundtrip (b : AspisV8R19.DuplexFrames.Byte) : byteOf (u8Of b) = b := by
  apply Fin.ext
  rfl

theorem bytesOf_bytes (s : State) : arrayBytes (bytesOf s) = bytes s := by
  simp [arrayBytes, bytesOf, bytes, byte_roundtrip]

theorem absorb_no_wrap (row : U8) (bounded : row.val < 96) :
    (U8.wrapping_add 160#u8 row).val = 160 + row.val := by
  rw [U8.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (by simpa [UScalar.size_def] using (show 160 + row.val < 256 by omega))

theorem tagged_frame (state : DigestBytes) (tag : U8) :
    flatten (taggedParts state tag) = arrayBytes state ++ [byteOf tag] := by
  simp [flatten, taggedParts, arrayBytes, Aeneas.Std.Array.to_slice]

theorem start_frame (state : DigestBytes) (variant : Variant) :
    flatten (newParts state variant) =
      AspisR1.RawTranscriptFrameBytes.openingDomain ++ [byteOf (variantTag variant)] ++ arrayBytes state := by
  cases variant <;>
    simp [flatten, newParts, AspisR1.RawTranscriptFrameBytes.openingDomain, variantTag, arrayBytes,
      Aeneas.Std.Array.to_slice, byteOf]

theorem u32_bytes (n : U32) :
    (core.num.U32.to_le_bytes n).val.map byteOf = AspisR1.RawTranscriptFrameBytes.lengthBytes n.val := by
  simp only [core.num.U32.to_le_bytes, Aeneas.Std.Array.from_val]
  change ((n.bv : BitVec 32).toLEBytes.map (@UScalar.mk .U8)).map byteOf =
    AspisR1.RawTranscriptFrameBytes.lengthBytes n.val
  -- Expand exactly four output bytes and the width-zero base case.
  rw [BitVec.toLEBytes]
  simp only [UScalarTy.U32_numBits_eq, gt_iff_lt, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte]
  rw [BitVec.toLEBytes]
  simp only [UScalarTy.U32_numBits_eq, gt_iff_lt, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte]
  rw [BitVec.toLEBytes]
  simp only [UScalarTy.U32_numBits_eq, gt_iff_lt, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte]
  rw [BitVec.toLEBytes]
  simp only [UScalarTy.U32_numBits_eq, gt_iff_lt, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte]
  rw [BitVec.toLEBytes]
  simp only [UScalarTy.U32_numBits_eq, gt_iff_lt, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte]
  simp only [List.map_cons, List.map_nil]
  simp only [AspisR1.RawTranscriptFrameBytes.lengthBytes, List.ofFn_succ,
    List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Nat.reducePow,
    Nat.div_one, byteOf, UScalar.val, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    List.cons.injEq, Fin.mk.injEq, and_true]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    UScalarTy.U8_numBits_eq, UScalarTy.U32_numBits_eq,
    Nat.shiftRight_eq_div_pow, Nat.reducePow]
  change True ∧
    n.val / 256 % 16777216 % 256 = n.val / 256 % 256 ∧
    n.val / 256 % 16777216 / 256 % 65536 % 256 = n.val / 65536 % 256 ∧
    n.val / 256 % 16777216 / 256 % 65536 / 256 % 256 % 256 =
      n.val / 16777216 % 256
  have hn : n.val < 4294967296 := n.bv.isLt
  refine ⟨True.intro, ?_, ?_, ?_⟩ <;> omega

theorem lengthBytes_mod32 (n : Nat) :
    AspisR1.RawTranscriptFrameBytes.lengthBytes (n % 2^32) =
      AspisR1.RawTranscriptFrameBytes.lengthBytes n := by
  unfold AspisR1.RawTranscriptFrameBytes.lengthBytes
  apply congrArg List.ofFn
  funext j
  apply Fin.ext
  fin_cases j <;> simp <;> omega

theorem absorb_frame (s : State) (row : U8) (payload : Slice U8) :
    flatten (absorbParts ⟨bytesOf s, ()⟩ row payload) =
      AspisR1.RawTranscriptFrameBytes.absorb s row.val
        (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++
          payload.val.map byteOf) := by
  have label_eq : byteOf (U8.wrapping_add 160#u8 row) =
      AspisR1.RawTranscriptFrameBytes.label row.val := by
    apply Fin.ext
    simp [byteOf, U8.wrapping_add_val_eq, UScalar.size_def,
      AspisR1.RawTranscriptFrameBytes.label]
  have zero_byte : byteOf 0#u8 = (0 : AspisV8R19.DuplexFrames.Byte) := rfl
  have len_eq : AspisR1.RawTranscriptFrameBytes.lengthBytes (payload.val.length % 4294967296) =
      AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length := lengthBytes_mod32 _
  simp [flatten, absorbParts, Aeneas.Std.Array.to_slice, u32_bytes,
    UScalar.cast_val_eq, len_eq, zero_byte, label_eq,
    ← bytesOf_bytes, arrayBytes, AspisR1.RawTranscriptFrameBytes.absorb,
    List.append_assoc]

theorem absorb_refines (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)
    aspis_r1_cost_probe.transcript.Transcript.absorb (dig H) ⟨bytesOf s, ()⟩ row payload =
        .ok ⟨bytesOf (H q), ()⟩ ∧
      DigCode.trace H (absorb ⟨bytesOf s, ()⟩ row payload) = [q] ∧
      (U8.wrapping_add 160#u8 row).val = 160 + row.val := by
  dsimp only
  rw [← absorb_source]
  simp [absorb, DigCode.run, DigCode.trace_call, DigCode.trace,
    DigCode.program, eval, dig, absorb_frame, absorb_no_wrap row bounded]

theorem block_refines (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)
    let a := H q
    aspis_r1_cost_probe.transcript.Transcript.block (dig H) ⟨bytesOf s, ()⟩ row payload =
        .ok (bytesOf (step H a).1, ⟨bytesOf (step H a).2, ()⟩) ∧
      DigCode.trace H (block ⟨bytesOf s, ()⟩ row payload) =
        [q, squeeze (bytes a), AspisV8R19.DuplexFrames.advance (bytes a)] ∧
      (U8.wrapping_add 160#u8 row).val = 160 + row.val := by
  dsimp only
  rw [← block_source]
  have one_byte : byteOf 1#u8 = (1 : AspisV8R19.DuplexFrames.Byte) := rfl
  have two_byte : byteOf 2#u8 = (2 : AspisV8R19.DuplexFrames.Byte) := rfl
  simp [block, absorb, DigCode.bind, DigCode.run, DigCode.trace,
    DigCode.program, eval, dig, absorb_frame, tagged_frame, bytesOf_bytes,
    step, squeeze, AspisV8R19.DuplexFrames.advance, one_byte, two_byte,
    absorb_no_wrap row bounded]

theorem start_refines (H : Oracle) (s : State) (variant : Variant) :
    let q := AspisR1.RawTranscriptFrameBytes.reseed (byteOf (variantTag variant)) s
    aspis_r1_cost_probe.transcript.Transcript.new (dig H) () (bytesOf s) variant =
        .ok ⟨bytesOf (H q), ()⟩ ∧
      DigCode.trace H (start (bytesOf s) variant) = [q] := by
  dsimp only
  rw [← start_source]
  simp [start, DigCode.run, DigCode.trace, DigCode.program, eval, dig,
    start_frame, bytesOf_bytes, AspisR1.RawTranscriptFrameBytes.reseed,
    List.append_assoc]

theorem resume_refines (H : Oracle) (s : State) :
    aspis_r1_cost_probe.transcript.Transcript.resume (dig H) () (bytesOf s) =
        .ok ⟨bytesOf s, ()⟩ ∧
      DigCode.trace H (resume (bytesOf s)) = [] := by
  constructor <;> rfl

#print axioms byte_roundtrip
#print axioms bytesOf_bytes
#print axioms absorb_no_wrap
#print axioms tagged_frame
#print axioms start_frame
#print axioms u32_bytes
#print axioms lengthBytes_mod32
#print axioms absorb_frame
#print axioms absorb_refines
#print axioms block_refines
#print axioms start_refines
#print axioms resume_refines
end AspisRefine.Transcript
