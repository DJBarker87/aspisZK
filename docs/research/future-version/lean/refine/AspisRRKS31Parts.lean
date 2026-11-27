import AspisRRKS30Dispatch

/-! Runtime reading for the four slices used by item-29 node hashing. -/
set_option autoImplicit false
namespace AspisRR.RoundKS31
open Aeneas Aeneas.Std AspisX1 AspisRefine
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

def parts (left right : Slice U8) : Parts :=
  Array.to_slice (Array.make 4#usize [
    Array.to_slice (Array.make 1#usize [18#u8]), left,
    Array.to_slice (Array.make 1#usize [255#u8]), right])

theorem parts_flatten (left right : Slice U8) :
    flatten (parts left right) = [0x12] ++ left.val.map byteOf ++ [0xFF] ++ right.val.map byteOf := by
  simp [flatten, parts, Array.to_slice, Array.make, byteOf]

theorem runtime_parts (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (left right : Slice U8) (old : DigestBytes) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into () (parts left right) old =
      .ok (bytesOf (H ([0x12] ++ left.val.map byteOf ++ [0xFF] ++ right.val.map byteOf))) := by
  rw [solana_digest_into_eq H runtime, dig_into_total, parts_flatten]

#print axioms parts_flatten
#print axioms runtime_parts
end AspisRR.RoundKS31
