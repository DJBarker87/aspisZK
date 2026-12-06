import I3PublicDigestControl
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

def suffixIndexWord (round offset : U32) :=
  UScalar.cast .Usize (U32.wrapping_add (U32.wrapping_add round 1#u32) offset)

theorem suffix_index_word (platform : I1.PlatformWord64) (round offset : U32)
    (hr : round.val ≤ 9) (ho : offset.val ≤ 9) :
    (suffixIndexWord round offset).val=round.val+1+offset.val := by
  have h1 : (U32.wrapping_add round 1#u32).val=round.val+1 := by
    rw [U32.wrapping_add_val_eq,UScalar.size_def]
    change (round.val+1)%4294967296=round.val+1
    omega
  have h2 : (U32.wrapping_add (U32.wrapping_add round 1#u32) offset).val=round.val+1+offset.val := by
    rw [U32.wrapping_add_val_eq,h1,UScalar.size_def]
    change (round.val+1+offset.val)%4294967296=round.val+1+offset.val
    omega
  unfold suffixIndexWord
  rw [UScalar.cast_val_eq,h2]
  change (round.val+1+offset.val)%2^System.Platform.numBits=round.val+1+offset.val
  rw [platform]
  omega

theorem suffix_offset_next (offset : U32) (ho : offset.val ≤ 9) :
    (U32.wrapping_add offset 1#u32).val=offset.val+1 := by
  rw [U32.wrapping_add_val_eq,UScalar.size_def]
  change (offset.val+1)%4294967296=offset.val+1
  omega

#print axioms suffix_index_word
#print axioms suffix_offset_next
end I3
