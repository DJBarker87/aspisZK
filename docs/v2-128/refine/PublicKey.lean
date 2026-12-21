import PublicLength
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open alloc.vec aspis_statement.pool_v1.f5w24_types

theorem domain_header :
    bytes r1_wire.DOMAIN.val ++ bytes DOMAIN_TAG.val ++ [0] ++ le32 2037 = Pin3Wire.pin3Header := by
  rw [r1_wire.DOMAIN,DOMAIN_TAG]
  rfl

def publicParts (v : Vec U8) (root : Slice U8) : Parts :=
  Array.to_slice (Array.make 6#usize [r1_wire.DOMAIN,DOMAIN_TAG,
    Array.to_slice (Array.make 1#usize [0#u8]),
    Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 (Vec.len v))),
    Vec.deref v,root])

theorem public_key (v : Vec U8) (root : Slice U8) (len : v.val.length = 2037) :
    keyBytes (publicParts v root) = Pin3Wire.pin3Header ++ bytes v.val ++ bytes root.val := by
  have eq : (UScalar.cast .U32 (Vec.len v)).val = 2037 := by
    have e : (Vec.len v).val = 2037 := by simpa using len
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [e]; decide),e]
  simp only [publicParts,keyBytes,Array.val_to_slice,Array.make_val,List.flatMap_cons,
    List.flatMap_nil,word_bytes,eq,← domain_header,List.append_assoc,List.append_nil]
  simp [Vec.deref,show bytes [0#u8] = [0] from rfl]

theorem root_prefix (b root : Slice U8) (x : Bytes)
    (eq : bytes b.val = slice x 16 8024) (len : b.val.length = 8024)
    (read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) b
      {«end» := 32#usize} = Result.ok root) : bytes root.val = slice x 16 32 := by
  have head : ∃ u, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      b { «end» := 32#usize } = Result.ok u ∧ bytes u.val = (bytes b.val).take 32 := by
    simp [core.slice.index.SliceIndexRangeToUsizeSlice.index,Slice.length,len,bytes]
  obtain ⟨a,ea,va⟩ := head
  rw [read,Result.ok.injEq] at ea
  subst a
  rw [va,eq,slice,List.take_take]
  rfl

#print axioms domain_header
#print axioms public_key
#print axioms root_prefix
end
end V2.Refine
