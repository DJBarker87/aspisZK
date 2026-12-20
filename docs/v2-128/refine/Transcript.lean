import Header

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify

def frame (row : U8) (data : Slice U8) : Bytes :=
  [0,(160+row.val).toUInt8] ++ le32 data.val.length ++ bytes data.val

def absorbKey (st : State) (row : U8) (data : Slice U8) :=
  octets (value st.state) ++ frame row data

theorem absorb (H : Bytes → Block) (h : SHA H) (st : State) (row : U8)
    (data : Slice U8) (len : data.val.length < 2^32) :
    TranscriptF5.absorb sha st row data =
      Result.ok { st with state := H (absorbKey st row data) } := by
  obtain ⟨a,back,ea,ca,ra⟩ := prefix_copy (Array.repeat 38#usize 0#u8) (by simp) st.state
  let x := back (Array.to_slice st.state)
  obtain ⟨y,ey,ry⟩ := set_byte x 32#usize 0#u8 (by simp)
  obtain ⟨z,ez,rz⟩ := set_byte y 33#usize (U8.wrapping_add 160#u8 row) (by simp)
  let w := UScalar.cast .U32 (Slice.len data)
  obtain ⟨b,set,eb,cb,rb⟩ := suffix_copy z w
  have hw : w.val = data.val.length := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ len
  have hh : bytes (set (Array.to_slice (core.num.U32.to_le_bytes w))).val =
      octets (value st.state) ++ ([0,(160+row.val).toUInt8] ++ le32 data.val.length) := by
    rw [rb,rz,ry,show x.val = st.state.val ++ List.replicate 6 0#u8 by
      rw [show x = _ from rfl,ra,Array.repeat_val,List.drop_replicate]; rfl,← hw]
    exact header_bytes _ _ _
  have call (parts : Slice (Slice U8)) (o : Block) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into st.hash parts o =
        Result.ok (H (keyBytes parts)) := h parts
  unfold x w at *
  simp only [TranscriptF5.absorb,ea,ca,ey,ez,eb,cb,Aeneas.Std.uncurry,bind_ok,bind_lift,
    core.slice.Slice.is_empty,Slice.length,decide_eq_true_eq,call,key_one,key_two,
    Array.val_to_slice,hh,absorbKey,frame,List.append_assoc]
  split
  · rename_i emp
    rw [List.length_eq_zero_iff.mp emp]
    simp [bytes]
  · rfl

def suffix (d : Block) (i : UInt8) := octets (value d) ++ [i]

theorem block (H : Bytes → Block) (h : SHA H) (st : State) (row : U8)
    (data : Slice U8) (len : data.val.length < 2^32) :
    let d := H (absorbKey st row data)
    TranscriptF5.block sha st row data = Result.ok
      (H (suffix d 1), { st with state := H (suffix d 2) }) := by
  let d := H (absorbKey st row data)
  obtain ⟨a,back,ea,ca,ra⟩ := prefix_copy (Array.repeat 33#usize 0#u8) (by simp) d
  let x := back (Array.to_slice d)
  obtain ⟨y,ey,ry⟩ := set_byte x 32#usize 1#u8 (by simp)
  obtain ⟨z,ez,rz⟩ := set_byte y 32#usize 2#u8 (by simp)
  have hx : x.val = d.val ++ [0#u8] := by
    rw [show x = _ from rfl,ra,Array.repeat_val,List.drop_replicate]; rfl
  have hy : bytes y.val = suffix d 1 := by
    rw [ry,hx]
    exact advance_bytes d 0#u8 1#u8
  have hz : bytes z.val = suffix d 2 := by
    rw [rz,ry,List.set_set,hx]
    exact advance_bytes d 0#u8 2#u8
  have call (parts : Slice (Slice U8)) (o : Block) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into st.hash parts o =
        Result.ok (H (keyBytes parts)) := h parts
  unfold x d at *
  simp only [TranscriptF5.block,absorb H h st row data len,ea,ca,ey,ez,Aeneas.Std.uncurry,
    bind_ok,bind_lift,call,key_one,Array.val_to_slice,hy,hz]

#print axioms absorb
#print axioms block
end
end V2.Refine
