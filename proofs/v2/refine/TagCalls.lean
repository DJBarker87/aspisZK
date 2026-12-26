import TaggedHash
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic
noncomputable section

def taggedKey (r : U8) (state : Block) (v : Slice U8) :=
  octets (value state) ++ rowFrame r (bytes v.val)

def tagKeys (H : Bytes → Block) (r : U8) (state : Block) (v : Slice U8) :=
  let k := taggedKey r state v
  [k,suffix (H k) 1,suffix (H k) 2]

set_option maxHeartbeats 650000 in
theorem tag_calls {α : Type} (H : Bytes → Block) (r : U8) (state : Block) (v : Slice U8)
    (s : SolanaDigest) (size : Usize) (len : v.val.length = 5 + size.val)
    (finish : Block → Quintic → Plan α) :
    let d := H (taggedKey r state v)
    ∃ t, CanonF t ∧ absF t = RO.reduce sampleBasis (value (H (suffix d 1))) ∧
      ∀ n, ((tagHash r size v state s finish).view n).read H =
        (((finish (H (suffix d 2)) t).view n).read H).map fun (ks,z) =>
          (tagKeys H r state v ++ ks,z) := by
  intro d
  obtain ⟨a,back,ea,ca,ra⟩ := prefix_copy (Array.repeat 39#usize 0#u8) (by simp) state
  let x := back (Array.to_slice state)
  obtain ⟨y,ey,ry⟩ := set_byte x 32#usize 0#u8 (by simp)
  obtain ⟨_,set,es,rs⟩ := header_slot y
  let z := set (U8.wrapping_add 160#u8 r)
  have hz : bytes (z.val.take 34) = octets (value state) ++ [0,(160+r.val).toUInt8] := by
    have hd : state.val.length = 32 := state.property
    unfold z
    rw [rs,ry,show x.val = state.val ++ List.replicate 7 0#u8 by
      unfold x; rw [ra,Array.repeat_val,List.drop_replicate]; rfl,
      UScalar.ofNatCore_val_eq,List.set_append_right _ _ hd.le,
      List.set_append_right _ _ (by omega),List.take_append,
      List.take_of_length_le (by omega),hd,octets_value]
    have e : byte 0#u8 = 0 := rfl
    simp [bytes,row_byte,e]
  obtain ⟨b,bb,res,tr,out,un,eb,et,eu,rb⟩ := borrow_digest (Array.repeat 33#usize 0#u8)
  obtain ⟨y1,z1,ey1,ez1,hy1,hz1⟩ := write_suffixes (bb (tr (un d))) d
    (by rw [rb,Array.repeat_val,List.drop_replicate]; rfl)
  obtain ⟨t,run,can,eq⟩ := ordinary_reduce (H (suffix d 1))
  refine ⟨t,can,eq,?_⟩
  intro n
  have key : bytes (z.val.take 34) ++ bytes v.val = taggedKey r state v := by
    rw [hz,taggedKey,rowFrame,List.append_assoc]
  unfold x at ey
  unfold d at *
  by_cases zero : size = 0#usize
  · obtain ⟨c,bc,ec,cc,rc⟩ := tag_copy z v (by rw [len,zero]; rfl)
    have first : bytes (bc v).val = taggedKey r state v := by
      rw [rc,bytes,List.map_append]; exact key
    unfold z at ec
    simp only [tagHash,ea,ca,ey,es,eb,et,eu,zero,↓reduceIte,ec,cc,Aeneas.Std.lift,
      local_ok,ask_view,Dialogue.read,key_one,Array.val_to_slice,first,ey1,hy1,run,
      ez1,hz1,Option.map_map,Function.comp_def,tagKeys,List.cons_append,List.nil_append]
  · obtain ⟨c,ec,rc⟩ := tag_take z
    have first : bytes c.val ++ bytes v.val = taggedKey r state v := by rw [rc,key]
    unfold z at ec
    simp only [tagHash,ea,ca,ey,es,eb,et,eu,zero,↓reduceIte,ec,Aeneas.Std.lift,
      local_ok,ask_view,Dialogue.read,key_two,key_one,Array.val_to_slice,first,ey1,hy1,run,
      ez1,hz1,Option.map_map,Function.comp_def,tagKeys,List.cons_append,List.nil_append]

#print axioms tag_calls
end
end V2.Refine
