import LoopLog
import Queries
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section

open Observed

theorem absorb_requests (H : Bytes → Block) (st : State) (row : U8)
    (data : Slice U8) (len : data.val.length < 2^32) :
    callsOf (TranscriptF5_absorb st row data) H = [absorbKey st row data] := by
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
  unfold x w at *
  apply identify_calls _ _ _ (.ok {st with state := H (absorbKey st row data)}) 0
  intro m _
  simp only [TranscriptF5_absorb,ea,ca,ey,ez,eb,cb,Aeneas.Std.lift,local_ok,
    core.slice.Slice.is_empty,Slice.length,decide_eq_true_eq,absorbKey,frame,List.append_assoc]
  split
  · rename_i emp
    have emp' : bytes data.val = [] := by rw [List.length_eq_zero_iff.mp emp]; rfl
    simp only [local_ok,ask_view,local_pure,Dialogue.read,key_one,Array.val_to_slice,hh,
      emp',List.append_nil,List.append_assoc,Option.map_some]
  · simp only [local_ok,ask_view,local_pure,Dialogue.read,key_two,Array.val_to_slice,hh,
      List.append_assoc,Option.map_some]

theorem block_requests (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (n draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (hi : iter.val < 8) (u : Keys) (v w : Usize) (stop : Bool)
    (run : TranscriptF5.queries_loop0_loop0 a n draws (H (suffix d 1)) 0#usize =
      Result.ok (u,v,w,stop)) :
    ∃ buf', Returns H (TranscriptF5_queries_loop0_body s a n draws buf old d iter)
      (if stop then .done (u,v,H (suffix d 2))
        else .cont (u,v,w,buf',H (suffix d 1),H (suffix d 2),inc iter)) [suffix d 1,suffix d 2] := by
  obtain ⟨buf',step⟩ := block_body H h s a n draws iter buf old d hi u v w stop run
  refine ⟨buf',by rw [back_TranscriptF5_queries_loop0_body,step],?_⟩
  obtain ⟨slot,back,ea,ca,ra⟩ := prefix_copy buf (by simp) d
  let x := back (Array.to_slice d)
  obtain ⟨y,ey,ry⟩ := set_byte x 32#usize 1#u8 (by simp)
  obtain ⟨z,ez,rz⟩ := set_byte y 32#usize 2#u8 (by simp)
  have ht : (buf.val.drop 32).length = 1 := by simp
  have one (l : List U8) (hl : l.length = 1) : ∃ k, l = [k] := by
    match l with
    | [] => simp at hl
    | [b] => exact ⟨b,rfl⟩
    | _::_::_ => simp at hl
  obtain ⟨k,hk⟩ := one _ ht
  have hx : x.val = d.val ++ [k] := by unfold x; rw [ra,hk]
  have hy : bytes y.val = suffix d 1 := by
    rw [ry,hx]
    exact advance_bytes d k 1#u8
  have hz : bytes z.val = suffix d 2 := by
    rw [rz,ry,List.set_set,hx]
    exact advance_bytes d k 2#u8
  unfold x at *
  apply identify_calls _ _ _ (.ok (if stop then .done (u,v,H (suffix d 2))
        else .cont (u,v,w,z,H (suffix d 1),H (suffix d 2),inc iter))) 0
  intro m _
  simp only [TranscriptF5_queries_loop0_body,show iter < 8#usize from hi,↓reduceIte,ea,ca,
    ey,ez,Aeneas.Std.lift,local_ok,ask_view,local_pure,Dialogue.read,key_one,
    Array.val_to_slice,hy,hz,run,Option.map_some]
  cases stop <;> rfl

#print axioms absorb_requests
#print axioms block_requests
end
end V2.Refine
