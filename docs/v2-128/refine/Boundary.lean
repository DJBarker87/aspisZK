import Scan
import Reader

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

theorem already_full (b : Block) (a : Keys) (draws : Usize) :
    TranscriptF5.queries_loop0_loop0 a 21#usize draws b 0#usize =
      Result.ok (a,21#usize,draws,true) := by
  unfold TranscriptF5.queries_loop0_loop0
  rw [loop]
  simp only [full_before_word b a draws 0#usize (by simp),bind_ok]

theorem at_boundary (b : Block) (a : Keys) (draws : Usize) :
    TranscriptF5.queries_loop0_loop0 a 21#usize draws b 8#usize =
      Result.ok (a,21#usize,draws,false) := by
  unfold TranscriptF5.queries_loop0_loop0
  rw [loop]
  simp only [word_boundary,bind_ok]

theorem trailing_block (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (draws iter : Usize) (buf : Array U8 33#usize) (old d : Block) (hi : iter.val < 8) :
    TranscriptF5.queries_loop0.body sha s a 21#usize draws buf old d iter =
      Result.ok (.done (a,21#usize,H (suffix d 2))) := by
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
  have hz : bytes z.val = suffix d 2 := by
    rw [rz,ry,List.set_set,hx]
    exact advance_bytes d k 2#u8
  have call (parts : Slice (Slice U8)) (o : Block) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into s parts o =
        Result.ok (H (keyBytes parts)) := h parts
  unfold x at *
  simp only [TranscriptF5.queries_loop0.body,show iter < 8#usize from hi,↓reduceIte,ea,ca,
    ey,ez,Aeneas.Std.uncurry,bind_ok,bind_lift,call,key_one,Array.val_to_slice,hz,already_full]

theorem exhausted (s : SolanaDigest) (a : Keys) (n draws : Usize)
    (buf : Array U8 33#usize) (old d : Block) :
    TranscriptF5.queries_loop0.body sha s a n draws buf old d 8#usize =
      Result.ok (.done (a,n,d)) := by
  simp only [TranscriptF5.queries_loop0.body,lt_self_iff_false,↓reduceIte]

theorem trailing_scan (H : Bytes → Block) (keys : List Bytes) (d : Block)
    (out : suffix d 1 ∈ keys) (adv : suffix d 2 ∈ keys) :
    scanBlocks (keys.map (event H)) 1 (value d) = some (value (H (suffix d 2))) := by
  have u := lookup_event H keys _ out
  have v := lookup_event H keys _ adv
  unfold suffix at u v ⊢
  rw [scanBlocks,presentHash,u]
  simp [advance,v,scanBlocks]

#print axioms already_full
#print axioms at_boundary
#print axioms trailing_block
#print axioms exhausted
#print axioms trailing_scan
end
end V2.Refine
