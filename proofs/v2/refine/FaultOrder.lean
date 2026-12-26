import OracleVerifier
import Trailing
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

theorem trailing_handler (f : Bytes → Result Block) (s : SolanaDigest)
    (a : Keys) (draws iter : Usize) (buf : Array U8 33#usize) (old d : Block) (hi : iter.val < 8) :
    TranscriptF5.queries_loop0.body (dispatch (fun p => f (keyBytes p))) s a 21#usize draws buf old d iter =
      (do let _ ← f (suffix d 1)
          let next ← f (suffix d 2)
          Result.ok (.done (a,21#usize,next))) := by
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
  have call (parts : Slice (Slice U8)) (o : Block) :
      (dispatch (fun p => f (keyBytes p))).digest_into s parts o =
        f (keyBytes parts) := rfl
  unfold x at *
  simp only [TranscriptF5.queries_loop0.body,show iter < 8#usize from hi,↓reduceIte,ea,ca,
    ey,ez,Aeneas.Std.uncurry,bind_ok,bind_lift,call,key_one,Array.val_to_slice,hy,hz,already_full]

/-- Different errors at the two keys distinguish a discarded answer
from a discarded request, and distinguish the two possible orders. -/
theorem trailing_fault_order (s : SolanaDigest) (a : Keys) (draws iter : Usize)
    (buf : Array U8 33#usize) (old d : Block) (hi : iter.val < 8) :
    ∃ f : Bytes → Result Block,
      TranscriptF5.queries_loop0.body (dispatch (fun p => f (keyBytes p)))
        s a 21#usize draws buf old d iter = Result.fail .panic ∧
      f (suffix d 2) = Result.fail .assertionFailure ∧
      f (suffix d 1) = Result.fail .panic := by
  let f : Bytes → Result Block := fun k =>
    if k = suffix d 1 then .fail .panic else .fail .assertionFailure
  have ne : suffix d 2 ≠ suffix d 1 := by simp [suffix]
  refine ⟨f,?_,by simp [f,ne],by simp [f]⟩
  rw [trailing_handler _ _ _ _ _ _ _ _ hi]
  simp only [f,↓reduceIte,bind_fail]

#print axioms trailing_handler
#print axioms trailing_fault_order
end
end V2.Refine
