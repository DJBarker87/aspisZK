import Observe39
import TraceRules
import Queries

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe.f5w24_verify Observed
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem trailing_calls (H : Bytes → Block) (s : SolanaDigest)
    (a : Keys) (draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (hi : iter.val < 8) :
    callsOf (TranscriptF5_queries_loop0_body s a 21#usize draws buf old d iter) H =
      [suffix d 1,suffix d 2] := by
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
  apply identify_calls _ _ _ (.ok (.done (a,21#usize,H (suffix d 2)))) 0
  intro m _
  simp only [TranscriptF5_queries_loop0_body,show iter < 8#usize from hi,↓reduceIte,ea,ca,
    ey,ez,Aeneas.Std.lift,local_ok,ask_view,local_pure,Dialogue.read,key_one,
    Array.val_to_slice,hy,hz,already_full,Option.map_some]

theorem recorded_pair {α : Type} (p : Plan α) (H : Bytes → Block) (h : SHA H)
    (live : p.erase ≠ .div) (base : Trace) (known : Consistent H base) (x y : Bytes)
    (keys : callsOf p H = [x,y]) :
    byteRun (onlineUser p base.length) 2 base (answersFor H [x,y]) =
      event H y :: event H x :: base := by
  have e := recorded_calls p H h live base known
  rw [keys] at e
  exact e

theorem scan_pair (d a b : V2.Sound.RO.Digest) (t : Trace) :
    scanBlocks ((octets d ++ [2],b) :: (octets d ++ [1],a) :: t) 1 d = some b := by
  rw [scanBlocks,presentHash]
  simp [List.lookup,advance,scanBlocks]

theorem trailing_recorded (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (hi : iter.val < 8) (base : Trace) (known : Consistent H base) :
    let p := TranscriptF5_queries_loop0_body s a 21#usize draws buf old d iter
    let log := byteRun (onlineUser p base.length) 2 base (answersFor H [suffix d 1,suffix d 2])
    log = event H (suffix d 2) :: event H (suffix d 1) :: base ∧
      scanBlocks log 1 (value d) = some (value (H (suffix d 2))) := by
  intro p log
  have live : p.erase ≠ .div := by
    unfold p
    rw [back_TranscriptF5_queries_loop0_body,trailing_block H h _ _ _ _ _ _ _ hi]
    exact ok_not_div
  have eq : log = event H (suffix d 2) :: event H (suffix d 1) :: base :=
    recorded_pair p H h live base known _ _ (trailing_calls H s a draws iter buf old d hi)
  refine ⟨eq,?_⟩
  rw [eq]
  exact scan_pair _ _ _ _

#print axioms recorded_pair
#print axioms scan_pair
#print axioms trailing_calls
#print axioms trailing_recorded
end
end V2.Refine
