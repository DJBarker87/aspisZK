import QueryRequests
import Running
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential

open Observed

theorem scalar_log (H : Bytes → Block) (h : SHA H) (st : State) (row : U8)
    (data : Slice U8) (len : data.val.length < 2^32) :
    let k := absorbKey st row data
    let d := H k
    ∃ q, Returns H (TranscriptF5_scalar_f st row data false)
        (q,{st with state := H (suffix d 2)}) [k,suffix d 1,suffix d 2] ∧
      CanonF q ∧ absF q = ordinaryCoin H d := by
  intro k d
  obtain ⟨q,run,c,v⟩ := ordinary_reduce (H (suffix d 1))
  refine ⟨q,?_,c,v⟩
  have init : Returns H (TranscriptF5_absorb st row data) {st with state := d} [k] :=
    ⟨by rw [back_TranscriptF5_absorb]; exact absorb H h _ _ _ len,absorb_requests H _ _ _ len⟩
  have bl : Returns H (TranscriptF5_block st row data)
      (H (suffix d 1),{st with state := H (suffix d 2)}) [k,suffix d 1,suffix d 2] := by
    unfold TranscriptF5_block
    change Returns _ _ _ ([k] ++ [suffix d 1,suffix d 2])
    apply returns_seq h init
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
    constructor
    · unfold x at *
      have call (parts : Slice (Slice U8)) (o : Block) :
          SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into st.hash parts o =
            Result.ok (H (keyBytes parts)) := h parts
      simp only [erase_seq,erase_local,erase_pure,erase_into,ea,ca,ey,ez,bind_ok,bind_lift,
        call,key_one,Array.val_to_slice,hy,hz]
    · unfold x at *
      apply identify_calls _ _ _ (.ok (H (suffix d 1),{st with state := H (suffix d 2)})) 0
      intro m _
      simp only [ea,ca,ey,ez,Aeneas.Std.lift,local_ok,ask_view,local_pure,Dialogue.read,
        key_one,Array.val_to_slice,hy,hz,Option.map_some]
  unfold TranscriptF5_scalar_f
  rw [← List.append_nil [k,_,_]]
  apply returns_seq h bl
  simp only [Bool.false_eq_true,↓reduceIte,run,returns_ok,returns_pure,and_self]

#print axioms scalar_log
end
end V2.Refine
