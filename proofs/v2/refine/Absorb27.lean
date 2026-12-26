import Counters
import LeafBytes
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

def row27 (state : Block) (data : Slice U8) := octets (value state) ++ [0,187] ++ bytes data.val

theorem absorb27 (H : Bytes → Block) (h : SHA H) (s : SolanaDigest) (state : Block)
    (data : Slice U8) :
    ∃ buf old pts ct, ActiveDraw buf (H (row27 state data)) ∧
      sample_ood_f_simul sha state data s = sample_ood_f_simul_loop0 sha s buf old pts ct 0#u8 := by
  obtain ⟨a,back,ea,ca,ra⟩ := prefix_copy (Array.repeat 34#usize 0#u8) (by simp) state
  let x := back (Array.to_slice state)
  obtain ⟨y,ey,ry⟩ := set_byte x 32#usize 0#u8 (by simp)
  obtain ⟨z,ez,rz⟩ := set_byte y 33#usize (U8.wrapping_add 160#u8 27#u8) (by simp)
  have len : state.val.length = 32 := state.property
  have hx : x.val = state.val ++ [0#u8,0#u8] := by
    unfold x
    rw [ra,Array.repeat_val,List.drop_replicate]; rfl
  have key : keyBytes (Array.to_slice (Array.make 2#usize [z.to_slice,data])) = row27 state data := by
    rw [key_two,Array.val_to_slice,rz,ry,hx,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,
      List.set_append_right _ _ (by omega),List.set_append_right _ _ (by omega),len,row27,octets_value]
    simp only [bytes,List.map_append]
    rfl
  have call (parts : Slice (Slice U8)) (o : Block) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into s parts o =
        Result.ok (H (keyBytes parts)) := h parts
  let d := H (row27 state data)
  have final (q : Scratch) (hq : q.val = d.val ++ [0#u8,0#u8,0#u8,0#u8]) :
      ∃ v, Array.update q 32#usize 1#u8 = Result.ok v ∧ ActiveDraw v d := by
    obtain ⟨v,e,f⟩ := set_byte q 32#usize 1#u8 (by simp)
    have dl : d.val.length = 32 := d.property
    refine ⟨_,e,0#u8,0#u8,0#u8,?_⟩
    rw [f,hq,UScalar.ofNatCore_val_eq,List.set_append_right _ _ dl.le,dl]
    rfl
  unfold x at ey
  simp only [sample_ood_f_simul,ea,ca,ey,ez,Aeneas.Std.uncurry,bind_ok,bind_lift,call,key]
  simp [core.array.Array.index_mut,core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,Array.to_slice,Array.from_slice,
    Slice.len,Slice.length,core.array.TryFromMutArraySlice.try_from,core.result.Result.unwrap.mut,
    Usize.ofNatCore,List.setSlice!]
  generalize eq : Aeneas.Std.Array.from _ _ = q
  obtain ⟨v,e,f⟩ := final q (by rw [← eq,Array.from_val,List.take_of_length_le (by simp)])
  rw [e,bind_ok]
  exact ⟨v,f,_,_,_,rfl⟩

#print axioms absorb27
end
end V2.Refine
