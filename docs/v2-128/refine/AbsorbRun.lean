import DrawRun
import LeafBytes
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

theorem absorb27_run {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    (state : Block) (data : Slice U8) {result ks}
    (run : Returns H (Observed.sample_ood_f_simul state data s) (some result) ks) :
    ∃ buf old pts ct rest, ActiveDraw buf (H (row27 state data)) ∧
      Returns H (Observed.sample_ood_f_simul_loop0 s buf old pts ct 0#u8) (some result) rest ∧
      ks = row27 state data :: rest := by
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
  let d := H (row27 state data)
  have final (q : Scratch) (hq : q.val = d.val ++ [0#u8,0#u8,0#u8,0#u8]) :
      ∃ v, Array.update q 32#usize 1#u8 = Result.ok v ∧ ActiveDraw v d := by
    obtain ⟨v,e,f⟩ := set_byte q 32#usize 1#u8 (by simp)
    have dl : d.val.length = 32 := d.property
    refine ⟨_,e,0#u8,0#u8,0#u8,?_⟩
    rw [f,hq,UScalar.ofNatCore_val_eq,List.set_append_right _ _ dl.le,dl]
    rfl
  unfold x at ey
  simp only [Observed.sample_ood_f_simul,ea,ca,ey,ez,Aeneas.Std.lift,returns_ok,askInto] at run
  obtain ⟨⟨sl,back₁⟩,e₁,run⟩ := (returns_local h).mp run
  obtain ⟨⟨r,back₂⟩,e₂,run⟩ := (returns_local h).mp run
  obtain ⟨⟨out,back₃⟩,e₃,run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨rest,order,run⟩ := returns_hash h run
  rw [key] at run order
  have hq : (back₁ (back₂ (back₃ d))).val = d.val ++ [0#u8,0#u8,0#u8,0#u8] := by
    simp [core.array.Array.index_mut,core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,Array.to_slice,Array.from_slice,
      Slice.len,Slice.length,Usize.ofNatCore] at e₁
    obtain ⟨rfl,rfl⟩ := e₁
    simp [core.array.TryFromMutArraySlice.try_from,Array.from_slice,Slice.len,Slice.length,
      Usize.ofNatCore] at e₂
    obtain ⟨rfl,rfl⟩ := e₂
    simp [core.result.Result.unwrap.mut] at e₃
    obtain ⟨rfl,rfl⟩ := e₃
    simp [List.setSlice!,List.take_of_length_le]
  obtain ⟨v,e,f⟩ := final _ hq
  unfold d at e
  rw [e,returns_ok] at run
  exact ⟨v,_,_,_,rest,f,run,order⟩

#print axioms absorb27_run
end
end V2.Refine
