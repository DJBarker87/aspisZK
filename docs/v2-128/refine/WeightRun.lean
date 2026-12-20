import WeightCalls
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic

open Observed

theorem affine_run (H : Bytes → Block) (h : SHA H) (t : State) (data : Slice U8)
    (len : data.val.length < 2^32) :
    let d := H (absorbKey t 30#u8 data)
    ∃ out, Returns H (TranscriptF5_sample_affine_g t 30#u8 data)
        (out,{t with state := H (suffix d 2)})
        ([absorbKey t 30#u8 data] ++ (affineCalls d ++ [suffix d 2])) ∧ BatchPrefix H d out 30 := by
  intro d
  obtain ⟨a,back,ea,ca,ra⟩ := prefix_copy (Array.repeat 35#usize 0#u8) (by simp) d
  obtain ⟨p,ep,rp⟩ := set_byte (back d.to_slice) 32#usize 1#u8 (by simp)
  have dl : d.val.length = 32 := d.property
  have seed : seeded p d := by
    refine ⟨0#u8,0#u8,?_⟩
    rw [rp,ra,Array.repeat_val,List.drop_replicate,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,
      List.set_append_right _ _ dl.le,dl]
    rfl
  let empty := Array.repeat 30#usize Decic.ZERO
  let zero := Array.repeat 32#usize 0#u8
  obtain ⟨u,eu,pu⟩ := batch_next (H := H) (d := d) (out := empty) (j := 0#usize)
    (by simp [BatchPrefix]) (by simp) one_pair.1 one_pair.2
  obtain ⟨v,out,run,⟨i,j,ready⟩,g⟩ := affine_loop_run H h t.hash d p zero zero u 1#usize seed pu
    (by simp) (by simp)
  obtain ⟨w,ew,rw'⟩ := set_byte v 32#usize 2#u8 (by simp)
  have read : ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) w { «end» := 33#usize }
      = Result.ok s ∧ s.val = w.val.take 33 := by
    simp [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index,Array.to_slice,Slice.length,List.slice]
  obtain ⟨s,es,rs⟩ := read
  have key : bytes s.val = suffix d 2 := by
    rw [rs,rw',ready,UScalar.ofNatCore_val_eq,List.set_append_right _ _ dl.le,
      List.take_append,List.take_of_length_le (by omega),dl,suffix,octets_value]
    simp [bytes,show byte 2#u8 = 2 from rfl]
  have init : Returns H (TranscriptF5_absorb t 30#u8 data) {t with state := d}
      [absorbKey t 30#u8 data] :=
    ⟨by rw [back_TranscriptF5_absorb]; exact absorb H h _ _ _ len,absorb_requests H _ _ _ len⟩
  refine ⟨out,?_,g⟩
  unfold TranscriptF5_sample_affine_g
  apply returns_seq h init
  unfold empty zero at *
  simp only [ea,ca,ep,eu,Aeneas.Std.lift,returns_ok]
  have keys : weightKeys d (1#usize).val (30-(1#usize).val) = affineCalls d := by
    rw [weightKeys,affineCalls,List.range_eq_range']; rfl
  rw [keys] at run
  apply returns_seq h run
  simp only [ew,es,Aeneas.Std.lift,returns_ok,askInto,returns_digest h,key_one,key,returns_pure]
  exact ⟨[],rfl,trivial,rfl⟩

theorem pair_run (H : Bytes → Block) (h : SHA H) (st : State) (row : U8)
    (data : Slice U8) (len : data.val.length < 2^32) :
    let d := H (absorbKey st row data)
    ∃ z, Returns H (TranscriptF5_scalar_g st row data false)
      (z,{st with state := H (suffix d 2)})
      ([absorbKey st row data] ++ (doubleCalls d ++ [suffix d 2])) := by
  intro d
  obtain ⟨a,back,ea,ca,ra⟩ := prefix_copy (Array.repeat 34#usize 0#u8) (by simp) d
  let x := back (Array.to_slice d)
  obtain ⟨y,ey,ry⟩ := set_byte x 32#usize 1#u8 (by simp)
  obtain ⟨z,ez,rz⟩ := set_byte y 33#usize 0#u8 (by simp)
  obtain ⟨u,eu,ru⟩ := set_byte z 33#usize 1#u8 (by simp)
  obtain ⟨v,ev,rv⟩ := set_byte u 32#usize 2#u8 (by simp)
  obtain ⟨w,ew,rw'⟩ := short_read v
  have hx : x.val = d.val ++ [0#u8,0#u8] := by
    rw [show x = _ from rfl,ra,Array.repeat_val,List.drop_replicate]; rfl
  have hz : bytes z.val = drawKey d 0 := by
    rw [rz,ry,hx]
    exact two_bytes d 0#u8
  have hu : bytes u.val = drawKey d 1 := by
    rw [ru,rz,List.set_set,ry,hx]
    exact two_bytes d 1#u8
  have hw : bytes w.val = suffix d 2 := by
    rw [rw',rv,ru,rz,List.set_set,ry,hx]
    exact short_bytes d
  obtain ⟨coin,e,_,_⟩ := ordinary_pair (H (drawKey d 0)) (H (drawKey d 1))
  have init : Returns H (TranscriptF5_absorb st row data) {st with state := d}
      [absorbKey st row data] :=
    ⟨by rw [back_TranscriptF5_absorb]; exact absorb H h _ _ _ len,absorb_requests H _ _ _ len⟩
  refine ⟨coin,?_⟩
  unfold TranscriptF5_scalar_g
  apply returns_seq h init
  unfold x at *
  simp only [ea,ca,ey,ez,eu,ev,ew,Aeneas.Std.lift,returns_ok,askInto,returns_digest h,
    key_one,Array.val_to_slice,hz,hu,hw,Bool.false_eq_true,↓reduceIte,e,returns_pure]
  exact ⟨_,rfl,_,rfl,[],rfl,trivial,rfl⟩

#print axioms affine_run
#print axioms pair_run
end
end V2.Refine
