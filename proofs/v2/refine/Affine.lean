import AffineStep
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic

theorem affine_loop (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (d : Block) (buf : Buf35) (x y : Block) (out : Batch) (j : Usize)
    (ready : seeded buf d) (pre : BatchPrefix H d out j.val) (lo : 0 < j.val) (le : j.val ≤ 30) :
    ∃ v u, TranscriptF5.sample_affine_g_loop sha s buf x y out j =
        Result.ok (v,u) ∧ seeded v d ∧ BatchPrefix H d u 30 := by
  generalize e : 30-j.val = n
  induction n generalizing buf x y out j with
  | zero =>
    have stop : j.val = 30 := by omega
    refine ⟨buf,out,?_,ready,stop ▸ pre⟩
    unfold TranscriptF5.sample_affine_g_loop
    rw [loop]
    simp only [TranscriptF5.sample_affine_g_loop.body,COLS,
      show ¬j < 30#usize from Nat.not_lt.mpr stop.ge,↓reduceIte,bind_ok]
  | succ n ih =>
    have lt : j.val < 30 := by omega
    obtain ⟨v,a,b,u,run,r,p⟩ := affine_step H h s d buf x y out j ready pre lo lt
    have next : (inc j).val = j.val+1 := next_val j 30#usize lt
    obtain ⟨w,z,tail,c,g⟩ := ih v a b u (inc j) r (by rw [next]; exact p)
      (by omega) (by omega) (by omega)
    refine ⟨w,z,?_,c,g⟩
    unfold TranscriptF5.sample_affine_g_loop at tail ⊢
    rw [loop]
    simp only [run,bind_ok]
    exact tail

theorem affine (H : Bytes → Block) (h : SHA H) (t : State) (data : Slice U8)
    (len : data.val.length < 2^32) :
    let d := H (absorbKey t 30#u8 data)
    ∃ out, TranscriptF5.sample_affine_g sha t 30#u8 data =
        Result.ok (out,{t with state := H (suffix d 2)}) ∧ BatchPrefix H d out 30 := by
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
  obtain ⟨v,out,run,⟨i,j,ready⟩,g⟩ := affine_loop H h t.hash d p zero zero u 1#usize seed pu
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
  have call (parts : Slice (Slice U8)) (o : Block) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into t.hash parts o =
        Result.ok (H (keyBytes parts)) := h parts
  refine ⟨out,?_,g⟩
  unfold empty zero at *
  unfold d at *
  simp only [TranscriptF5.sample_affine_g,absorb H h t 30#u8 data len,ea,ca,ep,eu,run,
    ew,es,bind_lift,bind_ok,Aeneas.Std.uncurry,call,key_one,key]

#print axioms affine_loop
#print axioms affine
end
end V2.Refine
