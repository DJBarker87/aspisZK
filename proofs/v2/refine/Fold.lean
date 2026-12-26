import Reader

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify

def drawKey (d : Block) (i : UInt8) := octets (value d) ++ [1,i]

theorem two_bytes (d : Block) (b : U8) :
    bytes (((d.val ++ [0#u8,0#u8]).set 32 1#u8).set 33 b) = drawKey d (byte b) := by
  have h : d.val.length = 32 := d.property
  rw [List.set_append_right _ _ h.le,List.set_append_right _ _ (by omega),h,drawKey,octets_value]
  simp [bytes,show byte 1#u8 = 1 from rfl]

theorem short_bytes (d : Block) :
    let a := ((d.val ++ [0#u8,0#u8]).set 32 1#u8).set 33 1#u8
    bytes ((a.set 32 2#u8).take 33) = suffix d 2 := by
  have h : d.val.length = 32 := d.property
  dsimp only
  rw [List.set_append_right _ _ h.le,List.set_append_right _ _ (by omega),
    List.set_append_right _ _ h.le,List.take_append,List.take_of_length_le (by omega),
    h,suffix,octets_value]
  simp [bytes,show byte 2#u8 = 2 from rfl]

theorem short_read (x : Array U8 34#usize) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) x { «end» := 33#usize }
      = Result.ok s ∧ s.val = x.val.take 33 := by
  simp [core.array.Array.index,core.ops.index.IndexSlice,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    Array.to_slice,Slice.length,List.slice]

def samplePair (nz : Bool) (a b : Block) :=
  if nz then gamma_sample_g a b else ordinary_sample_g a b

theorem scalar_g (H : Bytes → Block) (h : SHA H) (st : State) (row : U8)
    (data : Slice U8) (len : data.val.length < 2^32) (nz : Bool) :
    let d := H (absorbKey st row data)
    TranscriptF5.scalar_g sha st row data nz = (do
      let q ← samplePair nz (H (drawKey d 0)) (H (drawKey d 1))
      Result.ok (q, { st with state := H (suffix d 2) })) := by
  let d := H (absorbKey st row data)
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
  have call (parts : Slice (Slice U8)) (o : Block) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into st.hash parts o =
        Result.ok (H (keyBytes parts)) := h parts
  unfold x d at *
  cases nz <;> simp only [TranscriptF5.scalar_g,absorb H h st row data len,ea,ca,ey,ez,eu,ev,
    ew,Aeneas.Std.uncurry,bind_ok,bind_lift,call,key_one,Array.val_to_slice,hz,hu,hw,
    samplePair,Bool.false_eq_true,↓reduceIte]

theorem fold_squeeze (H : Bytes → Block) (d : Block) (stops : Stops) (row : ℕ)
    (hr : row = 32 ∨ row = 33) (keys : List Bytes)
    (hit : ∀ i : Fin 2, drawKey d i.val.toUInt8 ∈ keys) (adv : suffix d 2 ∈ keys) :
    squeezeRow (keys.map (event H)) stops row (value d) = some (value (H (suffix d 2))) := by
  have seen : ∀ i : Fin 2, presentHash (keys.map (event H)) (value d) [1,i.val.toUInt8] = true := by
    intro i
    have e := lookup_event H _ _ (hit i)
    unfold drawKey at e
    rw [presentHash,e]; rfl
  have a := lookup_event H _ _ adv
  unfold suffix at a ⊢
  rcases hr with rfl|rfl <;> simp [squeezeRow,seen,advance,a]

#print axioms two_bytes
#print axioms short_bytes
#print axioms short_read
#print axioms scalar_g
#print axioms fold_squeeze
end
end V2.Refine
