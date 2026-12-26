import Transcript

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify

open V2.Sound.RO.Exchange.Strict

theorem lookup_event (H : Bytes → Block) (ks : List Bytes) (k : Bytes) (hit : k ∈ ks) :
    (ks.map (event H)).lookup k = some (value (H k)) := by
  induction ks with
  | nil => contradiction
  | cons a rest ih =>
    by_cases h : k = a
    · subst a
      simp [event]
    · have e := ih ((List.mem_cons.mp hit).resolve_left h)
      simpa [List.lookup,event,beq_eq_false_iff_ne.mpr h] using e

theorem slot_input (H : Bytes → Block) (ks : List Bytes) (k : Bytes) (pre post : List Bytes)
    (eq : ks = post ++ k::pre) (j : Fin ks.length) (hj : j.val = pre.length) :
    input (ks.map (event H)) j = k := by
  have len : ks.length - (j.val+1) = post.length := by
    rw [hj,eq,List.length_append,List.length_cons]; omega
  rw [input,entry,len,eq,List.map_append,List.map_cons]
  simp [event]

theorem ordinary_frame (x claims : Bytes) (r : U8) (data : Slice U8)
    (n : ℕ) (row : 27 < r.val) (shapeOK : shape r.val = some ([],n))
    (payload : pieces x claims r.val n = bytes data.val)
    (valid : wordsOK (bytes data.val) n) (not33 : r.val ≠ 33) :
    frameBytes x claims r.val = some (frame r data) := by
  have h : data.val.length = n := by simpa [bytes] using valid.1
  simp [frameBytes,shapeOK,payload,frame,not33,valid,valid.1,h,Nat.not_le.mpr row]

def blockKeys (H : Bytes → Block) (st : State) (row : U8) (data : Slice U8) :=
  let k := absorbKey st row data
  [suffix (H k) 2,suffix (H k) 1,k]

theorem block_step (H : Bytes → Block) (h : SHA H) (st : State) (row : U8)
    (data : Slice U8) (len : data.val.length < 2^32)
    (x claims : Bytes) (stops : Stops) (fr : frameBytes x claims row.val = some (frame row data))
    (ordinary : row.val ≠ 27 ∧ row.val ≠ 30 ∧ row.val ≠ 32 ∧ row.val ≠ 33 ∧ row.val ≠ 34)
    (keys pre post : List Bytes) (order : keys = post ++ blockKeys H st row data ++ pre)
    (b : Script keys.length)
    (pos : (b (stageOf row.val).1 (stageOf row.val).2).pos.val = pre.length) :
    ∃ d next, TranscriptF5.block sha st row data = Result.ok (d,next) ∧
      (keys.map (event H)).lookup (suffix (H (absorbKey st row data)) 1) = some (value d) ∧
      step (keys.map (event H)) b x claims stops (value st.state) row.val =
        some (value next.state) := by
  let k := absorbKey st row data
  have split : keys = (post ++ [suffix (H k) 2,suffix (H k) 1]) ++ k::pre := by
    rw [order,blockKeys]
    simp only [List.append_assoc,List.cons_append,List.nil_append,k]
  have key := slot_input H keys k pre _ split _ pos
  have first := lookup_event H keys k (by rw [split]; simp)
  have out := lookup_event H keys (suffix (H k) 1) (by rw [split]; simp)
  have advanceHit := lookup_event H keys (suffix (H k) 2) (by rw [split]; simp)
  refine ⟨_,_,block H h st row data len,out,?_⟩
  obtain ⟨h27,h30,h32,h33,h34⟩ := ordinary
  unfold k absorbKey at key first out advanceHit
  unfold suffix at out advanceHit
  have seen : presentHash (keys.map (event H)) (value (H (absorbKey st row data))) [1] = true := by
    rw [presentHash,absorbKey,out]; rfl
  unfold absorbKey at seen
  simp [Sequential.step,fr,key,first,squeezeRow,h27,h30,h32,h33,h34,seen,advance,
    advanceHit,absorbKey,suffix]

#print axioms lookup_event
#print axioms slot_input
#print axioms ordinary_frame
#print axioms block_step
end
end V2.Refine
