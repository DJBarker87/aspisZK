import PrepFrames
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict


theorem short_position (H : Bytes → Block) (x claims : Bytes) (stops : Stops)
    (keys pre post : List Bytes) (script : Script keys.reverse.length)
    (r : ℕ) (hr : r = 31 ∨ r = 35) (t : State) (f : Bytes) (fr : frameBytes x claims r = some f)
    (pos : (script (stageOf r).1 (stageOf r).2).pos.val = pre.length)
    (order : let k := octets (value t.state) ++ f
      keys = pre ++ [k, suffix (H k) 1, suffix (H k) 2] ++ post) :
    let k := octets (value t.state) ++ f
    step (history H keys) script x claims stops (value t.state) r =
      some (value (H (suffix (H k) 2))) := by
  intro k
  have rev : keys.reverse = (post.reverse ++ [suffix (H k) 2,suffix (H k) 1]) ++ k::pre.reverse := by
    rw [order,List.reverse_append,List.reverse_append]
    simp [List.append_assoc,k]
  have key := slot_input H _ k _ _ rev (script (stageOf r).1 (stageOf r).2).pos
    (by rw [pos,List.length_reverse])
  have first := lookup_event H keys.reverse k (by rw [rev]; simp)
  have out := lookup_event H keys.reverse (suffix (H k) 1) (by rw [rev]; simp)
  have advanceHit := lookup_event H keys.reverse (suffix (H k) 2) (by rw [rev]; simp)
  have seen : presentHash (history H keys) (value (H k)) [1] = true := by
    unfold presentHash history
    unfold suffix at out
    rw [out]; rfl
  unfold k at *
  unfold suffix at advanceHit
  unfold history at seen
  unfold Sequential.step
  simp [-List.map_reverse,history,fr,key,first,squeezeRow,show r ≠ 34 by omega,
    show r ≠ 27 by omega,show r ≠ 30 by omega,show r ≠ 32 by omega,show r ≠ 33 by omega,
    seen,advance,advanceHit,suffix]

#print axioms short_position
end
end V2.Refine
