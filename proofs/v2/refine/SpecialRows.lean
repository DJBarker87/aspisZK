import ReadSpecial
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic
open V2.Sound.RO.Exchange.Strict

def affineCalls (d : Block) :=
  (List.range 29).flatMap fun i => [affineKey d (i+1) 0,affineKey d (i+1) 1]

def doubleCalls (d : Block) := [drawKey d 0,drawKey d 1]

theorem affine_squeeze (H : Bytes → Block) (d : Block) (stops : Stops) (keys : List Bytes)
    (hit : ∀ k ∈ affineCalls d, k ∈ keys) (adv : suffix d 2 ∈ keys) :
    squeezeRow (keys.map (event H)) stops 30 (value d) = some (value (H (suffix d 2))) := by
  have seen : ∀ i : Fin 29, ∀ j : Fin 2,
      presentHash (keys.map (event H)) (value d) [1,(i.val+1).toUInt8,j.val.toUInt8] = true := by
    intro i j
    have mem : affineKey d (i.val+1) j.val.toUInt8 ∈ affineCalls d := by
      refine List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
      fin_cases j
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    have e := lookup_event H _ _ (hit _ mem)
    unfold affineKey at e
    rw [presentHash,e]; rfl
  have a := lookup_event H _ _ adv
  exact reader_affine _ _ _ _ seen a

theorem special_step (H : Bytes → Block) (st : State) (row : U8)
    (data : Slice U8) (x claims : Bytes) (stops : Stops)
    (fr : frameBytes x claims row.val = some (frame row data))
    (hr : row.val = 30 ∨ row.val = 32 ∨ row.val = 33) (keys pre post : List Bytes) :
    let k := absorbKey st row data
    let d := H k
    let out := if row.val = 30 then affineCalls d else doubleCalls d
    keys = post ++ suffix d 2 :: (out.reverse ++ k :: pre) →
    ∀ j : Script keys.length, (j (stageOf row.val).1 (stageOf row.val).2).pos.val = pre.length →
      step (keys.map (event H)) j x claims stops (value st.state) row.val =
        some (value (H (suffix d 2))) := by
  intro k d out order j hj
  have i := slot_input H keys k pre (post ++ [suffix d 2] ++ out.reverse)
    (by simp [order]) _ hj
  have adv : suffix d 2 ∈ keys := by rw [order]; simp
  have abs := lookup_event H keys k (by rw [order]; simp)
  have mem : ∀ a ∈ out, a ∈ keys := by intro a ha; rw [order]; simp [ha]
  have read : squeezeRow (keys.map (event H)) stops row.val (value d) =
      some (value (H (suffix d 2))) := by
    rcases hr with h|h
    · rw [h]
      exact affine_squeeze H d stops keys (by simpa [out,h] using mem) adv
    · apply fold_squeeze H d stops _ h keys _ adv
      intro a
      apply mem
      rw [show out = doubleCalls d by unfold out; rw [ite_eq_right (by omega)]]
      fin_cases a
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
  exact reader_step _ _ _ _ _ _ _ (value d) _ _ fr i abs read

#print axioms affine_squeeze
#print axioms special_step
end
end V2.Refine
