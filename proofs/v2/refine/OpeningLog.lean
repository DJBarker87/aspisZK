import Merge
import LineScan
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open V2.Sound.RO.Exchange.Strict.Run

abbrev Rows := Fin 21 ≃ Fin 21
abbrev DataAt := Fin 21 → Bytes

def interleaved (a b : DataAt) := (List.finRange 21).flatMap fun i => [a i,b i]
def recorded (H : Bytes → Block) (keys : List Bytes) := keys.reverse.map (event H)

def BoundLeaves (H : Bytes → Block) (xs : List Cell) (b : Bool) (u : Locations) (data : DataAt) :=
  positions xs = active u 0 ∧ ∀ j, ∃ x ∈ xs, x.key.val = u j ∧ lane x b = value (H (data j))

theorem covers_log {H : Bytes → Block} {xs : List Cell} {b : Bool} {u : Locations}
    {data : DataAt} (bound : BoundLeaves H xs b u data) (valid : ∀ j, leaf (data j))
    (keys : List Bytes) (history : Trace) (logged : ∀ j, data j ∈ keys) :
    Covers xs b u data (recorded H keys ++ history) := by
  refine ⟨bound.1,fun j => ⟨valid j,?_⟩⟩
  obtain ⟨z,hz,e,r⟩ := bound.2 j
  refine ⟨z,hz,e,?_⟩
  rw [r]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_reverse.mpr (logged j),rfl⟩)

theorem logged_pair (a b : DataAt) (i : Fin 21) :
    a i ∈ interleaved a b ∧ b i ∈ interleaved a b := by
  constructor <;> exact List.mem_flatMap.mpr ⟨i,by simp,by simp⟩

theorem opening_valid (x : Bytes) (len : 32440 ≤ x.length) (j : Fin 21) :
    leaf (openingsAt x j).1 ∧ leaf (openingsAt x j).2.1 ∧ leaf (openingsAt x j).2.2 := by
  rw [← wire_leaves]
  apply leaf_format
  simp only [slice,List.length_take,List.length_drop]
  omega

theorem folded_index (i : Line₁) : (line i).val / 4 = i.1.val := by
  change (i.2.val + 4*i.1.val) / 4 = _
  omega

#print axioms covers_log
#print axioms logged_pair
#print axioms opening_valid
#print axioms folded_index
end
end V2.Refine
