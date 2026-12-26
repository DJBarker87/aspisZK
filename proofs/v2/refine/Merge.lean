import Layers
import Leaves
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open V2.Sound.RO.Exchange.Strict.Run

theorem report_ok {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {r q : Block} {ks : List Bytes} (rep : Report H d nodes xs r q ks (.Ok ()))
    (b : Bool) (hb : b → d) :
    ∃ y l, Traverse H d nodes 21 xs 0 ks (some ([y],l)) ∧
      lane y b = value (if b then q else r) ∧
      zeroPad ((if b then nodes.2.val else nodes.1.val).drop l) := by
  classical
  rcases rep with ⟨_,h⟩|⟨y,l,t,_,_,_,_,ok⟩
  · cases h
  unfold verdict paddingVerdict at ok
  split at ok
  · cases ok
  rename_i left
  split at ok
  · cases ok
  rename_i right
  split at ok
  · rename_i pad
    cases b
    · exact ⟨y,l,t,not_not.mp left,pad.1⟩
    · exact ⟨y,l,t,not_not.mp (fun e => right ⟨hb rfl,e⟩),pad.2 (hb rfl)⟩
  cases ok

theorem padded_area {xs : List U8} {x used : Bytes} {start cap l : ℕ}
    (len : (bytes xs).length = 32*cap) (atSlot : slice x start (32*cap) = bytes xs)
    (read : bytes xs = used ++ (bytes xs).drop l) (pad : zeroPad (xs.drop l)) :
    area x start cap used := by
  have count := congrArg List.length read
  rw [List.length_append,len,List.length_drop,len] at count
  have p : (bytes xs).drop l = List.replicate (32*cap-used.length) 0 := by
    have e : (xs.drop l).length = 32*cap-used.length := by
      simp only [bytes,List.length_map] at len
      rw [List.length_drop,len]; omega
    rw [bytes,← List.map_drop,pad,e,List.map_replicate]
    rfl
  exact ⟨by omega,atSlot.trans (read.trans (by rw [p]))⟩

def Covers (xs : List Cell) (b : Bool) (u : Locations) (data : Fin 21 → Bytes) (t : Trace) :=
  positions xs = active u 0 ∧ ∀ j, leaf (data j) ∧
    ∃ x ∈ xs, x.key.val = u j ∧ (data j,lane x b) ∈ t

theorem merged {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {r q : Block} {ks : List Bytes} (rep : Report H d nodes xs r q ks (.Ok ()))
    (ord : Sorted xs) (bound : Bounded xs) (b : Bool) (hb : b → d)
    (u : Locations) (data : Fin 21 → Bytes) (pre post : Trace) (cov : Covers xs b u data pre)
    (x : Bytes) (start cap : ℕ) (len : (slotBytes nodes b).length = 32*cap)
    (atSlot : slice x start (32*cap) = slotBytes nodes b) :
    ∃ a, Merge (post ++ ks.reverse.map (event H) ++ pre) u data (value (if b then q else r)) a ∧
      area x start cap (siblings u a) := by
  obtain ⟨y,l,h,root,pad⟩ := report_ok rep b hb
  obtain ⟨a,fit,top,par,read⟩ := tree_layers h ord b hb u 0 cov.1
  rw [List.drop_zero] at read
  refine ⟨a,⟨?_,?_,?_,top.trans root⟩,?_⟩
  · intro j
    obtain ⟨_,z,hz,e,_⟩ := cov.2 j
    exact e ▸ bound z hz
  · intro j
    obtain ⟨valid,z,hz,e,hit⟩ := cov.2 j
    rw [← e,fit z hz]
    exact ⟨valid,List.mem_append_right _ hit⟩
  · intro n hn i hi
    obtain ⟨hit,out⟩ := par n (Nat.zero_le _) hn i hi
    rw [out]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_,List.mem_reverse.mpr hit,rfl⟩))
  · rw [siblings,List.range_eq_range']
    exact padded_area len atSlot read pad

#print axioms report_ok
#print axioms padded_area
#print axioms merged
end
end V2.Refine
