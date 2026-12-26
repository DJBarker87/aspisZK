import PoseidonLoop
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

abbrev State24 := Lanes Quintic
abbrev LaneBody := State24 → Usize → Result (ControlFlow (State24 × Usize) State24)
abbrev LaneMap := Fin 24 → F → F

def Updates (body : LaneBody) (f : LaneMap) (s : State24) (i : Usize) :=
  ∃ y, body s i = Result.ok (.cont (y,Usize.wrapping_add i 1#usize)) ∧ valid24 y ∧
    ∀ j, absF (laneAt y j) = if j.val = i.val then f j (absF (laneAt s j)) else absF (laneAt s j)

theorem lane_update {body : LaneBody} {f : LaneMap} {s : State24} {i : Usize}
    (hs : valid24 s) (hi : i.val < 24) (z : Quintic) (cz : CanonF z)
    (rz : absF z = f ⟨i.val,hi⟩ (absF (laneAt s ⟨i.val,hi⟩)))
    (run : ∀ y, Array.update s i z = Result.ok y → body s i = Result.ok (.cont (y,Usize.wrapping_add i 1#usize))) :
    Updates body f s i := by
  obtain ⟨y,ey,ry⟩ := lane_write s i hi z
  refine ⟨y,run _ ey,?_,?_⟩
  · intro j
    rw [ry]
    split
    · exact cz
    · exact hs j
  · intro j
    rw [ry]
    split
    · rename_i eq
      rw [show j = ⟨i.val,hi⟩ from Fin.ext eq,rz]
    · rfl

def applies24 (body : LaneBody) (f : LaneMap) (n : Usize) :=
  (∀ s i, valid24 s → i < n → Updates body f s i) ∧
  (∀ s i, ¬ i < n → body s i = .ok (.done s))

-- Generalisation of V1 state_full_nonlinear_loop to a prefix of the 24 lanes.
theorem lane_loop {body : LaneBody} {f : LaneMap} {n : Usize} (run : applies24 body f n)
    (s : State24) (hs : valid24 s) (i : Usize) :
    ∃ y, loop (fun (u,j) => body u j) (s,i) = Result.ok y ∧ valid24 y ∧
      ∀ j, absF (laneAt y j) = if i.val ≤ j.val ∧ j.val < n.val then
        f j (absF (laneAt s j)) else absF (laneAt s j) := by
  generalize hf : n.val-i.val = m
  induction m generalizing s i with
  | zero =>
    have done : ¬ i < n := by rw [UScalar.lt_equiv]; omega
    refine ⟨s,?_,hs,fun j => by rw [ite_eq_right (by omega)]⟩
    rw [loop]
    simp only [run.2 _ _ done,bind_ok]
  | succ m ih =>
    have hi : i.val < n.val := by omega
    have next : (Usize.wrapping_add i 1#usize).val = i.val + 1 := next_val _ n hi
    obtain ⟨v,ev,cv,rv⟩ := run.1 s i hs hi
    obtain ⟨y,ey,cy,ry⟩ := ih v cv (Usize.wrapping_add i 1#usize) (by omega)
    refine ⟨y,?_,cy,?_⟩
    · rw [loop]
      simp only [ev,bind_ok]
      exact ey
    · intro j
      rw [ry,rv,next]
      split_ifs <;> first | rfl | omega

theorem lane_layer {body : LaneBody} {f : LaneMap} (run : applies24 body f 24#usize)
    (s : State24) (hs : valid24 s) :
    ∃ y, loop (fun (u,j) => body u j) (s,0#usize) = Result.ok y ∧ valid24 y ∧
      ∀ j, absF (laneAt y j) = f j (absF (laneAt s j)) := by
  obtain ⟨y,ey,cy,ry⟩ := lane_loop run s hs 0#usize
  exact ⟨y,ey,cy,fun j => (ry j).trans (ite_eq_left ⟨Nat.zero_le _,j.isLt⟩)⟩

#print axioms lane_update
#print axioms lane_loop
#print axioms lane_layer
end
end V2.Refine
