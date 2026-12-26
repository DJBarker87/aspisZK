import PoseidonLanes
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential
open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24


def nonlinear24 (x a b c : F) (j : Fin 24) :=
  (shift24 x a b c (laneAt initial2 j) (laneAt final0 j) (laneAt final2 j)) ^ 5

def valid24 (s : Lanes Quintic) := ∀ j, CanonF (laneAt s j)

theorem constant_rows :
    Array.index_usize EXTERNAL_INITIAL_24 2#usize = Result.ok initial2 ∧
    Array.index_usize EXTERNAL_FINAL_24 0#usize = Result.ok final0 ∧
    Array.index_usize EXTERNAL_FINAL_24 2#usize = Result.ok final2 := by
  simp [initial2,final0,final2,Array.index_usize,
    EXTERNAL_INITIAL_24,EXTERNAL_FINAL_24]

-- V1 state_full_nonlinear_step, with weighted constants in place of a single offset.
theorem nonlinear_step (s : Lanes Quintic) (a b c : Quintic)
    (hs : valid24 s) (ha : CanonF a) (hb : CanonF b) (hc : CanonF c)
    (i : Usize) (hi : i.val < 24) :
    ∃ y, eval_full_24_f_loop0.body (Array.make 3#usize [a,b,c]) s i =
        Result.ok (.cont (y,Usize.wrapping_add i 1#usize)) ∧ valid24 y ∧
      ∀ j, absF (laneAt y j) = if j.val = i.val then
        nonlinear24 (absF (laneAt s j)) (absF a) (absF b) (absF c) j else absF (laneAt s j) := by
  let k : Fin 24 := ⟨i.val,hi⟩
  obtain ⟨h0,h1,h2⟩ := full_constants k
  obtain ⟨q,eq,cq,rq⟩ := poseidon_dot _ a b c _ _ _ (hs k) ha hb hc h0 h1 h2
  obtain ⟨z,ez,cz,rz⟩ := power_five q cq
  obtain ⟨y,ey,ry⟩ := lane_write s i hi z
  obtain ⟨e0,e1,e2⟩ := constant_rows
  refine ⟨y,?_,?_,?_⟩
  · unfold k at eq
    simp only [eval_full_24_f_loop0.body,show i < 24#usize from hi,↓reduceIte,
      lane_read _ _ hi,e0,e1,e2,eq,ez,ey,bind_ok,bind_lift]
  · intro j
    rw [ry]
    split
    · exact cz
    · exact hs j
  · intro j
    rw [ry]
    split
    · rename_i h
      have same : j = k := Fin.ext h
      rw [same,rz,rq]
      rfl
    · rfl

#print axioms constant_rows
#print axioms nonlinear_step
end
end V2.Refine
