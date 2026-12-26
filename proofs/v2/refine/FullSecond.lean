import LaneLoop
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

def initial3 := EXTERNAL_INITIAL_24.val[3]'(by rw [EXTERNAL_INITIAL_24.property]; decide)
def final1 := EXTERNAL_FINAL_24.val[1]'(by rw [EXTERNAL_FINAL_24.property]; decide)
def final3 := EXTERNAL_FINAL_24.val[3]'(by rw [EXTERNAL_FINAL_24.property]; decide)

theorem constants_valid (s : Lanes U32)
    (h : s.val.all (fun v => decide (v.val < p)) = true) (j : Fin 24) :
    CanonM31 (laneAt s j) := by
  rw [List.all_eq_true] at h
  unfold CanonM31 laneAt
  exact of_decide_eq_true (h _ (List.getElem_mem _))

theorem second_constants (j : Fin 24) :
    CanonM31 (laneAt initial3 j) ∧ CanonM31 (laneAt final1 j) ∧ CanonM31 (laneAt final3 j) := by
  refine ⟨constants_valid _ ?_ j,constants_valid _ ?_ j,constants_valid _ ?_ j⟩
  all_goals simp only [initial3,final1,final3,EXTERNAL_INITIAL_24,EXTERNAL_FINAL_24,Array.make_val,
    List.getElem_cons_succ,List.getElem_cons_zero]
  all_goals decide

theorem second_rows :
    Array.index_usize EXTERNAL_INITIAL_24 3#usize = Result.ok initial3 ∧
    Array.index_usize EXTERNAL_FINAL_24 1#usize = Result.ok final1 ∧
    Array.index_usize EXTERNAL_FINAL_24 3#usize = Result.ok final3 := by
  simp [initial3,final1,final3,Array.index_usize,EXTERNAL_INITIAL_24,EXTERNAL_FINAL_24]

def second24 (a b c : F) : LaneMap := fun j x =>
  (shift24 x a b c (laneAt initial3 j) (laneAt final1 j) (laneAt final3 j)) ^ 5

theorem full_second (s : State24) (a b c : Quintic)
    (hs : valid24 s) (ha : CanonF a) (hb : CanonF b) (hc : CanonF c) :
    ∃ y, eval_full_24_f_loop1 (Array.make 3#usize [a,b,c]) s 0#usize = Result.ok y ∧ valid24 y ∧
      ∀ j, absF (laneAt y j) = second24 (absF a) (absF b) (absF c) j (absF (laneAt s j)) := by
  apply lane_layer (body := eval_full_24_f_loop1.body (Array.make 3#usize [a,b,c]))
    (f := second24 (absF a) (absF b) (absF c)) _ s hs
  constructor
  · intro u i hu hi
    let k : Fin 24 := ⟨i.val,hi⟩
    obtain ⟨h0,h1,h2⟩ := second_constants k
    obtain ⟨q,eq,cq,rq⟩ := poseidon_dot _ a b c _ _ _ (hu k) ha hb hc h0 h1 h2
    obtain ⟨z,ez,cz,rz⟩ := power_five q cq
    obtain ⟨e0,e1,e2⟩ := second_rows
    apply lane_update hu hi z cz (by rw [rz,rq]; rfl)
    intro y ey
    unfold k at eq
    simp only [eval_full_24_f_loop1.body,hi,↓reduceIte,
      lane_read _ _ hi,e0,e1,e2,eq,ez,ey,bind_ok,bind_lift]
  · intro u i hi
    simp only [eval_full_24_f_loop1.body,hi,↓reduceIte]

#print axioms constants_valid
#print axioms second_constants
#print axioms second_rows
#print axioms full_second
end
end V2.Refine
