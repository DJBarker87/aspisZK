import LeadingRate
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

def initial0 := EXTERNAL_INITIAL_24.val[0]'(by rw [EXTERNAL_INITIAL_24.property]; decide)
def initial1 := EXTERNAL_INITIAL_24.val[1]'(by rw [EXTERNAL_INITIAL_24.property]; decide)

def lead24 (r : Lanes U32) : LaneMap := fun j x =>
  (x + algebraMap M F (absM31 (laneAt r j))) ^ 5

theorem leading_constants (j : Fin 24) :
    CanonM31 (laneAt initial0 j) ∧ CanonM31 (laneAt initial1 j) := by
  refine ⟨constants_valid _ ?_ j,constants_valid _ ?_ j⟩
  all_goals simp only [initial0,initial1,EXTERNAL_INITIAL_24,Array.make_val,
    List.getElem_cons_succ,List.getElem_cons_zero]
  all_goals decide

theorem leading_rows :
    Array.index_usize EXTERNAL_INITIAL_24 0#usize = Result.ok initial0 ∧
    Array.index_usize EXTERNAL_INITIAL_24 1#usize = Result.ok initial1 := by
  simp [initial0,initial1,Array.index_usize,EXTERNAL_INITIAL_24]

theorem leading_updates (s : State24) (i : Usize) (hs : valid24 s) (hi : i < 24#usize) :
    Updates eval_leading_24_f_loop1.body (lead24 initial0) s i ∧
    Updates eval_leading_24_f_loop2.body (lead24 initial1) s i := by
  let k : Fin 24 := ⟨i.val,hi⟩
  obtain ⟨ha,hb⟩ := leading_constants k
  obtain ⟨ea,eb⟩ := leading_rows
  constructor
  · obtain ⟨v,ev,cv,rv⟩ := add_constant _ _ (hs k) ha
    obtain ⟨z,ez,cz,rz⟩ := power_five v cv
    apply lane_update hs hi z cz (by rw [rz,rv]; rfl)
    intro y ey
    unfold k at ev
    simp only [eval_leading_24_f_loop1.body,hi,↓reduceIte,lane_read _ _ hi,ea,ev,ez,ey,bind_ok,bind_lift]
  · obtain ⟨v,ev,cv,rv⟩ := add_constant _ _ (hs k) hb
    obtain ⟨z,ez,cz,rz⟩ := power_five v cv
    apply lane_update hs hi z cz (by rw [rz,rv]; rfl)
    intro y ey
    unfold k at ev
    simp only [eval_leading_24_f_loop2.body,hi,↓reduceIte,lane_read _ _ hi,eb,ev,ez,ey,bind_ok,bind_lift]

theorem leading_first (s : State24) (hs : valid24 s) :
    ∃ y, eval_leading_24_f_loop1 s 0#usize = Result.ok y ∧ valid24 y ∧
      ∀ j, absF (laneAt y j) = lead24 initial0 j (absF (laneAt s j)) := by
  apply lane_layer (body := eval_leading_24_f_loop1.body) (f := lead24 initial0) _ s hs
  refine ⟨fun t i ht hi => (leading_updates t i ht hi).1,?_⟩
  intro t i hi
  simp only [eval_leading_24_f_loop1.body,hi,↓reduceIte]

theorem leading_second (s : State24) (hs : valid24 s) :
    ∃ y, eval_leading_24_f_loop2 s 0#usize = Result.ok y ∧ valid24 y ∧
      ∀ j, absF (laneAt y j) = lead24 initial1 j (absF (laneAt s j)) := by
  apply lane_layer (body := eval_leading_24_f_loop2.body) (f := lead24 initial1) _ s hs
  refine ⟨fun t i ht hi => (leading_updates t i ht hi).2,?_⟩
  intro t i hi
  simp only [eval_leading_24_f_loop2.body,hi,↓reduceIte]

#print axioms leading_constants
#print axioms leading_rows
#print axioms leading_updates
#print axioms leading_first
#print axioms leading_second
end
end V2.Refine
