import PoseidonDot
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential
open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24


abbrev Lanes (α : Type) := Array α 24#usize
def laneAt {α : Type} (s : Lanes α) (j : Fin 24) : α :=
  s.val[j.val]'(by rw [s.property]; exact j.isLt)

def initial2 := EXTERNAL_INITIAL_24.val[2]'(by rw [EXTERNAL_INITIAL_24.property]; decide)
def final0 := EXTERNAL_FINAL_24.val[0]'(by rw [EXTERNAL_FINAL_24.property]; decide)
def final2 := EXTERNAL_FINAL_24.val[2]'(by rw [EXTERNAL_FINAL_24.property]; decide)

theorem lane_read {α : Type} (s : Lanes α) (i : Usize) (hi : i.val < 24) :
    Array.index_usize s i = Result.ok (laneAt s ⟨i.val,hi⟩) := by
  have e : i.val < s.val.length := by rw [s.property]; exact hi
  simp [Array.index_usize,laneAt,List.getElem?_eq_getElem e]

theorem lane_write {α : Type} (s : Lanes α) (i : Usize) (hi : i.val < 24) (v : α) :
    ∃ y, Array.update s i v = Result.ok y ∧
      ∀ j, laneAt y j = if j.val = i.val then v else laneAt s j := by
  have e : i.val < s.val.length := by rw [s.property]; exact hi
  refine ⟨Aeneas.Std.Array.set s i v,by simp [Array.update,List.getElem?_eq_getElem e,Aeneas.Std.Array.set],?_⟩
  intro j
  simp [laneAt,List.getElem_set,eq_comm]

theorem full_constants (j : Fin 24) :
    CanonM31 (laneAt initial2 j) ∧ CanonM31 (laneAt final0 j) ∧ CanonM31 (laneAt final2 j) := by
  have check (s : Lanes U32) (h : s.val.all (fun v => decide (v.val < p)) = true) :
      CanonM31 (laneAt s j) := by
    rw [List.all_eq_true] at h
    unfold CanonM31 laneAt
    exact of_decide_eq_true (h _ (List.getElem_mem _))
  refine ⟨check _ ?_,check _ ?_,check _ ?_⟩
  all_goals simp only [initial2,final0,final2,EXTERNAL_INITIAL_24,EXTERNAL_FINAL_24,Array.make_val,List.getElem_cons_succ,List.getElem_cons_zero]
  all_goals decide

#print axioms lane_read
#print axioms lane_write
#print axioms full_constants
end
end V2.Refine
