import LeadingPowers
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

end
end V2.Refine

-- Uses V2.Sound.IOP.Payment definitions directly from P6/Parameters, P6/Poseidon, and P8/Poseidon.
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24


open V2.Sound.IOP.Payment

def ConstantRow (s : Lanes U32) (n : ℕ) :=
  s.val.map (fun x => x.val) = fullConstants[n]?.getD []

theorem initial_table :
    ConstantRow initial0 0 ∧ ConstantRow initial1 1 ∧
    ConstantRow initial2 2 ∧ ConstantRow initial3 3 := by
  simp only [ConstantRow,initial0,initial1,initial2,initial3,fullConstants,EXTERNAL_INITIAL_24,
    Array.make_val,List.getElem_cons_succ,List.getElem_cons_zero,List.map_cons,List.map_nil,
    UScalar.ofNatCore_val_eq,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
    and_self]

theorem final_table :
    ConstantRow final0 4 ∧ ConstantRow final1 5 ∧
    ConstantRow final2 6 ∧ ConstantRow final3 7 := by
  simp only [ConstantRow,final0,final1,final2,final3,fullConstants,EXTERNAL_FINAL_24,
    Array.make_val,List.getElem_cons_succ,List.getElem_cons_zero,List.map_cons,List.map_nil,
    UScalar.ofNatCore_val_eq,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
    and_self]

theorem constant_value {s n} (h : ConstantRow s n) (i : Fin 24) :
    algebraMap M F (absM31 (laneAt s i)) = extRC n i.val := by
  have hi : i.val < s.val.length := by rw [s.property]; exact i.isLt
  unfold ConstantRow at h
  simp only [extRC,← h,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,
    Option.getD_some,absM31,laneAt,map_natCast]

#print axioms initial_table
#print axioms final_table
#print axioms constant_value
end
end V2.Refine
