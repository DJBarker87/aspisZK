import ShortDot
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


end
end V2.Refine
-- Uses V2.Sound.IOP.Payment.{partialConstants,intRC,quadRC,doubleRC} from P6/P8.

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


def rc24 (n : ℕ) := INTERNAL_24.val[n]?.getD default

theorem rc24_read (i : Usize) (hi : i.val < 22) :
    Array.index_usize INTERNAL_24 i = Result.ok (rc24 i.val) := by
  have lt : i.val < INTERNAL_24.val.length := by rw [INTERNAL_24.property]; exact hi
  simp [rc24,Array.index_usize,List.getElem?_eq_getElem lt]

theorem rc24_canon (i : ℕ) (hi : i < 22) : CanonM31 (rc24 i) := by
  have all : INTERNAL_24.val.all (fun v => decide (v.val < p)) = true := by
    rw [INTERNAL_24]
    decide
  rw [List.all_eq_true] at all
  have lt : i < INTERNAL_24.val.length := by rw [INTERNAL_24.property]; exact hi
  simp only [rc24,List.getElem?_eq_getElem lt,Option.getD_some]
  unfold CanonM31
  exact of_decide_eq_true (all _ (List.getElem_mem _))

theorem rc24_value (i : ℕ) (hi : i < 22) : baseWeight (rc24 i) = intRC i := by
  have table : INTERNAL_24.val.map (fun v => v.val) = partialConstants := by
    rw [INTERNAL_24]
    rfl
  have lt : i < INTERNAL_24.val.length := by rw [INTERNAL_24.property]; exact hi
  simp only [baseWeight,rc24,intRC,← table,List.getElem?_map,List.getElem?_eq_getElem lt,
    Option.map_some,Option.getD_some,absM31,map_natCast]

theorem rc24_assert (i : Usize) (hi : i.val < 22) :
    massert (i < 22#usize) = Result.ok () := by
  simp [massert,show i < 22#usize from hi]

#print axioms rc24_read
#print axioms rc24_canon
#print axioms rc24_value
#print axioms rc24_assert
end
end V2.Refine
