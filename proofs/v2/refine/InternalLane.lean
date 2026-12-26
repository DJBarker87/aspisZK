import InternalCoefficients
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


theorem diagonal_lane {f t} (diag : Diagonal f t)
    {sums : Wide5} {total : F} (sum : Good (limb sums) 24 total) {q : Quintic} (can : CanonF q) :
    ∃ a b c d e, red1 (f (limb sums 0) (limb q 0)) = Result.ok a ∧
      red1 (f (limb sums 1) (limb q 1)) = Result.ok b ∧
      red1 (f (limb sums 2) (limb q 2)) = Result.ok c ∧
      red1 (f (limb sums 3) (limb q 3)) = Result.ok d ∧
      red1 (f (limb sums 4) (limb q 4)) = Result.ok e ∧
      CanonF (five a b c d e) ∧
      absF (five a b c d e) = total + algebraMap M F t * absF q := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := can
  obtain ⟨a,e0,c0,r0⟩ := diag _ _ (sum.1 0 (by decide)) h0
  obtain ⟨b,e1,c1,r1⟩ := diag _ _ (sum.1 1 (by decide)) h1
  obtain ⟨c,e2,c2,r2⟩ := diag _ _ (sum.1 2 (by decide)) h2
  obtain ⟨d,e3,c3,r3⟩ := diag _ _ (sum.1 3 (by decide)) h3
  obtain ⟨e,e4,c4,r4⟩ := diag _ _ (sum.1 4 (by decide)) h4
  refine ⟨a,b,c,d,e,e0,e1,e2,e3,e4,⟨c0,c1,c2,c3,c4⟩,?_⟩
  rw [abs_five,r0,r1,r2,r3,r4,eval5_add,← sum.2,evalW,absF]
  simp only [eval5,map_mul]
  ring

theorem shift_table (i : Usize) (hi : i.val < 23) :
    ∃ v, Array.index_usize INTERNAL_SHIFTS_24 i = Result.ok v ∧
      (core.convert.num.FromU32U8.from v).val = i.val := by
  have tab : ∀ j : Fin 23, (core.convert.num.FromU32U8.from
      (INTERNAL_SHIFTS_24.val[j.val]'(by rw [INTERNAL_SHIFTS_24.property]; exact j.isLt))).val = j.val := by
    simp only [INTERNAL_SHIFTS_24,Array.make_val]
    decide
  have lt : i.val < INTERNAL_SHIFTS_24.val.length := by rw [INTERNAL_SHIFTS_24.property]; exact hi
  exact ⟨_,by simp [Array.index_usize,List.getElem?_eq_getElem lt],tab ⟨i.val,hi⟩⟩

#print axioms diagonal_lane
#print axioms shift_table
end
end V2.Refine
