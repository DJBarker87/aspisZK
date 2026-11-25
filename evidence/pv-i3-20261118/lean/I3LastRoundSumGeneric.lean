import I3LastRoundWords
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem last_round_sum_generic (oracle : (Nat → QM31Exact) → Nat → Polynomial QM31Exact) (base : Nat → QM31Exact) :
    sampleSumPolynomial
      (fun a => oracle (suffixBase base 9#u32 (U32.wrapping_sub 9#u32 9#u32) (I2.usizen9 a)
        (U32.wrapping_sub 9#u32 9#u32).val) (9#u32).val)
      (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 9#u32)).val=oracle base 9 := by
  simp only [last_round_remaining,last_round_assignments,show (1#usize).val=1 from rfl,
    sampleSumPolynomial,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    show (0#u32).val=0 from rfl,show (9#u32).val=9 from rfl,suffixBase]

#print axioms last_round_sum_generic
end I3
