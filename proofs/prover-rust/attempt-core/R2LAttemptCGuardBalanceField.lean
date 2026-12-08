import R2LAttemptCGuardBitCount
import R2LAttemptGuardField

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def guardNativeInactive (row : Usize) : Prop :=
  (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS[row.val/16]! &&&
    U16.wrapping_shl 1#u16 (guardRowBit row)) = 0#u16

/-- The native balancing loop is total on bounded columns and is precisely a
field subtraction on its visited interval. Canonicality is data evidence. -/
theorem guard_balance_loop_field (platform : I1.PlatformWord64)
    (column dependent : WeightColumn) (n i : Usize) (bound : n.val≤112)
    (cc : ∀ j,j<112 → CanonM31 column[j]!)
    (cd : ∀ j,j<112 → CanonM31 dependent[j]!) :
    ∃ out, prover.guard_balanced_column_loop1 n column dependent i = ok out ∧
      ∀ j,j<112 → CanonM31 out[j]! ∧
        absM31 out[j]! = if i.val≤j ∧ j<n.val
          then absM31 column[j]! - absM31 dependent[j]! else absM31 column[j]! := by
  rw [guard_balance_reduce_eq]
  obtain ⟨out,success,post⟩ := guard_reduce_column_field platform column dependent
    aspis_core.field.M31.ONE i n bound cc cd m31_one_canon
  refine ⟨out,success,?_⟩
  intro j hj
  simpa only [absM31_one,one_mul] using post j hj

/-- Source balancing, internally discharged bit/mask reads, and exact decoded
coordinates for every valid row. The column/rank limit is explicit. -/
theorem guard_balanced_column_field (platform : I1.PlatformWord64) (raw : GuardRaw) (row n : Usize)
    (rowBound : row.val<1024) (limit : n.val≤112)
    (canonical : ∀ r,r<1024 → ∀ j,j<112 → CanonM31 (raw[r]!)[j]!) :
    ∃ out, prover.guard_balanced_column raw row n = ok out ∧
      ∀ j,j<112 → CanonM31 out[j]! ∧
        absM31 out[j]! = if guardNativeInactive row ∧ j<n.val
          then absM31 (raw[row.val]!)[j]! - absM31 (raw[1023]!)[j]!
          else absM31 (raw[row.val]!)[j]! := by
  rw [guard_balanced_column_bits platform,if_pos rowBound]
  unfold guardNativeInactive
  by_cases inactive : (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS[row.val/16]! &&&
    U16.wrapping_shl 1#u16 (guardRowBit row)) = 0#u16
  · rw [if_pos inactive]
    obtain ⟨out,success,post⟩ := guard_reduce_column_field platform raw[row.val]! raw[1023]!
      aspis_core.field.M31.ONE 0#usize n limit
      (canonical row.val rowBound) (canonical 1023 (by decide)) m31_one_canon
    refine ⟨out,success,?_⟩
    intro j hj
    simpa only [show (0#usize).val=0 from rfl,Nat.zero_le,true_and,inactive,absM31_one,one_mul] using post j hj
  · rw [if_neg inactive]
    refine ⟨raw[row.val]!,rfl,?_⟩
    intro j hj
    simp only [inactive,false_and,ite_false]
    exact ⟨canonical row.val rowBound j hj,True.intro⟩

#print axioms guard_balance_loop_field
#print axioms guard_balanced_column_field
end PTOP.R2L.C
end
