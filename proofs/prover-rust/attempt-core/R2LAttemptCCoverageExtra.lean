import R2LAttemptCCoverageTau

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

def coverageExtraQuotient (j : Usize) : Usize :=
  Classical.choose (UScalar.div_spec j (y := 28#usize) (by decide))

def coverageExtraRemainder (j : Usize) : Usize :=
  Classical.choose (query_spec_result (UScalar.rem_spec j (y := 28#usize) (by decide)))

theorem coverage_extra_div (j : Usize) :
    j / 28#usize = ok (coverageExtraQuotient j) ∧
      (coverageExtraQuotient j).val = j.val / 28 := by
  exact Classical.choose_spec (UScalar.div_spec j (y := 28#usize) (by decide))

theorem coverage_extra_rem (j : Usize) :
    j % 28#usize = ok (coverageExtraRemainder j) ∧
      (coverageExtraRemainder j).val = j.val % 28 := by
  exact Classical.choose_spec (query_spec_result (UScalar.rem_spec j (y := 28#usize) (by decide)))

/-- Only matching transported positions contribute. The selected base is alpha
8 or 9, with the native remainder-to-U64 power and all pow/add failures retained. -/
def coverageExtraAction (alpha : Array aspis_core.field.QM31 10#usize) (row : Usize)
    (v : aspis_core.field.QM31) (j : Usize) : Result aspis_core.field.QM31 := do
  let target ← prover.guard3.coverage_tau j
  if target = row then
    let address := Usize.wrapping_add 8#usize (coverageExtraQuotient j)
    let power ← aspis_core.field.QM31.pow alpha[address.val]!
      (UScalar.cast .U64 (coverageExtraRemainder j))
    aspis_core.field.QM31.add v power
  else ok v

theorem coverage_extra_alpha_bound (platform : I1.PlatformWord64) (j : Usize) (entered : j.val < 56) :
    Usize.wrapping_add 8#usize (coverageExtraQuotient j) < 10#usize := by
  have quotient := (coverage_extra_div j).2
  have small : (coverageExtraQuotient j).val < 2 := by omega
  have inc := I2.wrap_add_small platform 8#usize (coverageExtraQuotient j)
    (by change 8 + (coverageExtraQuotient j).val < 65536; omega)
  change (Usize.wrapping_add 8#usize (coverageExtraQuotient j)).val < 10
  rw [inc]
  change 8 + (coverageExtraQuotient j).val < 10
  omega

theorem guard3_coverage_extra_body_spec (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) (row : Usize)
    (v : aspis_core.field.QM31) (j : Usize) :
    prover.guard3.coverage_extra_loop.body alpha row v j =
      indexedStep 56 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageExtraAction alpha row) v j := by
  by_cases entered : j < 56#usize
  · simp only [prover.guard3.coverage_extra_loop.body, indexedStep,
      coverageExtraAction, entered, show j.val < 56 from entered, ite_true, Std.bind_assoc]
    apply congrArg (fun f => prover.guard3.coverage_tau j >>= f)
    funext target
    split
    · simp only [(coverage_extra_div j).1, (coverage_extra_rem j).1, lift, bind_ok]
      rw [I2.idx_ok29 alpha _ (coverage_extra_alpha_bound platform j entered), bind_ok]
    · simp only [bind_ok, lift]
  · simp only [prover.guard3.coverage_extra_loop.body, indexedStep,
      entered, show ¬j.val < 56 from entered, ite_false]

theorem guard3_coverage_extra_loop_spec (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) (row : Usize)
    (v : aspis_core.field.QM31) (j : Usize) :
    prover.guard3.coverage_extra_loop alpha row v j =
      indexedModel 56 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageExtraAction alpha row) (56-j.val) v j := by
  unfold prover.guard3.coverage_extra_loop
  simp only [guard3_coverage_extra_body_spec platform]
  exact indexed_loop_spec 56 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (coverageExtraAction alpha row) (indexed_usize_progress platform 56 (by decide)) v j

theorem guard3_coverage_extra_spec (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) (row : Usize) :
    prover.guard3.coverage_extra alpha row =
      indexedModel 56 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageExtraAction alpha row) 56 aspis_core.field.QM31.ZERO 0#usize := by
  exact guard3_coverage_extra_loop_spec platform alpha row aspis_core.field.QM31.ZERO 0#usize

#print axioms coverage_extra_div
#print axioms coverage_extra_rem
#print axioms coverage_extra_alpha_bound
#print axioms guard3_coverage_extra_body_spec
#print axioms guard3_coverage_extra_loop_spec
#print axioms guard3_coverage_extra_spec
end PTOP.R2L.C
end
