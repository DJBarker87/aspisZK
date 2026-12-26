import Physical
noncomputable section
namespace V2.Coupling.Universal
open Aeneas Aeneas.Std AspisV2Prover Sound ProverRefine2 ProverRefine3
open aspis_statement.pool_v1.f5w24_trace
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

-- A raw modulus in the first owner absorption cannot survive the field round trip.
theorem rawWord (tr : Trace24) (cell : (traceCell tr 0 12).val = p) :
    ¬Trace24WF tr ∧ Prover7.trace (rowsOf tr) ≠ tr := by
  have bad : ¬Trace24WF tr := fun wf =>
    (Nat.ne_of_lt (wf.2.2 0 12 (by decide) (by decide))) cell
  exact ⟨bad,fun eq => bad (eq ▸ Prover7.traceWF (rowsOf tr))⟩

#print axioms rawWord
end V2.Coupling.Universal
