import AspisPrivacyCertificate56aP

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP.AspisPrivacyCertificate56aP
set_option autoImplicit false

/-- Two values in the same address window coincide. ADDED facts are the
local two memberships; no execution, inventory or producer fact is used. -/
theorem windows_equal69 (P : Nat) (a : Bytes) (v w : State)
    (left_added : v ∈ windows56 P a) (right_added : w ∈ windows56 P a) : v = w := by
  unfold windows56 at left_added right_added
  cases offset_added : winOff56 P (PTOP.ComposeWidths35P.kindOf35 P a) with
  | none => simp only [offset_added,List.not_mem_nil] at left_added
  | some offset =>
    simp only [offset_added,List.mem_singleton] at left_added right_added
    exact left_added.trans right_added.symm

#print axioms windows_equal69
end PTOP.AspisPrivacyCertificate62
