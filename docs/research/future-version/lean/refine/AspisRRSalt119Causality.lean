import AspisRRSalt117Window

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt119
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.OracleResampling
open AspisV8R19.SourceDuplexStep

open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

/-- A candidate selected after seeing the label can copy it into one window. -/
theorem post_read_copy (label : State) :
    Round56.SuppliedLabel (bytes label) label ∧ (bytes label).length - 31 = 1 := by
  constructor
  · exact ⟨0, by simp [bytes_length], by simp [bytes_length]⟩
  · simp [bytes_length]

/-- Freshness of a label by itself does not bound a candidate selected after it. -/
theorem post_read_copy_mass :
    mean (fun label : State => if Round56.SuppliedLabel (bytes label) label then (1 : ℚ) else 0) = 1 := by
  have h : (fun label : State => if Round56.SuppliedLabel (bytes label) label then (1 : ℚ) else 0) =
      (fun _ : State => (1 : ℚ)) := by
    funext label
    simp [(post_read_copy label).1]
  rw [h, mean_const]

/-- The one-window estimate fails for this post-read candidate. -/
theorem post_read_copy_not_bounded :
    ¬ mean (fun label : State => if Round56.SuppliedLabel (bytes label) label then (1 : ℚ) else 0) ≤
      (1 : ℚ) / (2 : ℚ)^256 := by
  rw [post_read_copy_mass]
  norm_num

#print axioms post_read_copy
#print axioms post_read_copy_mass
#print axioms post_read_copy_not_bounded
end AspisRR.RoundSalt119
end
