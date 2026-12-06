import AspisPrivacyCertificate63_69ai

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeCollision30P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Successful local entropy excludes the two entropy rejection reasons
at the actual prelude. The ADDED facts name local success and rejection. -/
theorem prelude_success_not_entropy69 (H : Hash) (d : AttemptData) (pub : AspisRR.Public)
    (sec : Secrets) (why : Rejection)
    (entropy_added : getSecrets d.coins d.available = .ok sec)
    (rejection_added : (eval H (preludeProgram14m d pub)).2.outcome = .Rejected why) :
    why ≠ .entropyOS ∧ why ≠ .entropyZero := by
  rcases prelude_rejected43 H d pub why rejection_added with
    ⟨os,error_added,_⟩ | ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,_,kinds_added⟩
  · rw [entropy_added] at error_added
    cases error_added
  · simp
  · rcases kinds_added with rfl | rfl <;> simp

#print axioms prelude_success_not_entropy69
end PTOP.AspisPrivacyCertificate62
