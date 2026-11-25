import AspisPrivacyCertificate63_64s9

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Concrete sampler blocks for a source-level collision challenge. These are
mathematical values, not wallet keys or a new sampler/standard-library row. -/
def rejectBlock64 : State := fun _ => 255

def firstAcceptBlock64 : State := fun i => if i.val < 4 then 0 else 255

/-- Every masked word of an all-255 block is the unique rejected candidate. -/
theorem candidate_reject64 (w : Nat) : candidate rejectBlock64 w = modulus := by
  norm_num [candidate,littleWord,byteAt,rejectBlock64,modulus]

/-- The first word is accepted and the seven following words are rejected.
The bounded eight-word layout is discharged before any stream reduction. -/
theorem candidate_firstAccept64 (w : Nat) (word_added : w < 8) :
    candidate firstAcceptBlock64 w = if w = 0 then 0 else modulus := by
  interval_cases w <;> norm_num [candidate,littleWord,byteAt,firstAcceptBlock64,modulus]

#print axioms candidate_reject64
#print axioms candidate_firstAccept64
end PTOP.AspisPrivacyCertificate62
