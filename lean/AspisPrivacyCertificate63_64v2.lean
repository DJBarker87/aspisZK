import AspisPrivacyCertificate63_64v1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- One accepted word from the first expansion answer. -/
theorem sample_firstAccept64 (H : Hash) (source : Bool) (seed : State)
    (block0_added : answer H (.expand source seed 0) = firstAcceptBlock64) :
    sample H source seed 16 initial =
      ⟨some 0,⟨1,firstAcceptBlock64,1⟩,[.expand source seed 0]⟩ := by
  norm_num [sample,next,initial,block0_added,candidate_firstAccept64,modulus]

/-- The following required sample fails, sharing the seven remaining words
of the first answer and asking two more expansion blocks. -/
theorem sample_afterFirstAccept64 (H : Hash) (source : Bool) (seed : State)
    (block1_added : answer H (.expand source seed 1) = rejectBlock64)
    (block2_added : answer H (.expand source seed 2) = rejectBlock64) :
    sample H source seed 16 ⟨1,firstAcceptBlock64,1⟩ =
      ⟨none,⟨3,rejectBlock64,1⟩,[.expand source seed 1,.expand source seed 2]⟩ := by
  norm_num [sample,next,block1_added,block2_added,candidate_firstAccept64,candidate_reject64,modulus]

/-- Same failure value, but three expansion reads, at an arbitrary request
count of at least two. No concrete 21375-word stream is expanded. -/
theorem stream_delayed_reject64 (H : Hash) (source : Bool) (seed : State) (n : Nat)
    (block0_added : answer H (.expand source seed 0) = firstAcceptBlock64)
    (block1_added : answer H (.expand source seed 1) = rejectBlock64)
    (block2_added : answer H (.expand source seed 2) = rejectBlock64) :
    stream H source seed (n+2) initial =
      ⟨none,⟨3,rejectBlock64,1⟩,[.expand source seed 0,.expand source seed 1,.expand source seed 2]⟩ := by
  rw [stream,sample_firstAccept64 H source seed block0_added]
  dsimp only
  rw [stream,sample_afterFirstAccept64 H source seed block1_added block2_added]
  rfl

#print axioms sample_firstAccept64
#print axioms sample_afterFirstAccept64
#print axioms stream_delayed_reject64
end PTOP.AspisPrivacyCertificate62
