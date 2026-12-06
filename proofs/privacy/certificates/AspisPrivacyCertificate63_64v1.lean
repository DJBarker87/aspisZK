import AspisPrivacyCertificate63_64v

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The actual first required sample exhausts after two expansion blocks.
ADDED block0_added/block1_added name the two received answers only. -/
theorem sample_reject64 (H : Hash) (source : Bool) (seed : State)
    (block0_added : answer H (.expand source seed 0) = rejectBlock64)
    (block1_added : answer H (.expand source seed 1) = rejectBlock64) :
    sample H source seed 16 initial =
      ⟨none,⟨2,rejectBlock64,8⟩,[.expand source seed 0,.expand source seed 1]⟩ := by
  norm_num [sample,next,initial,block0_added,block1_added,candidate_reject64,modulus]

/-- The whole stream stops at that first failed sample, independently of its
remaining request count. No large concrete stream is normalized. -/
theorem stream_reject64 (H : Hash) (source : Bool) (seed : State) (n : Nat)
    (block0_added : answer H (.expand source seed 0) = rejectBlock64)
    (block1_added : answer H (.expand source seed 1) = rejectBlock64) :
    stream H source seed (n+1) initial =
      ⟨none,⟨2,rejectBlock64,8⟩,[.expand source seed 0,.expand source seed 1]⟩ := by
  rw [stream,sample_reject64 H source seed block0_added block1_added]

#print axioms sample_reject64
#print axioms stream_reject64
end PTOP.AspisPrivacyCertificate62
