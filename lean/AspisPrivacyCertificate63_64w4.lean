import AspisPrivacyCertificate63_64w3

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- A zero-entropy rejection reads no oracle coordinate. -/
theorem prelude_eval_entropyZero64 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (entropy_added : getSecrets d.coins d.available = .error false) :
    eval H (preludeProgram14m d x) = ([],⟨.Rejected .entropyZero,d.store,[]⟩) := by
  simp only [preludeProgram14m,preludeCode,entropy_added,Bool.false_eq_true,ite_false,eval]

/-- Full native call after two refused masks and a zero-entropy terminal.
ADDED mask0_added/mask1_added and entropy2_added are the three local input
branches. Later attempts are not evaluated. -/
theorem call_eval_two_masks64 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (n k : Nat) (store : Store)
    (mask0_added : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.outcome = .Rejected .maskExhausted)
    (mask1_added : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data (k+1)
      (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.store) s.publicInput)).2.outcome = .Rejected .maskExhausted)
    (entropy2_added : getSecrets (s.data (k+2)).coins (s.data (k+2)).available = .error false) :
    let p0 := eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)
    let p1 := eval H (preludeProgram14m (attemptData7 (backbone21 s).data (k+1) p0.2.store) s.publicInput)
    eval H (callCode21 s (n+3) k store) =
      (p0.1++p1.1,⟨p1.2.store,.terminal .entropyZero,
        [⟨k,p0.1,⟨p0.2.store,.refused .maskExhausted⟩⟩,
         ⟨k+1,p1.1,⟨p1.2.store,.refused .maskExhausted⟩⟩,
         ⟨k+2,[],⟨p1.2.store,.terminal .entropyZero⟩⟩]⟩) := by
  let p0 := eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)
  let p1 := eval H (preludeProgram14m (attemptData7 (backbone21 s).data (k+1) p0.2.store) s.publicInput)
  have a0 := attempt_eval_rejected64 H s k store .maskExhausted mask0_added
  have a1 := attempt_eval_rejected64 H s (k+1) p0.2.store .maskExhausted mask1_added
  have p2 := prelude_eval_entropyZero64 H (attemptData7 (backbone21 s).data (k+2) p1.2.store) s.publicInput entropy2_added
  have a2 := attempt_eval_rejected64 H s (k+2) p1.2.store .entropyZero (by rw [p2])
  change eval H (attemptCode21 s k store) = (p0.1,⟨p0.2.store,.refused .maskExhausted⟩) at a0
  change eval H (attemptCode21 s (k+1) p0.2.store) = (p1.1,⟨p1.2.store,.refused .maskExhausted⟩) at a1
  rw [p2] at a2
  change eval H (attemptCode21 s (k+2) p1.2.store) = ([],⟨p1.2.store,.terminal .entropyZero⟩) at a2
  change eval H (callCode21 s (n+3) k store) = _
  simp only [callCode21,eval_bind,record_eval,a0,preludeFailure21,a1,
    show k+1+1 = k+2 by omega,a2,p2,eval,List.append_nil,terminalCall21,terminalOutcome21,prependAttempt21,List.append_assoc]
  rfl

#print axioms prelude_eval_entropyZero64
#print axioms call_eval_two_masks64
end PTOP.AspisPrivacyCertificate62
