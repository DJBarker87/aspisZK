import AspisPrivacyCertificate63_66e

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def retryStore66 : Store := [(word36s 7,word36s 2)]

def retryFirstFrames66 (x : AspisRR.Public) (v : Fin 256) : Prelude.Trace :=
  [retryFrame66 x v 0,retryFrame66 x v 1,retryFrame66 x v 2,
   retryFrame66 x v 3,retryFrame66 x v 4]

/-- Exact native prelude of the first failed attempt. All ADDED hypotheses
are its original public check and its successful entropy result. -/
theorem retryPrelude66 (st : Statement) (w : Witness) (coins : Coins) (enc : Encoder480)
    (available : Fin 16 → Bool)
    (guard_added : sourcePublicCheck st.pub = true)
    (entropy_added : getSecrets coins available = .ok ⟨word36s 1,word36s 3,word36s 4⟩) :
    eval (retryHash66 st.pub st.variant) (preludeCode st w coins enc available retryStore66) =
      (reads (retryHash66 st.pub st.variant) (retryFirstFrames66 st.pub st.variant),
       ⟨.Rejected .maskExhausted,retryStore66 ++ [(word36s 7,word36s 1)],
         retryFirstFrames66 st.pub st.variant⟩) := by
  let H := retryHash66 st.pub st.variant
  have vals := retryHash_values66 st.pub st.variant guard_added
  have pv : answer H (.statement st.pub.pubBytes) = word36s 7 := vals 0
  have bv : answer H (.precommit st.pub.pubBytes st.variant (word36s 7) (word36s 1)) = indexState66 1 := vals 1
  have mv : answer H (maskFrame ⟨word36s 7,indexState66 1,word36s 1⟩ (word36s 3)) = indexState66 2 := vals 2
  have sample := sample_two_reject66 H (indexState66 2) (vals 3) (vals 4)
  have stream : stream H false (indexState66 2) 21375 initial =
      ⟨none,⟨2,secondReject66,8⟩,[.expand false (indexState66 2) 0,.expand false (indexState66 2) 1]⟩ := by
    rw [PVSim.Prelude.stream,sample]
  have reserved : ¬∃ old ∈ retryStore66, old.2 = word36s 1 := by
    simpa only [retryStore66,List.mem_singleton,exists_eq_left] using collision_nonces_ne64.symm
  rw [preludeCode_eval]
  change (let p := prelude st w coins H (eraseEncoder enc) available retryStore66; (reads H p.trace,finiteResult p)) = _
  simp only [prelude,entropy_added,pv,bv,reserve,if_neg reserved,material,mv,stream,finiteResult,finiteOutcome]
  rfl

/-- Native call core: one rejected mask then a reservation terminal. The
ADDED local hypotheses name those two reached prelude branches exactly. -/
theorem call_mask_reservation66 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (n k : Nat) (store : Store)
    (mask_added : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.outcome = .Rejected .maskExhausted)
    (reserve_added : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data (k+1)
      (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.store) s.publicInput)).2.outcome = .Rejected .reservation) :
    let p0 := eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)
    let p1 := eval H (preludeProgram14m (attemptData7 (backbone21 s).data (k+1) p0.2.store) s.publicInput)
    eval H (callCode21 s (n+2) k store) =
      (p0.1++p1.1,⟨p1.2.store,.terminal .reservation,
        [⟨k,p0.1,⟨p0.2.store,.refused .maskExhausted⟩⟩,
         ⟨k+1,p1.1,⟨p1.2.store,.terminal .reservation⟩⟩]⟩) := by
  let p0 := eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)
  let p1 := eval H (preludeProgram14m (attemptData7 (backbone21 s).data (k+1) p0.2.store) s.publicInput)
  have a0 := attempt_eval_rejected64 H s k store .maskExhausted mask_added
  have a1 := attempt_eval_rejected64 H s (k+1) p0.2.store .reservation reserve_added
  change eval H (attemptCode21 s k store) = (p0.1,⟨p0.2.store,.refused .maskExhausted⟩) at a0
  change eval H (attemptCode21 s (k+1) p0.2.store) = (p1.1,⟨p1.2.store,.terminal .reservation⟩) at a1
  change eval H (callCode21 s (n+2) k store) = _
  simp only [callCode21,eval_bind,record_eval,a0,a1,eval,List.append_nil,
    terminalCall21,terminalOutcome21,prependAttempt21,List.append_assoc]
  rfl

#print axioms retryPrelude66
#print axioms call_mask_reservation66
end PTOP.AspisPrivacyCertificate62
