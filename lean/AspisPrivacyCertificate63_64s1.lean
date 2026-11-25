import AspisPrivacyCertificate63_64s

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

/-- Reconstructing the reservation result does not require answer consistency.
The ADDED premises are the successful entropy input and duplicate nonce. -/
theorem prelude_eval_reservation64 (st : Statement) (w : Witness) (coins : Coins)
    (enc : Encoder480) (available : Fin 16 → Bool) (store : Store) (sec : Secrets) (H : Hash)
    (entropy_added : getSecrets coins available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce) :
    (eval H (preludeCode st w coins enc available store)).2 =
      ⟨.Rejected .reservation,store,[ExtraFrame.statement st.pub.pubBytes,
        ExtraFrame.precommit st.pub.pubBytes st.variant (H (ExtraFrame.statement st.pub.pubBytes).address) sec.nonce]⟩ := by
  rw [← erase_prelude33 0, prelude_reservation64 0 st w coins enc available store sec entropy_added reserved_added]
  rfl

/-- The actual result classifier retains reservation even for an arbitrary
received list and suffix result. No assumption about the suffix is needed. -/
theorem finishAttempt_reservation64 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6) (sec : Secrets)
    (entropy_added : getSecrets d.coins d.available = .ok sec)
    (reserved_added : ∃ old ∈ d.store, old.2 = sec.nonce) :
    finishAttempt21 s d pad rs o = ⟨d.store,.terminal .reservation⟩ := by
  simp only [finishAttempt21,prefixRun7,
    prelude_eval_reservation64 _ _ _ _ _ _ sec _ entropy_added reserved_added,preludeFailure21]

#print axioms prelude_eval_reservation64
#print axioms finishAttempt_reservation64
end PTOP.AspisPrivacyCertificate62
