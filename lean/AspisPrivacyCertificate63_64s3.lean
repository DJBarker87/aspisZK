import AspisPrivacyCertificate63_64s2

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

/-- Actual attempt code on the reservation branch. Only the ADDED successful
entropy and stored nonce inputs are retained; the suffix is discharged. -/
theorem attempt_reservation64 {C D : Type} (s : CallInputs21 C D) (k : Nat) (store : Store) (sec : Secrets)
    (entropy_added : getSecrets (s.data k).coins (s.data k).available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce) :
    attempt33 s k store =
      .ask ((k,.statement,0),(ExtraFrame.statement s.publicInput.pubBytes).address) (fun pv =>
        .ask ((k,.precommit,0),(ExtraFrame.precommit s.publicInput.pubBytes s.variant pv sec.nonce).address)
          (fun _ => .done ⟨store,.terminal .reservation⟩)) := by
  unfold attempt33
  dsimp only [backbone21,attemptData7]
  rw [prelude_reservation64 _ _ _ _ _ _ _ sec entropy_added reserved_added]
  simp only [record33,AspisV8R19.OracleProgramOps.bind]
  congr 1
  funext pv
  congr 1
  funext bv
  obtain ⟨o,ho⟩ := afterPrelude_reservation64 k
    (attemptData7 (backbone21 s).data k store) s.publicInput s.history s.helper
    s.fallbackPadding (backbone21 s).encodeC2 (backbone21 s).maskSum
    (backbone21 s).arith4 (backbone21 s).arith5
    [((ExtraFrame.statement s.publicInput.pubBytes).address,pv),
     ((ExtraFrame.precommit s.publicInput.pubBytes s.variant pv sec.nonce).address,bv)]
    ⟨.Rejected .reservation,store,[ExtraFrame.statement s.publicInput.pubBytes,
      ExtraFrame.precommit s.publicInput.pubBytes s.variant pv sec.nonce]⟩
    sec entropy_added reserved_added rfl
  dsimp only [attemptData7,backbone21] at ho
  simp only [selectPadding14m] at *
  rw [ho]
  simp only [record33,AspisV8R19.OracleProgramOps.bind]
  exact congrArg Program.done (finishAttempt_reservation64 s
    (attemptData7 (backbone21 s).data k store) s.fallbackPadding _ o sec entropy_added reserved_added)

#print axioms attempt_reservation64
end PTOP.AspisPrivacyCertificate62
