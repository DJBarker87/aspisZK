import AspisPrivacyCertificate63_64s3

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

/-- No later attempt or coin is consulted by this actual stopping call.
The three ADDED hypotheses name admission, entropy success and a store entry. -/
theorem guarded_reservation64 {C D : Type} (s : CallInputs21 C D) (store : Store) (sec : Secrets)
    (precheck_added : publicPrecheck21 s = true)
    (entropy_added : getSecrets (s.data 0).coins (s.data 0).available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce) :
    guarded33 s store =
      .ask ((0,.statement,0),(ExtraFrame.statement s.publicInput.pubBytes).address) (fun pv =>
        .ask ((0,.precommit,0),(ExtraFrame.precommit s.publicInput.pubBytes s.variant pv sec.nonce).address)
          (fun bv => .done (terminalCall21 0
            [((ExtraFrame.statement s.publicInput.pubBytes).address,pv),
             ((ExtraFrame.precommit s.publicInput.pubBytes s.variant pv sec.nonce).address,bv)]
            ⟨store,.terminal .reservation⟩))) := by
  simp only [guarded33,precheck_added,ite_true,call33,
    attempt_reservation64 s 0 store sec entropy_added reserved_added,
    record33,AspisV8R19.OracleProgramOps.bind]

/-- The source's exact guard class is constant on this branch for every hash,
including its tape-reconstructed hash. No class equation is assumed. -/
theorem evaluatedPattern_reservation64 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (n k : Nat) (store : Store) (sec : Secrets)
    (entropy_added : getSecrets (s.data k).coins (s.data k).available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce) :
    evaluatedPattern21 H s (n+1) k store = .inr ⟨0,Fin.elim0,.inl .reservation⟩ := by
  rw [evaluatedPattern21]
  unfold attemptAnswers21
  rw [← erase_attempt33,attempt_reservation64 s k store sec entropy_added reserved_added]
  rfl

#print axioms guarded_reservation64
#print axioms evaluatedPattern_reservation64
end PTOP.AspisPrivacyCertificate62
