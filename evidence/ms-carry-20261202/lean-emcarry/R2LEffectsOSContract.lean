import R2LEffectsWalletLaw
import R2LEffectsCallerKeys

noncomputable section
namespace PTOP.R2L
open Classical
open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
set_option autoImplicit false

/-- Full named sampling obligation. At the top, O is the finite oracle table.
The SAME marginal laws are used for every witness w; the joint formula states
independence from that witness and the uniformly sampled oracle. None of these
fields follows from compilation or from a deterministic OS external constant. -/
structure OSJointLaw264 {F E W O : Type} [Field F] [Field E] [Fintype O]
    (m : ModelData F E) (joint : W → O → PC50 → ℚ) : Prop where
  nonneg : ∀ cn b, 0 ≤ m.nu cn b
  total : ∀ cn, ∑ b, m.nu cn b = 1
  product : ∀ pc, m.mu pc = ∏ cn, m.nu cn (pc cn)
  nonce_min_entropy : ∀ cn, nonceKey63 cn → ∀ b, m.nu cn b ≤ 1 / (2^190 : ℚ)
  private_uniform : ∀ cn, ¬ nonceKey63 cn → ∀ b, m.nu cn b = 1 / (2^256 : ℚ)
  oracle_witness_independent : ∀ w table pc, joint w table pc = (1 / (Fintype.card O : ℚ)) * m.mu pc

/-- The full environment law supplies the old mathematical wallet hypothesis;
it is not derived from the emitted code. -/
theorem os_joint_wallet {F E W O : Type} [Field F] [Field E] [Fintype O]
    (m : ModelData F E) (joint : W → O → PC50 → ℚ) (law : OSJointLaw264 m joint) :
    WalletSamplingLaw m := by
  refine ⟨law.nonneg,law.total,law.product,?_,law.nonce_min_entropy⟩
  intro cn nonkey b
  rw [law.private_uniform cn nonkey b]
  simp only [class_width50,Nat.cast_pow,Nat.cast_ofNat,le_refl]

/-- The exact coordinate cardinalities are facts of PC50, not assumptions of
OSJointLaw264: eight nonce coordinates and 256 other 256-bit coordinates. -/
theorem os_joint_coordinate_counts {F E W O : Type} [Field F] [Field E] [Fintype O]
    (m : ModelData F E) (joint : W → O → PC50 → ℚ) (law : OSJointLaw264 m joint) :
    Fintype.card CoinCoord50 = 264 ∧
    ((Finset.univ : Finset CoinCoord50).filter nonceKey63).card = 8 ∧
    ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬ nonceKey63 cn)).card = 256 := by
  exact ⟨coinCoord_card50,nonceKey_card63,nonNonce_card63⟩

/-- This is a contract for the INTERPRETATION of HostSha256, whose source
wrapper calls host_hashv. It is not an equation making the literal OS function
accept an oracle. Occurrence accounting is supplied separately by Programs. -/
structure DigestOracleInterpretation (digest : aspis_core.digest.Digest32 Hash) : Prop where
  read : ∀ oracle parts, digest.digest oracle parts =
    ok (sourceState (oracle (digestAddress parts)))
  read_into : ∀ oracle parts out, digest.digest_into oracle parts out =
    ok (sourceState (oracle (digestAddress parts)))

/-- Exact OS-fill interpretation: one 64-byte pair per reached fill, including
zero draws and terminal OS errors, with the existing shared attempt/draw cursor. -/
def EntropyTapeInterpretation
    (entropy : aspis_prover.state_only_entropy.EntropySource CallEntropyState)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error) : Prop :=
  ∀ state buffer, entropy.fill state buffer = (callEntropy available failure).fill state buffer

/-- Detailed OS attachment obligation, not a proof of source/model equality.
The observation equation compares native and interpreted executions of the SAME
source with its full filesystem and post-pack outcomes. Construction of those
experiments and their ordered oracle trace is still a source-proof obligation. -/
structure OSAttachment264 {F E W O Sample : Type} [Field F] [Field E] [Fintype O]
    (m : ModelData F E) (h : PublicationHarness CallEntropyState)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (joint : W → O → PC50 → ℚ) (interpreted native : Sample → Bool) : Prop where
  sampling : OSJointLaw264 m joint
  host_sha256 : DigestOracleInterpretation h.digest
  os_entropy : EntropyTapeInterpretation h.entropy available failure
  initial_cursor : ∀ pc, h.initialEntropy pc = initialCallEntropy pc
  caller_keys : CallerKeysBinding h
  observations : OSRandomnessAttachment interpreted native

/-- The named chosen digest satisfies its interpretation contract. This says
nothing about the actual host hash implementation or its probabilistic law. -/
theorem oracle_digest_interpretation : DigestOracleInterpretation oracleDigest := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem call_entropy_interpretation (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error) :
    EntropyTapeInterpretation (callEntropy available failure) available failure := fun _ _ => rfl

#print axioms os_joint_wallet
#print axioms os_joint_coordinate_counts
#print axioms oracle_digest_interpretation
#print axioms call_entropy_interpretation
end PTOP.R2L
end
