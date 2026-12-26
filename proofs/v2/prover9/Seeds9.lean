import Statement9

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO.Exchange
open V2.Prover7.Withdrawal V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
noncomputable section
variable [t : Tape]
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def ctx : Bytes := [1] ++ publicBytes ++ (maskNonceBytes ++ pinnedFingerprintsBytes)

theorem context_exact : contextBytes = ctx := by
  rw [contextBytes, statement_digest, nonce_digest, octets_value, octets_value,
    bytes_blockOfBytes _ (by decide), bytes_blockOfBytes _ (by decide), pinnedFingerprints_list, ctx]

theorem binding_exact : binding = blockOfBytes bindBytes := by
  have key : bytes privateAttemptDom.val ++ publicKey ++ [2] ++ ctx = bindKey := by
    decide +kernel
  rw [binding,payload_eq,context_exact,key,t.answers.bind_eq]

theorem mask_seed :
    derive_state_only_mask_seed_from_entropy_ref alg () binding
      (attemptContext digest0 nonce) entropy = Result.ok (.Ok (blockOfBytes maskSeedBytes)) := by
  obtain ⟨enc,he,hb,_⟩ := context_eq
  refine (derive_mask_seed_refines alg () _ (pureDigest32_spec _) binding _ enc he entropy entropy_ne).trans ?_
  simp only [key_four,Array.val_to_slice,hb,context_exact,binding_exact,entropy_digest,mask_seed_domain_eq]
  rw [← t.answers.maskSeed_eq]
  apply congrArg Result.ok
  apply congrArg core.result.Result.Ok
  apply congrArg Tape.O
  decide +kernel

theorem legacy_key (j : U64) (bound : j.val < 2669) :
    maskExpanderBlockSpec Tape.O (blockOfBytes maskSeedBytes) j = legacyAt j.val := by
  rw [maskExpanderBlockSpec,key_three,Array.val_to_slice,Array.val_to_slice,
    u64_word_bytes,← t.answers.legacy_eq j.val bound,mask_expand_domain_eq]
  apply congrArg Tape.O
  exact congrArg (· ++ le64 j.val) (by decide +kernel)

theorem boundaries :
    state_only_mask_expander_block alg () (blockOfBytes maskSeedBytes) 0#u64 =
      Result.ok (blockOfBytes legacyFirst) ∧
    state_only_mask_expander_block alg () (blockOfBytes maskSeedBytes) 2668#u64 =
      Result.ok (blockOfBytes legacyLast) := by
  constructor <;> rw [state_only_mask_expander_block_refines alg () _ (pureDigest32_spec _),
    legacy_key _ (by decide)] <;> rfl

theorem salt_exact (tag : U8) : salt tag = Tape.O
    (V2.ZK.Hybrid.Lazy.Forest.domain ++ saltBindBytes ++ maskNonceBytes ++
    [byte tag] ++ le32 0 ++ leafSeedBytes) := by
  have key :
      V2.ZK.Hybrid.Lazy.Forest.Derivation.bindDomain ++ bindBytes ++
      (ctx ++ V2.ZK.Hybrid.Lazy.Forest.Derivation.descriptor) = saltBindKey := by decide +kernel
  change Tape.O (V2.ZK.Hybrid.Lazy.Forest.domain ++ octets (value (Tape.O
    (V2.ZK.Hybrid.Lazy.Forest.Derivation.bindDomain ++ octets (value binding) ++ (contextBytes ++ V2.ZK.Hybrid.Lazy.Forest.Derivation.descriptor)))) ++
    octets (value nonce) ++ [byte tag] ++ le32 0 ++ octets (value leaf)) = _
  rw [context_exact, octets_value binding, binding_exact, bytes_blockOfBytes bindBytes (by decide),
      key, t.answers.saltBind_eq, octets_value, bytes_blockOfBytes saltBindBytes (by decide),
      octets_value nonce, nonce_digest,bytes_blockOfBytes maskNonceBytes (by decide),octets_value,leaf_digest,
      bytes_blockOfBytes leafSeedBytes (by decide)]

theorem noise_seed : salt 126#u8 = blockOfBytes noiseSeedBytes := by
  rw [salt_exact,← t.answers.noiseSeed_eq]
  apply congrArg Tape.O
  decide +kernel

theorem helper_seed : salt 127#u8 = blockOfBytes helperSeedBytes := by
  rw [salt_exact,← t.answers.helperSeed_eq]
  apply congrArg Tape.O
  decide +kernel

def columnSeed (dom : Slice U8) := Tape.O (bytes dom.val ++ bytes (salt 127#u8).val ++ contextBytes)

theorem columns :
    columnSeed maskDDomain = blockOfBytes dSeedBytes ∧
    columnSeed h1PadDom = blockOfBytes h1SeedBytes ∧
    columnSeed h2PadDom = blockOfBytes h2SeedBytes := by
  simp only [columnSeed,helper_seed,context_exact,
    ← t.answers.dSeed_eq,← t.answers.h1Seed_eq,← t.answers.h2Seed_eq]
  refine ⟨?_,?_,?_⟩ <;> apply congrArg Tape.O <;> decide +kernel

theorem noise_key (k : ℕ) (hk : k < 8246) :
    Tape.O (traceNoiseKey (salt 126#u8) k) = noiseAt k := by
  rw [traceNoiseKey,noise_seed,octets_value,← t.answers.noise_eq k hk]
  apply congrArg Tape.O
  exact congrArg (· ++ le64 k) (by decide +kernel)

#print axioms context_exact
#print axioms binding_exact
#print axioms mask_seed
#print axioms legacy_key
#print axioms boundaries
#print axioms salt_exact
#print axioms noise_seed
#print axioms helper_seed
#print axioms columns
#print axioms noise_key
end
end V2.Prover9
