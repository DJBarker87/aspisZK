import Inputs8
import Statement8

namespace V2.Prover8
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO.Exchange
open V2.Prover7.Withdrawal V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def ctx : Bytes := [1] ++ publicBytes ++ (maskNonceBytes ++ pinnedFingerprintsBytes)

theorem context_exact : contextBytes = ctx := by
  rw [contextBytes, statement_digest, nonce_digest, octets_value, octets_value,
    bytes_blockOfBytes _ (by decide), bytes_blockOfBytes _ (by decide), pinnedFingerprints_list, ctx]

theorem binding_exact : binding = blockOfBytes bindBytes := by
  have key : bytes privateAttemptDom.val ++ recorded ++ [2] ++ ctx = bindKey8 := by
    decide +kernel
  rw [binding,payload_eq,context_exact,key,sha256Real,bind_hash]

theorem mask_seed :
    derive_state_only_mask_seed_from_entropy_ref alg () binding
      (attemptContext digest0 nonce) entropy = Result.ok (.Ok (blockOfBytes maskSeedBytes)) := by
  obtain ⟨enc,he,hb,_⟩ := context_eq
  refine (derive_mask_seed_refines alg () _ (pureDigest32_spec _) binding _ enc he entropy entropy_ne).trans ?_
  simp only [
    key_four,Array.val_to_slice,hb,
    context_exact,binding_exact,entropy_digest,mask_seed_domain_eq]
  simp only [sha256Real, ← maskSeed_hash]
  apply congrArg Result.ok
  apply congrArg core.result.Result.Ok
  apply congrArg blockOfBytes
  apply congrArg Sha256.hashBytes
  decide +kernel

theorem boundaries :
    state_only_mask_expander_block alg () (blockOfBytes maskSeedBytes) 0#u64 =
      Result.ok (blockOfBytes expandStartBytes) ∧
    state_only_mask_expander_block alg () (blockOfBytes maskSeedBytes) 2668#u64 =
      Result.ok (blockOfBytes expandEndBytes) := by
  constructor
  · rw [state_only_mask_expander_block_refines alg () _ (pureDigest32_spec _),
        maskExpanderBlockSpec, key_three, mask_expand_domain_eq, sha256Real, ← expandStart_hash]
    congr 3
    decide +kernel
  · rw [state_only_mask_expander_block_refines alg () _ (pureDigest32_spec _),
        maskExpanderBlockSpec, key_three, mask_expand_domain_eq, sha256Real, ← expandEnd_hash]
    congr 3
    decide +kernel

theorem salt_key :
    V2.ZK.Hybrid.Lazy.Forest.Derivation.bindDomain ++ bindBytes ++ (ctx ++ V2.ZK.Hybrid.Lazy.Forest.Derivation.descriptor) = saltBindKey8 := by
  decide +kernel

theorem salt_exact (tag : U8) : salt tag = sha256Real
    (V2.ZK.Hybrid.Lazy.Forest.domain ++ saltBindBytes ++ maskNonceBytes ++
    [byte tag] ++ le32 0 ++ leafSeedBytes) := by
  change sha256Real (V2.ZK.Hybrid.Lazy.Forest.domain ++ octets (value (sha256Real
    (V2.ZK.Hybrid.Lazy.Forest.Derivation.bindDomain ++ octets (value binding) ++ (contextBytes ++ V2.ZK.Hybrid.Lazy.Forest.Derivation.descriptor)))) ++
    octets (value nonce) ++ [byte tag] ++ le32 0 ++ octets (value V2.Prover7.Withdrawal.leaf)) = _
  rw [context_exact, octets_value binding, binding_exact, bytes_blockOfBytes bindBytes (by decide),
      salt_key, octets_value, bytes_sha256Real, saltBind_hash, octets_value nonce,
      nonce_digest,bytes_blockOfBytes maskNonceBytes (by decide),octets_value,leaf_digest,
      bytes_blockOfBytes leafSeedBytes (by decide)]

theorem noise_seed : salt 126#u8 = blockOfBytes noiseSeedBytes := by
  rw [salt_exact,sha256Real,← noiseSeed_hash]
  congr 2

theorem helper_seed : salt 127#u8 = blockOfBytes helperSeedBytes := by
  rw [salt_exact,sha256Real,← helperSeed_hash]
  congr 2

def columnSeed (dom : Slice U8) := sha256Real (bytes dom.val ++ bytes (salt 127#u8).val ++ contextBytes)

theorem columns :
    columnSeed maskDDomain = blockOfBytes dSeedBytes ∧
    columnSeed h1PadDom = blockOfBytes h1SeedBytes ∧
    columnSeed h2PadDom = blockOfBytes h2SeedBytes := by
  simp only [columnSeed,helper_seed,context_exact,sha256Real,
    ← dSeed_hash,← h1Seed_hash,← h2Seed_hash]
  refine ⟨?_,?_,?_⟩ <;> congr 2 <;> decide +kernel

#print axioms context_exact
#print axioms binding_exact
#print axioms mask_seed
#print axioms boundaries
#print axioms salt_key
#print axioms salt_exact
#print axioms noise_seed
#print axioms helper_seed
#print axioms columns
end
end V2.Prover8
