import contracts.RuntimeSha256Value_digest
import AspisDigFrames

/-! Deployed SolanaDigest transport under the named runtime value contract.
Trace conclusions still concern the inspected DigCode reifications. -/
set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

 theorem solana_digest_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (self : SolanaDigest) (parts : Parts) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest self parts =
      (dig H).digest () parts := runtime parts

 theorem solana_digest_into_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (self : SolanaDigest) (parts : Parts) (old : DigestBytes) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into self parts old =
      (dig H).digest_into () parts old := runtime parts

 theorem solana_instance_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32 = dig H := by
  have hd : SolanaDigest.Insts.Aspis_coreDigestDigest32.digest = (dig H).digest := by
    funext self parts
    exact solana_digest_eq H runtime self parts
  have hi : SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into = (dig H).digest_into := by
    funext self parts old
    exact solana_digest_into_eq H runtime self parts old
  change aspis_core.digest.Digest32.mk _ _ _ = aspis_core.digest.Digest32.mk _ _ _
  congr 1

 theorem runtime_contract_iff_legacy (H : Oracle) :
    AspisContracts.RuntimeSha256Value.digest H ↔ SolanaDigestRealises H := by
  constructor
  · intro h self parts; exact h parts
  · intro h parts; exact h () parts

namespace Transcript
 theorem absorb_deployed_refines (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (s : State) (row : U8) (bounded : row.val < 96) (payload : Slice U8) :
    let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)
    aspis_r1_cost_probe.transcript.Transcript.absorb
        SolanaDigest.Insts.Aspis_coreDigestDigest32 ⟨bytesOf s, ()⟩ row payload =
        .ok ⟨bytesOf (H q), ()⟩ ∧
      DigCode.trace H (absorb ⟨bytesOf s, ()⟩ row payload) = [q] ∧
      (U8.wrapping_add 160#u8 row).val = 160 + row.val := by
  rw [solana_instance_eq H runtime]
  exact absorb_refines H s row bounded payload

 theorem block_deployed_refines (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (s : State) (row : U8) (bounded : row.val < 96) (payload : Slice U8) :
    let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)
    let a := H q
    aspis_r1_cost_probe.transcript.Transcript.block
        SolanaDigest.Insts.Aspis_coreDigestDigest32 ⟨bytesOf s, ()⟩ row payload =
        .ok (bytesOf (step H a).1, ⟨bytesOf (step H a).2, ()⟩) ∧
      DigCode.trace H (block ⟨bytesOf s, ()⟩ row payload) =
        [q, squeeze (bytes a), AspisV8R19.DuplexFrames.advance (bytes a)] ∧
      (U8.wrapping_add 160#u8 row).val = 160 + row.val := by
  rw [solana_instance_eq H runtime]
  exact block_refines H s row bounded payload

 theorem start_deployed_refines (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (s : State) (variant : Variant) :
    let q := AspisR1.RawTranscriptFrameBytes.reseed (byteOf (variantTag variant)) s
    aspis_r1_cost_probe.transcript.Transcript.new
        SolanaDigest.Insts.Aspis_coreDigestDigest32 () (bytesOf s) variant =
        .ok ⟨bytesOf (H q), ()⟩ ∧
      DigCode.trace H (start (bytesOf s) variant) = [q] := by
  rw [solana_instance_eq H runtime]
  exact start_refines H s variant

 theorem resume_deployed_refines (H : Oracle) (s : State) :
    aspis_r1_cost_probe.transcript.Transcript.resume
        SolanaDigest.Insts.Aspis_coreDigestDigest32 () (bytesOf s) =
        .ok ⟨bytesOf s, ()⟩ ∧
      DigCode.trace H (resume (bytesOf s)) = [] := by
  constructor <;> rfl
end Transcript
#print axioms solana_digest_eq
#print axioms solana_digest_into_eq
#print axioms solana_instance_eq
#print axioms runtime_contract_iff_legacy
#print axioms Transcript.absorb_deployed_refines
#print axioms Transcript.block_deployed_refines
#print axioms Transcript.start_deployed_refines
#print axioms Transcript.resume_deployed_refines
end AspisRefine
