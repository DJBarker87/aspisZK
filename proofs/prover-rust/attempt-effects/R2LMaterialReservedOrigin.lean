import R2LMaterialSeedPrograms

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- The reserved carrier's actual origin. No source seed, salt seed, binding,
nonce or context identity is adopted as a premise. Every opaque zeroizing
operation is an executed equation, with no assertion of its library law. -/
def ReservedSeedOrigin {H : Type} (dg : aspis_core.digest.Digest32 H)
    (attempt : StateOnlyAttemptSecrets) (hash : H) (binding : Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (reserved : ReservedStateOnlyAttemptSecrets) : Prop :=
  reserved.mask_nonce = attempt.mask_nonce ∧
  reserved.precommit_binding = binding ∧ reserved.reserved_context = context ∧
  reserved.leaf_salt_seed = attempt.leaf_salt_seed ∧
  ∃ (encoded : Array U8 81#usize) (entropy : Slice U8) (bytes : Array U8 32#usize)
    (erased : zeroize.Zeroizing (Array U8 32#usize)),
    aspis_core.state_only_hiding.StateOnlyHidingContext.encode context = ok encoded ∧
    zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok entropy ∧
    dg.digest hash (sourceSeedParts binding encoded entropy) = ok bytes ∧
    zeroize.Zeroizing.new
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      bytes = ok reserved.source_mask_seed ∧
    zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok erased

theorem finish_reserved_origin {H : Type} (dg : aspis_core.digest.Digest32 H)
    (attempt : StateOnlyAttemptSecrets) (hash : H) (binding : Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (reserved : ReservedStateOnlyAttemptSecrets)
    (success : finishReserved dg attempt hash binding context = ok reserved) :
    ReservedSeedOrigin dg attempt hash binding context reserved := by
  unfold finishReserved at success
  obtain ⟨encoded,he,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨entropy,hr,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨bytes,hb,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨seed,hs,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨erased,hz,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  exact ⟨rfl,rfl,rfl,rfl,encoded,entropy,bytes,erased,he,hr,hb,hs,hz⟩

end PTOP.R2L.Material
end
