import AspisPoolDigestInverse

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.payment_relation

theorem common_validation_digests (p : CommonPublicV1)
    (hv : validate_common p = .ok (.Ok ())) :
    digest_is_canonical p.anchor_root = .ok true ∧
    digest_is_canonical p.nullifier = .ok true ∧ p.asset_id < aspis_core.field.P := by
  unfold validate_common at hv
  obtain ⟨b0,h0,hv⟩ := bind_ok_inv _ _ _ hv
  cases b0 <;> simp at hv
  obtain ⟨b1,h1,hv⟩ := bind_ok_inv _ _ _ hv
  cases b1 <;> simp at hv
  obtain ⟨cap,hcap,hv⟩ := bind_ok_inv _ _ _ hv
  split at hv
  · simp at hv
  · obtain ⟨b2,h2,hv⟩ := bind_ok_inv _ _ _ hv
    cases b2 <;> simp at hv
    obtain ⟨b3,h3,hv⟩ := bind_ok_inv _ _ _ hv
    cases b3 <;> simp at hv
    refine ⟨h2,h3,?_⟩
    simpa only [UScalar.lt_equiv] using hv

theorem transfer_validation_digests (p : PoolV1PrivateTransferPublicV1)
    (hv : validate_pool_v1_private_transfer_public_v1 p = .ok (.Ok ())) :
    validate_common ⟨p.pool,p.deployment_domain,p.anchor_sequence,p.anchor_root,p.nullifier,p.asset_id⟩ = .ok (.Ok ()) ∧
    digest_is_canonical p.recipient_commitment = .ok true ∧
    digest_is_canonical p.change_commitment = .ok true := by
  unfold validate_pool_v1_private_transfer_public_v1 transfer_common at hv
  simp only [bind_ok] at hv
  obtain ⟨r,hcommon,hv⟩ := bind_ok_inv _ _ _ hv
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hv
  | Ok unit =>
    cases unit
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hv
    obtain ⟨feeResult,hfee,hv⟩ := bind_ok_inv _ _ _ hv
    cases feeResult with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hv
    | Ok unit =>
      cases unit
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hv
      obtain ⟨b0,h0,hv⟩ := bind_ok_inv _ _ _ hv
      cases b0 <;> simp at hv
      obtain ⟨b1,h1,hv⟩ := bind_ok_inv _ _ _ hv
      cases b1 <;> simp at hv
      exact ⟨hcommon,h0,h1⟩

theorem withdrawal_validation_digests (p : PoolV1WithdrawalPublicV1)
    (hv : validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ())) :
    validate_common ⟨p.pool,p.deployment_domain,p.anchor_sequence,p.anchor_root,p.nullifier,p.asset_id⟩ = .ok (.Ok ()) ∧
    digest_is_canonical p.change_commitment = .ok true := by
  unfold validate_pool_v1_withdrawal_public_v1 withdrawal_common at hv
  simp only [bind_ok] at hv
  obtain ⟨r,hcommon,hv⟩ := bind_ok_inv _ _ _ hv
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hv
  | Ok unit =>
    cases unit
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hv
    obtain ⟨feeResult,hfee,hv⟩ := bind_ok_inv _ _ _ hv
    cases feeResult with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hv
    | Ok unit =>
      cases unit
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hv
      split at hv
      · simp at hv
      · obtain ⟨limit,hlimit,hv⟩ := bind_ok_inv _ _ _ hv
        split at hv
        · simp at hv
        · obtain ⟨b0,h0,hv⟩ := bind_ok_inv _ _ _ hv
          cases b0 <;> simp at hv
          obtain ⟨b1,h1,hv⟩ := bind_ok_inv _ _ _ hv
          cases b1 <;> simp at hv
          exact ⟨hcommon,h1⟩

#print axioms common_validation_digests
#print axioms transfer_validation_digests
#print axioms withdrawal_validation_digests
end AspisRefine.Pool
