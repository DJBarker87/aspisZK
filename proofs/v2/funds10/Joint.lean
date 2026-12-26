import Sequence

set_option autoImplicit false
namespace V2.Funds10
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds5P.Pin5VerifierCpi

/-- Cross-crate agreement predicate for all 10 identical-signature SDK and
stdlib externals shared between `AspisV2Pool.*` and root `AspisV2.*`
(unified by construction in `docs/v2-128/pin5/joint_externals_pin5.py`). -/
structure JointExternalAgreement24 : Prop where
  deref_eq : ∀ {T : Type} (r : core.cell.Ref T),
    AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref r =
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref r
  from_utf8_eq : ∀ (s : Slice U8),
    AspisV2Pool.core.str.converts.from_utf8 s = core.str.converts.from_utf8 s
  hash_to_bytes_eq : ∀ (h : solana_hash.Hash),
    AspisV2Pool.solana_hash.Hash.to_bytes h = solana_hash.Hash.to_bytes h
  set_return_data_eq : ∀ (s : Slice U8),
    AspisV2Pool.solana_program.program.set_return_data s =
      solana_program.program.set_return_data s
  pubkey_eq_eq : ∀ (a b : solana_pubkey.Pubkey),
    AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b =
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b
  pubkey_as_ref_eq : ∀ (k : solana_pubkey.Pubkey),
    AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref k =
      solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref k
  pubkey_new_from_array_eq : ∀ (b : Array U8 32#usize),
    AspisV2Pool.solana_pubkey.Pubkey.new_from_array b =
      solana_pubkey.Pubkey.new_from_array b
  pubkey_to_bytes_eq : ∀ (k : solana_pubkey.Pubkey),
    AspisV2Pool.solana_pubkey.Pubkey.to_bytes k = solana_pubkey.Pubkey.to_bytes k
  bpf_loader_upgradeable_id_eq :
    AspisV2Pool.solana_sdk_ids.bpf_loader_upgradeable.id =
      solana_sdk_ids.bpf_loader_upgradeable.id
  hashv_eq : ∀ (s : Slice (Slice U8)),
    AspisV2Pool.solana_sha256_hasher.hashv s = solana_sha256_hasher.hashv s

/-- Every field of `JointExternalAgreement24` holds definitionally (`rfl`) by
construction under `docs/v2-128/pin5/joint_externals_pin5.py`. -/
theorem jointExternalAgreement24 : JointExternalAgreement24 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
   fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl⟩

/-- Project the two SHA-256 agreement fields from `JointExternalAgreement24`. -/
theorem JointExternalAgreement24.toJointSha256 (j : JointExternalAgreement24) :
    JointSha256Agreement :=
  ⟨j.hashv_eq, j.hash_to_bytes_eq⟩

/-- Unconditional cross-crate `binding_24` equality over V2-PIN-6 (`6449e344`
and `3083671b`), with zero `JointExternalAgreement24` or `JointSha256Agreement`
premise. -/
theorem cross_crate_binding_24_eq
    (profile release pool domain : Array U8 32#usize)
    (output_lane : U8) (checkpoint_sequence live_sequence : U64)
    (payment_bytes : Array U8 316#usize) :
    AspisV2.r1_pool_adapter_w24.binding_24 profile release pool domain
      output_lane checkpoint_sequence live_sequence payment_bytes =
    AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain
      output_lane checkpoint_sequence live_sequence (Array.to_slice payment_bytes) :=
  pin5_cross_crate_binding_24_eq profile release pool domain
    output_lane checkpoint_sequence live_sequence payment_bytes

/-- Downstream agreement for any `AcceptedW24` spend: by construction under
`pin5/joint_externals_pin5.py`, the verifier and Pool compute identical
`binding_24` digests, and Pool/verifier interpretations of `Pubkey.to_bytes`,
`Pubkey.eq`, `Ref.deref` (on `Slice U8`), `set_return_data`, and
`bpf_loader_upgradeable.id` coincide without any external-agreement premise. -/
theorem acceptedW24_joint_binding {p : PK} {q : Query}
    (acc : AcceptedW24 p q) :
    AcceptedW24 p q ∧
    (∀ profile release pool domain output_lane checkpoint_sequence live_sequence payment_bytes,
      AspisV2.r1_pool_adapter_w24.binding_24 profile release pool domain
        output_lane checkpoint_sequence live_sequence payment_bytes =
      AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain
        output_lane checkpoint_sequence live_sequence (Array.to_slice payment_bytes)) ∧
    (∀ k, AspisV2Pool.solana_pubkey.Pubkey.to_bytes k = solana_pubkey.Pubkey.to_bytes k) ∧
    (∀ a b, AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b =
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b) ∧
    (∀ r : core.cell.Ref (Slice U8),
      AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref r =
        core.cell.Ref.Insts.CoreOpsDerefDeref.deref r) ∧
    (∀ s, AspisV2Pool.solana_program.program.set_return_data s =
      solana_program.program.set_return_data s) ∧
    (AspisV2Pool.solana_sdk_ids.bpf_loader_upgradeable.id =
      solana_sdk_ids.bpf_loader_upgradeable.id) :=
  ⟨acc, cross_crate_binding_24_eq, fun _ => rfl, fun _ _ => rfl,
   fun _ => rfl, fun _ => rfl, rfl⟩

/-- Full `funds_pin5_w24` conclusion enriched with unconditional cross-crate
`binding_24` agreement (free of `JointExternalAgreement24` and free of the
4 legacy V1 adapter axioms). -/
theorem funds_pin5_w24_joint {p sys cb rb cl v s t es}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (run : HistoryW24 p sys v cb cl s t es) :
    FundsW24 p v s t es ∧
    ∀ q ∈ logOf es,
      AcceptedW24 p q ∧
      ∀ profile release pool domain output_lane checkpoint_sequence live_sequence payment_bytes,
        AspisV2.r1_pool_adapter_w24.binding_24 profile release pool domain
          output_lane checkpoint_sequence live_sequence payment_bytes =
        AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain
          output_lane checkpoint_sequence live_sequence (Array.to_slice payment_bytes) := by
  have f := funds_pin5_w24 sdk run
  exact ⟨f, fun q hq => ⟨f.authorisation q hq, cross_crate_binding_24_eq⟩⟩

#print axioms jointExternalAgreement24
#print axioms JointExternalAgreement24.toJointSha256
#print axioms cross_crate_binding_24_eq
#print axioms acceptedW24_joint_binding
#print axioms funds_pin5_w24_joint
end V2.Funds10
