import AspisPoolSeedCreationPhysical

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Entire successful marker-helper domain: no creation leaves the runtime
unchanged; creation supplies a source-ordered physical trace whose refreshed
marker has the exact returned shortcut length, namely 208. This theorem does
not yet prove a frame for the other accounts or transport this length through
the later token CPI. -/
theorem marker_creation_physical
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (post : SignedInvocationPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute post)
    (unsignedPost : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      PhysicalAccountState → PhysicalAccountState)
    (before : PhysicalAccountState)
    (runtime out : processor.SolanaPoolCpiRuntimeV1)
    (program : solana_pubkey.Pubkey)
    (master account payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      runtime program master seeds account payer system planned rent = .ok (.Ok (marker,created),out)) :
    marker = planned ∧
    ((created = none ∧ out = runtime) ∨
      ∃ seed copy priorCalls last,
        SeedCreationShape payer account master seed
          aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          program priorCalls last ∧
        (∀ call ∈ priorCalls, seedCpiSucceeded (seedCreationInfos payer account master system)
          (seedCreationSeeds seeds) call) ∧
        execute last (seedCreationInfos payer account master system) (seedCreationSeeds seeds)
          1#usize = .ok (.Ok copy) ∧
        priorCalls.length ≤ 2 ∧
        let after := post last (seedCreationInfos payer account master system) (seedCreationSeeds seeds)
          (priorCalls.foldl (seedCpiPost unsignedPost post (seedCreationInfos payer account master system)
            (seedCreationSeeds seeds)) before)
        after account.key = copy ∧
        created = some aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES ∧
        (∀ n, created = some n → n.val = (after account.key).copied_data.deref.val.length)) := by
  obtain ⟨hm,hn | ⟨seed,copy,hcall,hcreated,preparation,hcheck,hne⟩⟩ :=
    marker_creation_result _ runtime out program master account payer system seeds planned marker rent created h
  · exact ⟨hm,Or.inl hn⟩
  · obtain ⟨priorCalls,last,hshape,hprior,hcall',hcount,hstate⟩ :=
      seed_creation_physical clone execute boundary post visible unsignedPost before runtime out
        payer account master system seed _ program seeds rent copy hcall
    have hsize := (marker_created_length _ runtime out program master account payer system seeds
      planned marker rent created h).2
    have hc : created = some aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES := by
      rcases hsize with ⟨hn,_⟩ | hc
      · rw [hn] at hcreated
        cases hcreated
      · exact hc
    refine ⟨hm,Or.inr ⟨seed,copy,priorCalls,last,hshape,hprior,hcall',hcount,hstate,hc,?_⟩⟩
    intro n hn
    have he := Option.some.inj (hn.symm.trans hcreated)
    rw [he,hstate]
    simp [alloc.vec.Vec.len,alloc.vec.Vec.deref,Slice.len,Usize.ofNatCore_val_eq]

#print axioms marker_creation_physical
end AspisRefine.Pool
