import AspisMarkerSize32
import contracts.RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne

noncomputable section
namespace AspisRefine.State.MarkerSize32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Copy visibility is applied on the fold's actual predecessor, including
funding and allocation entries. No initial-state reset occurs between calls. -/
theorem seed_log_copy
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute signed)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (copy : account_write.AccountCopyV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (trace : LoggedSeedCalls solana payer account base system seed size owner seeds runtime copy after calls)
    (before : PhysicalAccountState) :
    fold unsigned signed verifier writePost before (calls.map Entry.pool) account.key = copy := by
  have index : Slice.index_usize (seedCreationInfos payer account base system) 1#usize = .ok account := by
    simp [seedCreationInfos,Array.to_slice,Array.make,Slice.index_usize,Slice.from_val]
  have copyCall : ∀ r s i,
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 r i (seedCreationInfos payer account base system)
        (seedCreationSeeds seeds) 1#usize = .ok (.Ok copy,s) →
      execute i (seedCreationInfos payer account base system) (seedCreationSeeds seeds)
        1#usize = .ok (.Ok copy) := by
    intro r s i hc
    unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 at hc
    obtain ⟨answer,ha,he⟩ := bind_ok_inv _ _ _ hc
    have he := congrArg Prod.fst (Result.ok_injective he)
    simp only at he
    rw [he,boundary] at ha
    exact ha
  cases trace with
  | create r s amount i builder call =>
    exact visible _ _ _ _ _ _ _ (copyCall _ _ _ call) index
  | allocate r m s a i ab ib ac call =>
    exact visible _ _ _ _ _ _ _ (copyCall _ _ _ call) index
  | fundAllocate r f a s amount t al i tb ab ib tc ac call =>
    exact visible _ _ _ _ _ _ _ (copyCall _ _ _ call) index

/-- The actual logged creation branch ends Pool-owned at exactly 208 bytes.
The log is obtained from source evaluation; it is not an input effect witness.
The no-creation branch is intentionally not asserted by this local theorem. -/
theorem created_marker_log_fields
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute signed)
    (before : PhysicalAccountState)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (program : solana_pubkey.Pubkey)
    (master account payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (n : Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged solana)
      (runtime,[]) program master seeds account payer system planned rent =
      .ok (.Ok (ready,some n),(after,calls))) :
    let state := fold unsigned signed verifier writePost before (calls.map Entry.pool)
    (state account.key).copied_owner = program ∧
    (state account.key).copied_data.deref.val.length = 208 ∧ n.val = 208 := by
  obtain ⟨_,hn | ⟨seed,copy,hcall,hcreated,preparation,hcheck,hne⟩⟩ :=
    marker_creation_result (logged solana) (runtime,[]) (after,calls) program master
      account payer system seeds planned ready rent (some n) h
  · cases hn.1
  · have hp : preparation = .PopulateProgramOwnedZeroed := by
      cases preparation <;>
        simp_all [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
          nullifier.NullifierMarkerPreparationV1.Insts.CoreCmpPartialEqNullifierMarkerPreparationV1.eq,
          nullifier.NullifierMarkerPreparationV1.read_discriminant]
    subst preparation
    obtain ⟨owner,length⟩ := populated_copy eqRow program account copy hcheck
    obtain ⟨recorded,he,trace⟩ := seed_creation_log solana clone payer account master system seed
      _ program seeds rent (runtime,[]) (after,calls) copy hcall
    simp only [List.nil_append] at he
    dsimp only
    rw [he,seed_log_copy execute boundary unsigned signed verifier writePost visible
      payer account master system seed _ program seeds runtime after copy recorded trace before]
    have he := Option.some.inj hcreated
    have hn := congrArg UScalar.val he
    refine ⟨owner,length,?_⟩
    have hn : n.val = copy.copied_data.deref.val.length := by
      simpa [alloc.vec.Vec.len,alloc.vec.Vec.deref,Slice.len] using hn
    exact hn.trans length

/-- A successful zero-call branch still executes the populated-marker recheck.
It does not merely trust the cached planner classification. -/
theorem no_creation_recheck {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (r s : R)
    (program : solana_pubkey.Pubkey)
    (master account payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 inst r program master
      seeds account payer system planned rent = .ok (.Ok (ready,none),s)) :
    nullifier.classify_nullifier_marker_account_v1 program account =
      .ok (.Ok .PopulateProgramOwnedZeroed) := by
  unfold processor.create_pair_forest_nullifier_marker_if_needed_v1 at h
  obtain ⟨preparation,hprep,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | true =>
    simp only [ite_true] at h
    pool_take
    pool_try
    obtain ⟨⟨res,rt⟩,hc,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok copy =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      pool_try
      pool_reject_true
      pool_reject_false
      have he := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective h))
      cases he
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    obtain ⟨result,hr,h⟩ := bind_ok_inv _ _ _ h
    cases result with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok p =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨b,hne,h⟩ := bind_ok_inv _ _ _ h
      cases b with
      | true =>
        simp only [ite_true] at h
        pool_take
        simp at h
      | false =>
        have hp : p = .PopulateProgramOwnedZeroed := by
          cases p <;> simp_all [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
            nullifier.NullifierMarkerPreparationV1.Insts.CoreCmpPartialEqNullifierMarkerPreparationV1.eq,
            nullifier.NullifierMarkerPreparationV1.read_discriminant]
        subst p
        exact hr

#print axioms no_creation_recheck
#print axioms seed_log_copy
#print axioms created_marker_log_fields
end AspisRefine.State.MarkerSize32
end
