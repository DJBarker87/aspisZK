import AspisStateRawFrames6
noncomputable section
namespace AspisRefine.State.RawInitialize6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.RawRetained6
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open Lean Meta Elab Tactic in
elab "name_lane_copy6" : tactic => withMainContext do
  let target ← getMainTarget
  let found := target.find? fun e => e.isAppOf ``Option.some && e.getAppArgs[0]!.isConstOf ``account_write.AccountCopyV1
  let found ← match found with | some e => pure e | none => throwError "no retained copy"
  let value ← Term.exprToSyntax found.getAppArgs.back!
  let copyName := mkIdent `copied
  evalTactic (← `(tactic| (let $copyName:ident := $value)))

theorem lane_retained6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (unique : processor.require_unique_accounts accounts = .ok (.Ok ()))
    (plan : pair_forest.InitializePlanV1) (lane : Usize) (bound : lane.val < 8)
    (payerIn payerOut : Option solana_pubkey.Pubkey) (created : Option account_write.AccountCopyV1)
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (h : pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan lane payerIn
      (r,initial) = .ok (.Ok (payerOut,created),(a,out))) :
    (∀ slot account, Slice.index_usize accounts slot = .ok account → slot.val ≠ 12 →
      slot.val ≠ lane.val + 1 →
      fold u s v w before (out.map Entry.pool) account.key = fold u s v w before (initial.map Entry.pool) account.key) ∧
    (∀ account, Slice.index_usize accounts (Usize.wrapping_add 1#usize lane) = .ok account →
      ∀ copy, created = some copy → fold u s v w before (out.map Entry.pool) account.key = copy) ∧
    (created = none → out = initial) := by
  unfold pair_forest.create_initialize_lane_if_needed_v1 at h
  trace_steps h
  all_goals try casesm* _ × _
  all_goals
    have he := Result.ok_injective h
    cases he
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    simp only [pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX,pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at *
    first
    | solve | simp
    | name_lane_copy6
      have calls : ∃ payer target system size seeds owner ownerOut answer,
          Slice.index_usize accounts 12#usize = .ok payer ∧
          Slice.index_usize accounts (Usize.wrapping_add 1#usize lane) = .ok target ∧
          processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) (r,initial)
            payer owner target system size pool seeds = .ok (answer,(a,out)) ∧
          core.result.Result.Insts.CoreOpsTry.branch answer = .ok (.Continue (ownerOut,copied)) := by
        exact ⟨_,_,_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption⟩
      obtain ⟨payer,target,system,size,seeds,owner,ownerOut,answer,hp,ht,hc,hbranch⟩ := calls
      rw [continued6 answer (ownerOut,copied) hbranch] at hc
      have indexVal : (Usize.wrapping_add 1#usize lane).val = lane.val + 1 := by
        rw [small_add 1#usize lane (by simp; omega)]
        simp only [UScalar.ofNatCore_val_eq]; omega
      refine ⟨?_,?_,?_⟩
      · intro slot account ha np nt
        apply owner_copy_frame6 clone builders transfer u s v w ur sr cr before r a initial out
          payer target system owner size pool seeds ownerOut copied hc account.key
        · exact unique_accounts_disjoint eqRow accounts unique slot 12#usize account payer
            (fun eq => np (by have := congrArg UScalar.val eq; simpa using this)) ha hp
        · exact unique_accounts_disjoint eqRow accounts unique slot (Usize.wrapping_add 1#usize lane) account target
            (fun eq => nt (by have := congrArg UScalar.val eq; simpa only [indexVal] using this)) ha ht
      · intro account ha other ho
        have same := Result.ok_injective (ht.symm.trans ha)
        cases same
        have sameCopy := Option.some.inj ho
        cases sameCopy
        exact owner_copy_endpoint6 clone u s v w visible before r a initial out payer target system owner size pool seeds
          ownerOut copied hc
      · intro impossible
        cases impossible

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @lane_retained6
#print axioms lane_retained6
end AspisRefine.State.RawInitialize6
end
