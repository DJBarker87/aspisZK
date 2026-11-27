import AspisStateRawOccurrence4
import AspisPoolSeedCreationPhysical

/-! The unseeded creation helper's final refreshed copy on the SAME ordered
source fold. No length or account-type conclusion is made a hypothesis. -/
noncomputable section
namespace AspisRefine.State.RawPdaCopy5
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open Lean Meta Elab Tactic in
elab "copy_clone_subst5" row:ident : tactic => withMainContext do
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let ty ← instantiateMVars d.type
      unless ty.isAppOfArity ``Eq 3 do continue
      let lhs := ty.getAppArgs[1]!
      unless lhs.isAppOf ``AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone do continue
      let proof ← Term.exprToSyntax (mkFVar d.fvarId)
      evalTactic (← `(tactic| have := $row _ _ _ $proof))
  evalTactic (← `(tactic| subst_vars))

/-- The final source operation is a signed copy of index one. Its returned
AccountCopy equals the physical target at that operation's actual post-state.
The initial log is retained and every prior primitive is folded before it. -/
theorem pda_copy_endpoint5
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
    (before : PhysicalAccountState)
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (payer target system : solana_account_info.AccountInfo) (size : Usize)
    (pool : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (copy : account_write.AccountCopyV1)
    (h : processor.create_or_allocate_pda_copy_v1 (logged solana) (r,initial)
      payer target system size pool seeds = .ok (.Ok copy,(a,out))) :
    fold u s v w before (out.map Entry.pool) target.key = copy := by
  have raw (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds index copy)
      (call : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 r ix infos seeds index = .ok (.Ok copy,a)) :
      account_write.invoke_signed_copy_v1 ix infos seeds index = .ok (.Ok copy) := by
    unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 at call
    obtain ⟨answer,hr,he⟩ := bind_ok_inv _ _ _ call
    have eq := congrArg Prod.fst (Result.ok_injective he)
    simp only at eq
    rwa [eq] at hr
  unfold processor.create_or_allocate_pda_copy_v1 at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    copy_clone_subst5 clone
    unfold logged appendCall at h
    dsimp only at h
    trace_steps h
    all_goals
      have he := Result.ok_injective h
      try casesm* _ × _
      cases he
      simp only [Aeneas.Std.lift,Result.ok.injEq] at *
      subst_vars
      simp only [List.map_append,List.map_singleton,fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect,poolEffect]
      change s _ _ _ _ _ = copy
      apply visible _ _ _ 1#usize copy _ _
      · rw [← boundary]
        apply raw
        assumption
      · simp [Array.to_slice,Array.make,Slice.index_usize]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @pda_copy_endpoint5
#print axioms pda_copy_endpoint5
end AspisRefine.State.RawPdaCopy5
end
