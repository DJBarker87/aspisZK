import AspisStateRawInitializeJoin6
import AspisStateRawWriteStage5
noncomputable section
namespace AspisRefine.State.RawInitialize6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.Fold9 AspisRefine.State.Log5 AspisRefine.State.RawWriteStage5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open Lean Meta Elab Tactic in
elab "name_initialize_stage6" : tactic => withMainContext do
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!
    unless lhs.isAppOf ``initializeWrites do continue
    let rhs := ty.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let returned := rhs.getAppArgs.back!
    let answer ← whnf (← mkAppM ``Prod.fst #[returned])
    unless answer.isAppOf ``core.result.Result.Ok do continue
    let args := lhs.getAppArgs
    for (n,e) in #[(`created6,args[2]!),(`masterImage6,args[3]!),(`laneImages6,args[4]!),(`initial6,args[5]!),
        (`final6,← mkAppM ``Prod.snd #[returned])] do
      let name6 := mkIdent n
      let value ← Term.exprToSyntax e
      evalTactic (← `(tactic| (let $name6 := $value)))
    return
  throwError "missing actual initialize WRITE stage"

theorem initialize_computed_bounds6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
    (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r a : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : initializeTrace solana pool accounts data rent r [] = .ok ((.Ok (),a),out)) :
    AllWriteBounds9 u s v w before out := by
  unfold initializeTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals
    have he := Result.ok_injective h
    cases he
    name_initialize_stage6
    have unique : processor.require_unique_accounts accounts = .ok (.Ok ()) := by assumption
    unfold create_initialize_accounts_v1Trace at *
    obtain ⟨pre,creation,preEq⟩ := collect_inv _ Entry.pool [] initial6 _ _ (by assumption)
    have retained := initialize_retained_copies6 eqRow clone builders metas transfer u s v w ur sr cr unsignedCopy
      visible before pool accounts unique _ created6 r _ pre creation
    have lengths : ∀ slot index account len, slot.val < 9 →
        pair_forest.initialize_created_account_index_v1 slot = .ok index →
        Slice.index_usize accounts index = .ok account →
        pair_forest.initialize_data_len_v1 accounts created6 slot = .ok (.Ok len) →
        len.val = (fold u s v w before initial6 account.key).copied_data.deref.val.length := by
      intro slot index account len bound idx input read
      have indexEq : index = slot := Result.ok_injective (idx.symm.trans (initialize_index slot bound))
      subst index
      unfold pair_forest.initialize_data_len_v1 at read
      obtain ⟨copied,hcopied,read⟩ := bind_ok_inv _ _ _ read
      have copyState := retained slot account copied bound input hcopied
      rw [preEq]
      simp only [List.nil_append]
      cases copied with
      | none =>
        simp only [bind_ok,idx,input] at read
        rw [copyState]
        exact account_data_length before borrow account len read
      | some copy =>
        have eq := core.result.Result.Ok.inj (Result.ok_injective read)
        cases eq
        rw [copyState]
        simp only [alloc.vec.Vec.len,alloc.vec.Vec.deref,Usize.ofNatCore_val_eq,Slice.from_val]
    obtain ⟨suffix,output,_,checked⟩ := initialize_stage5 u s v w writeBoundary before accounts created6 masterImage6
      laneImages6 initial6 final6 lengths (by assumption)
    change AllWriteBounds9 u s v w before final6
    rw [output]
    apply checked_suffix_bounds9 u s v w before initial6 suffix _ checked
    rw [preEq]
    simp [List.all_map,Entry.isWrite]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @initialize_computed_bounds6
#print axioms initialize_computed_bounds6
end AspisRefine.State.RawInitialize6
end
