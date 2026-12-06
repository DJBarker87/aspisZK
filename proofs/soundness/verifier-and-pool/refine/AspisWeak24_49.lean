import AspisFrozenVault49
import AspisWithdrawTokenEffects24
import AspisWithdrawValues24
import AspisWithdrawCpiFrame24
import AspisWithdrawTagFlag26

/-! Round 49, part 2e. Withdrawal: `WithdrawAntecedent18w` is `WithdrawAntecedent18` (AspisWithdrawLayer1Statement18.lean:118) with
`NonNative3 token V` replaced by `NonNativeShape48 token V` and `Live11 V`, `V = root.pre (a 12).key`. `source24w` and
`source_values24w` are `source24` (AspisWithdrawSource24.lean:61) and `source_values24` (AspisWithdrawValues24.lean:36) with the
hypothesis type replaced (their proofs do not use the state clause). `full_of_weak24`: the weak antecedent, row E (`thenRow`,
as in `source24`), row F and the raw validity of the root give `WithdrawAntecedent18`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisRefine.BorrowFix49 AspisRefine.BorrowFix48 AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Split11

variable {pool token : solana_pubkey.Pubkey} {a : Fin 18 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

def WithdrawAntecedent18w (pool token : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat) : Prop :=
  Fixed10 ∧ entryIx.data.slice = data ∧ data.val[5]? = some (2#u8) ∧
  pool ≠ token ∧ (a 9).key ≠ pool ∧ (a 9).key ≠ token ∧
  Function.Injective (fun i => (a i).key) ∧
  (a 2).owner = pool ∧ (a 3).owner = pool ∧ (a 4).owner = pool ∧
  SamePageEntry10 root.pre (a 2).key n ∧
  (root.pre (a 4).key).copied_data.deref.val = List.replicate 208 (0#u8) ∧
  (NonNativeShape48 token (root.pre (a 12).key) ∧ Live11 (root.pre (a 12).key)) ∧
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells ∧
  AspisContracts.EntryData cells (Entry18 a) root ∧
  AspisContracts.EntryLamports lamports (Entry18 a) root ∧
  AspisContracts.EntryOwner (Entry18 a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (Entry18 a) ∧
  AtSuccessfulSites18 pool token a data slot rent runtime runtimeOut root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (Entry18 a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
    [root] 0 entryIx (Entry18 a) root depth ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ depth = top ∧ top = 1#usize ∧
  AllCallsSucceeded root ∧
  pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) data slot rent runtime =
    .ok (.Ok (),runtimeOut)

theorem source24w
    (h : WithdrawAntecedent18w pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    ∃ inputs header marker plan verified dispatch append pub masterBytes destination,
      SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
      inputs.request.public = .Withdrawal pub ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool (a 0).key inputs.master.identity
        (Token18 a) destination pub.amount
        (some ⟨inputs.hints.vault_authority,inputs.hints.vault_token_account⟩) = .ok (.Ok plan) ∧
      pair_forest.write_terminal_accounts_v1 (Entry18 a) (Layout18 header) inputs.lane verified marker.encoded_marker none = .ok (.Ok ()) ∧
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
        pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
        dispatch (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () =
          .ok (.Ok verified.authenticated,()) := by
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨inputs,layout,marker,withdrawal,feePlan,created,runtime1,runtime2,verified,loaded,prepared,verifiedOk,settled,feeSettled,writes⟩ :=
    handler_stages24 pool a data slot rent runtime runtimeOut handler
  have ⟨isNative,notNative,layoutOk⟩ := prepare_layout24 pool a inputs layout marker withdrawal feePlan created rent runtime runtime1 prepared
  have counter := (loaded_counter24 pool a data inputs cells root carried entryData loaded).trans samePage.2.1
  obtain ⟨header,layoutEq,noFee,notNatFlag,_⟩ := layout_same_page24 pool a inputs.lane inputs.withdrawal inputs.has_fee isNative (AspisRefine.TagFlag26.load_tag_withdrawal26 pool a data inputs tag loaded) inputs.hints layout n counter
    samePage.2.2.1 samePage.2.2.2.1 samePage.2.2.2.2 thenRow layoutOk
  subst layout
  subst notNatFlag
  obtain ⟨preparation,createdEq,feeNone,masterBytes,keyBytes,planned⟩ :=
    prepare_selected24 pool a inputs header marker withdrawal feePlan created rent runtime runtime1 fixed.1 markerOwner noFee notNative layoutOk prepared
  subst created
  subst feeNone
  have runtimeOutEq : runtime2 = runtimeOut := feeSettled
  subst runtimeOutEq
  have flag := AspisRefine.TagFlag26.load_tag_withdrawal26 pool a data inputs tag loaded
  obtain ⟨pub,publicEq⟩ := loaded_withdrawal24 pool a data inputs flag loaded
  obtain ⟨plan,destination,planEq,_,identityPlan⟩ := terminal_plan24 pool a inputs pub rent withdrawal publicEq planned
  subst withdrawal
  have runtimeEq : runtime1 = runtime := Subsingleton.elim _ _
  subst runtime1
  obtain ⟨dispatch,dispatchOk,invoked⟩ := verify_dispatch24 pool a inputs header slot verified verifiedOk
  obtain ⟨append,appended⟩ := write_append24 a inputs header marker verified writes
  exact ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,destination,
    ⟨loaded,prepared,preparation,dispatchOk,verifiedOk,settled,appended⟩,publicEq,keyBytes,identityPlan,writes,invoked⟩

theorem source_values24w
    (h : WithdrawAntecedent18w pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    ∃ inputs header marker plan verified dispatch append pub masterBytes,
      SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
      inputs.request.public = .Withdrawal pub ∧ TokenValues24 token a pub plan ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      solana_pubkey.Pubkey.create_program_address (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
      solana_pubkey.Pubkey.create_program_address (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,destination,
    source,publicEq,keyBytes,identityPlan,_⟩ := source24w h thenRow
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨vaultAmount,destinationAmount,decimals,bump,checked,positive,empty,expected,authOk,vaultOk⟩ :=
    identity_checked24 pool a inputs.master.identity destination pub.amount
      ⟨inputs.hints.vault_authority,inputs.hints.vault_token_account⟩ plan fixed unique identityPlan
  obtain ⟨program,vaultEq,mint,dest,auth,amount,bumpEq,built⟩ :=
    checked_fields24 token _ _ _ _ pub.amount vaultAmount destinationAmount decimals bump plan fixed tokenId checked
  have authorityCreate := authority_source24 pool a _ empty expected bump fixed masterBytes keyBytes authOk
  rw [←bumpEq] at authorityCreate
  have vaultCreate := vault_source24 pool a _ fixed masterBytes keyBytes vaultOk
  refine ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,source,publicEq,
    ⟨program,vaultEq,mint,dest,auth,amount,?_,built,transfer_operation24 _ _ _ _ _ _ _ _ [] built⟩,
    keyBytes,authorityCreate,vaultCreate⟩
  obtain ⟨unit,hunit,hval⟩ := amount
  rw [hval]; exact Nat.mul_pos positive (value_unit_pos _ _ hunit)

theorem full_of_weak24 {exec : Exec6} {writes : Writes6}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (trace : Raw6 writes exec root)
    (h : WithdrawAntecedent18w pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24w h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,⟨shapeV,live⟩,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨b,v,c,w1,w2,w3,w4,tokenBody,ix,masterBytes',entryProgram,keyBytes',shape,readOnly,tokenRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan verified dispatch append source
  have verifierFrame := verifier_frame24 a dispatch b v readOnly
  have hpre : root.pre = b := by rw [shape]; rfl
  have ran : exec plan.instruction v = some c := by
    have t := trace
    rw [shape] at t
    unfold Raw6 at t
    simp only [Execution21.Valid, Body18] at t
    obtain ⟨-, ⟨-, ⟨⟨hex, -⟩, -, -⟩, -⟩, -⟩ := t
    simpa [Invoke6] using hex
  have shapeV' : NonNativeShape48 token (v (a 12).key) := by rw [verifierFrame, ← hpre]; exact shapeV
  have live' : Live11 (v (a 12).key) := by rw [verifierFrame, ← hpre]; exact live
  have nn : NonNative3 token (v (a 12).key) :=
    nonNative_of_touch49 rowF (plan.instruction, []) v c _ program ran operation
      (Or.inl ⟨(a 13).key, plan.amount.val, rfl⟩) live' shapeV'
  refine ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,?_,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  rw [hpre, ← verifierFrame]; exact nn

#print axioms source24w
#print axioms source_values24w
#print axioms full_of_weak24
end AspisRefine.BorrowFix24
end
