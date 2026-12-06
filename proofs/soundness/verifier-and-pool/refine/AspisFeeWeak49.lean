import AspisFeeL1Statement30
import AspisWeak24_49

/-! Round 9, part 1. `FeeAntecedent19w` is `FeeAntecedent19` (AspisFeeL1Defs30.lean) with `NonNative3 token V` replaced by
`NonNativeShape48 token V` and `Live11 V`, `V = root.pre (a 12).key`, as `WithdrawAntecedent18w` is for `WithdrawAntecedent18`
(AspisWeak24_49.lean). `source19w` and `source_values19w` are `source19` and `source_values19` with the hypothesis type replaced; their
proofs do not use the state clause. `full_of_weak19`: the weak antecedent, row E, row F and the raw validity of the root give
`FeeAntecedent19`; the state `NonNative3` at the root's entry is recovered from the first Token call (the withdrawal transfer, which
touches the vault as source), exactly as in `full_of_weak24`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.FeeL1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24 AspisRefine.Fee27 AspisRefine.Fee28
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisRefine.BorrowFix49 AspisRefine.BorrowFix48 AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Split11

variable {pool token : solana_pubkey.Pubkey} {a : Fin 19 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

def FeeAntecedent19w (pool token : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (data : Slice U8)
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
  AspisContracts.EntryData cells (Entry19 a) root ∧
  AspisContracts.EntryLamports lamports (Entry19 a) root ∧
  AspisContracts.EntryOwner (Entry19 a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (Entry19 a) ∧
  AtSuccessfulSites19 pool token a data slot rent runtime runtimeOut root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (Entry19 a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
    [root] 0 entryIx (Entry19 a) root depth ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ depth = top ∧ top = 1#usize ∧
  AllCallsSucceeded root ∧
  pair_forest.process_pair_forest_terminal_v1 solana pool (Entry19 a) data slot rent runtime =
    .ok (.Ok (),runtimeOut)

/-- Every snapshot of the fee withdrawal is extracted from the same successful handler run. -/
theorem source19w
    (h : FeeAntecedent19w pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    ∃ inputs header marker plan fplan verified dispatch append pub masterBytes destination raw,
      SourceSites19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append ∧
      inputs.request.public = .Withdrawal pub ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool (a 0).key inputs.master.identity
        (Token18 (V19 a)) destination pub.amount
        (some ⟨inputs.hints.vault_authority,inputs.hints.vault_token_account⟩) = .ok (.Ok plan) ∧
      pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0) inputs.master inputs.request 11#usize
        inputs.hints true false rent = .ok (.Ok (.Spl raw)) ∧
      FeeAdjusted27 (some plan) raw (some fplan) ∧
      pair_forest.write_terminal_accounts_v1 (Entry19 a) (Layout19 header) inputs.lane verified
        marker.encoded_marker none = .ok (.Ok ()) ∧
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
        pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
        dispatch (a 10) (a 0) (a 1) (a 2) (Registry18 (V19 a)) (a 9) (VerifierCheckpoint18 (V19 a)) () =
          .ok (.Ok verified.authenticated,()) := by
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨inputs,layout,marker,withdrawal,feePlan,created,runtime1,runtime2,verified,loaded,prepared,verifiedOk,
    settled,feeSettled,writes⟩ := handler_stages27 pool a data slot rent runtime runtimeOut handler
  obtain ⟨is_native,hnat,layoutOk⟩ := prepare_layout24F pool a inputs layout marker withdrawal feePlan created rent runtime runtime1 prepared
  have counter := (loaded_counter24F pool a data inputs cells root carried entryData loaded).trans samePage.2.1
  have flag := AspisRefine.TagFlag26.load_tag_withdrawal26 pool (V19 a) data inputs tag
    (by rw [← load_reduce19]; exact loaded)
  obtain ⟨header,layoutEq,hasFee,natEq,_⟩ := layout_same_page_fee27 pool a inputs.lane inputs.withdrawal inputs.has_fee is_native flag
    inputs.hints layout n counter samePage.2.2.1 samePage.2.2.2.1 samePage.2.2.2.2 thenRow layoutOk
  subst layout; subst natEq
  obtain ⟨preparation,createdEq,masterBytes,raw,wOpt,fOpt,hwOpt,hfOpt,keyBytes,plannedW,plannedF,adj⟩ :=
    prepare_fee27 pool a inputs header marker withdrawal feePlan created rent runtime runtime1 fixed.1 markerOwner
      hasFee hnat layoutOk prepared
  subst created
  obtain ⟨pub,publicEq⟩ := loaded_withdrawal24F pool a data inputs flag loaded
  obtain ⟨plan,destination,planEq,_,identityPlan⟩ := terminal_plan24F pool a inputs pub rent withdrawal publicEq plannedW
  rw [planEq] at hwOpt
  subst planEq
  cases wOpt with
  | none => simp at hwOpt
  | some w0 =>
    simp only [Option.map_some,Option.some.injEq,pair_forest.TerminalWithdrawalPlanV1.Spl.injEq] at hwOpt
    subst hwOpt
    obtain ⟨v,v1,hv,hv1,hf⟩ := adj
    subst hf
    simp only [Option.map_some] at hfOpt
    subst hfOpt
    have runtimeEq : runtime1 = runtime := Subsingleton.elim _ _
    subst runtimeEq
    have runtime2Eq : runtime2 = runtime1 := Subsingleton.elim _ _
    subst runtime2Eq
    rw [flag] at feeSettled plannedF
    obtain ⟨dispatch,dispatchOk,invoked⟩ := verify_dispatch24F pool a inputs header slot verified verifiedOk
    obtain ⟨append,appended⟩ := write_append24F a inputs header marker verified writes
    exact ⟨inputs,header,marker,plan,{raw with vault_before := v, vault_after := v1},verified,dispatch,append,pub,
      masterBytes,destination,raw,⟨loaded,prepared,preparation,dispatchOk,verifiedOk,settled,feeSettled,appended⟩,
      publicEq,keyBytes,identityPlan,plannedF,⟨v,v1,hv,hv1,rfl⟩,writes,invoked⟩

theorem source_values19w
    (h : FeeAntecedent19w pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    ∃ inputs header marker plan fplan verified dispatch append pub masterBytes raw,
    ∃ (fee : U32) (payoutBytes : Array U8 32#usize),
      SourceSites19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append ∧
      inputs.request.public = .Withdrawal pub ∧ TokenValues24 token (V19 a) pub plan ∧
      pair_forest.terminal_fee_v1 inputs.request = .ok (fee,payoutBytes) ∧ FeeValues19 token a fee fplan ∧
      pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0) inputs.master inputs.request 11#usize
        inputs.hints true false rent = .ok (.Ok (.Spl raw)) ∧ FeeAdjusted27 (some plan) raw (some fplan) ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      solana_pubkey.Pubkey.create_program_address (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
      solana_pubkey.Pubkey.create_program_address (AuthoritySeeds18 masterBytes fplan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
      solana_pubkey.Pubkey.create_program_address (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) := by
  obtain ⟨inputs,header,marker,plan,fplan,verified,dispatch,append,pub,masterBytes,destination,raw,
    source,publicEq,keyBytes,identityPlan,plannedF,adj,_,_⟩ := source19w h thenRow
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨vaultAmount,destinationAmount,decimals,bump,checked,positive,empty,expected,authOk,vaultOk⟩ :=
    identity_checked24 pool (V19 a) inputs.master.identity destination pub.amount
      ⟨inputs.hints.vault_authority,inputs.hints.vault_token_account⟩ plan fixed (v19_inj a unique) identityPlan
  obtain ⟨program,vaultEq,mint,dest,auth,amount,bumpEq,built⟩ :=
    checked_fields24 token _ _ _ _ pub.amount vaultAmount destinationAmount decimals bump plan fixed tokenId checked
  have authorityCreate := authority_source24 pool (V19 a) _ empty expected bump fixed masterBytes keyBytes authOk
  rw [←bumpEq] at authorityCreate
  have vaultCreate := vault_source24 pool (V19 a) _ fixed masterBytes keyBytes vaultOk
  obtain ⟨fee,payoutBytes,hfee,feePositive,fprogram,fvault,fmint,fdest,fauth,famount,fpositive,fbuilt,fauthCreate,_⟩ :=
    fee_values19 clones pool token a inputs raw fixed unique tokenId masterBytes keyBytes rent plannedF
  obtain ⟨v,v1,hv,hv1,hf⟩ := adj
  have hfp := Option.some.inj hf
  subst hfp
  refine ⟨inputs,header,marker,plan,_,verified,dispatch,append,pub,masterBytes,raw,fee,payoutBytes,source,publicEq,
    ⟨program,vaultEq,mint,dest,auth,amount,?_,built,transfer_operation24 _ _ _ _ _ _ _ _ [] built⟩,hfee,
    ⟨feePositive,fprogram,fvault,fmint,fdest,fauth,famount,fpositive,fbuilt,
      transfer_operation24 _ _ _ _ _ _ _ _ [] fbuilt⟩,plannedF,⟨v,v1,hv,hv1,rfl⟩,keyBytes,authorityCreate,fauthCreate,vaultCreate⟩
  obtain ⟨unit,hunit,hval⟩ := amount
  rw [hval]; exact Nat.mul_pos positive (value_unit_pos _ _ hunit)

theorem full_of_weak19 {exec : Exec6} {writes : Writes6}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (trace : Raw6 writes exec root)
    (h : FeeAntecedent19w pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n := by
  obtain ⟨inputs,header,marker,plan,fplan,verified,dispatch,append,pub,masterBytes,raw,fee,payout,source,publicEq,
    values,feeEq,feeValues,plannedF,adj,keyBytes,authorityCreate,fauthorityCreate,vaultCreate⟩ :=
    source_values19w h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,⟨shapeV,live⟩,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨b,v,c,d,w1,w2,w3,w4,tokenBody,feeBody,ix,masterBytes',entryProgram,keyBytes',shape,readOnly,tokenRows,
    feeRows,wl,wr,wf,wm⟩ := sites inputs header marker plan fplan verified dispatch append source
  have verifierFrame := verifier_frame24 (V19 a) dispatch b v readOnly
  have hpre : root.pre = b := by rw [shape]; rfl
  have ran : exec plan.instruction v = some c := by
    have t := trace
    rw [shape] at t
    unfold Raw6 at t
    simp only [Execution21.Valid, Body19] at t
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

#print axioms source19w
#print axioms source_values19w
#print axioms full_of_weak19
end AspisRefine.FeeL1
end
