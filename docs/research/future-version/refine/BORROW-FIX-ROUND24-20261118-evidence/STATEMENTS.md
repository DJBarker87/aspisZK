# Round 24 statements
Complete committed source modules provide each full type, definition, hypothesis and proof. The accompanying index supplies source line numbers.

## AspisWithdrawAddresses24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawAddresses24.lean`.
```lean
import AspisWithdrawTokenFields24
import AspisWithdrawSourceSteps24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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

theorem authority_source24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (hints : vault.VaultBumpHintsV1)
    (empty : Bool) (expected : solana_pubkey.Pubkey) (bump : U8) (fixed : Fixed10)
    (masterBytes : Array U8 32#usize)
    (keyBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (success : vault.withdrawal_vault_authority_v1 pool (a 0).key (a 14).key (a 14).owner (a 14).executable
      (a 14).is_signer (a 14).is_writable empty (some hints) = .ok (.Ok (expected,bump))) :
    solana_pubkey.Pubkey.create_program_address (AuthoritySeeds18 masterBytes bump) pool = .ok (.Ok (a 14).key) := by
  have asRef := fixed.2.2.2.2.2.2.2.2.1 _ _ keyBytes
  have findRow := fixed.2.2.2.2.2.2.2.2.2.1
  unfold vault.withdrawal_vault_authority_v1 at success
  accepted_steps24 success
  all_goals
    have found : ∃ key foundBump,
      vault.pool_v1_vault_authority_address pool (a 0).key = .ok (key,foundBump) ∧
      (a 14).key = key ∧ (expected,bump) = (key,foundBump) := by
      refine ⟨_,_,by assumption,ne_false16 fixed.1 (by assumption),?_⟩
      exact (core.result.Result.Ok.inj (Result.ok_injective success)).symm
    obtain ⟨key,foundBump,returned,keyEq,pairEq⟩ := found
    have bumpEq := congrArg Prod.snd pairEq
    dsimp only at bumpEq
    unfold vault.pool_v1_vault_authority_address at returned
    simp only [asRef,lift,bind_ok] at returned
    rw [bumpEq,keyEq]
    apply findRow _ _ _ _ returned
    simp [AuthoritySeeds18,Array.to_slice,Array.make_val,Slice.from_val]

theorem vault_source24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (hints : vault.VaultBumpHintsV1) (fixed : Fixed10)
    (masterBytes : Array U8 32#usize)
    (keyBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (success : vault.withdrawal_vault_address_ok_v1 pool (a 0).key (a 12).key (some hints) = .ok true) :
    solana_pubkey.Pubkey.create_program_address (VaultSeeds18 masterBytes hints.vault_token_account) pool = .ok (.Ok (a 12).key) := by
  have asRef := fixed.2.2.2.2.2.2.2.2.1 _ _ keyBytes
  unfold vault.withdrawal_vault_address_ok_v1 at success
  simp only [asRef,lift,bind_ok] at success
  apply stored_match_address fixed.1 fixed.2.2.2.2.2.1
  simpa only [VaultSeeds18,Array.to_slice,Array.make_val,Slice.from_val] using success

#print axioms authority_source24
#print axioms vault_source24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawAdmission24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawAdmission24.lean`.
```lean
import AspisWithdrawObservations24
import AspisWithdrawCpiFrame24
import AspisDepositAdmission17
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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

def WritePhysicalAdmission24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (data : Slice U8) (slot : U64)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) (root : Execution21) : Prop :=
  ∀ inputs header marker plan verified dispatch append,
  SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append →
  ∀ b v c w1 w2 w3 w4 tokenBody ix,
  root = .call ix (Entry18 a) [] b w4 true
    (Body18 (VerifierInstruction18 a dispatch) plan.instruction a [(a 14).key] b v c w1 w2 w3 w4 tokenBody) →
  WriteBounds16 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) c ∧
  WriteBounds16 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 ∧
  WriteBounds16 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 ∧
  WriteBounds16 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) w3

variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem write_physical_admission24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    WritePhysicalAdmission24 pool a data slot rent runtime runtimeOut root := by
  obtain ⟨inputs',header',marker',plan',verified',dispatch',append',pub',masterBytes',source',publicEq',values',_⟩ := source_values24 h thenRow
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  intro inputs header marker plan verified dispatch append source b v c w1 w2 w3 w4 tokenBody ix shape
  have coherent := source_plan_unique24 (left := source') (right := source)
  obtain ⟨inputsEq,planEq⟩ := coherent
  subst inputs'
  subst plan'
  rcases values' with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  have writes := writes_at_source24 (source := source) (handler := handler)
  obtain ⟨laneLen,pageLen,markerLen,laneRead,pageRead,markerRead,laneBounds,rootBounds,filledBounds,markerBounds,writeCalls⟩ :=
    source_write_bounds24 (appended := source.2.2.2.2.2.2) (success := writes)
  have laneLength := entry_length24 a cells root 2 laneLen carried entryData laneRead
  have pageLength := entry_length24 a cells root 3 pageLen carried entryData pageRead
  have markerLength := entry_length24 a cells root 4 markerLen carried entryData markerRead
  rw [shape] at laneLength pageLength markerLength
  change laneLen.val = (b (a 2).key).copied_data.deref.val.length at laneLength
  change pageLen.val = (b (a 3).key).copied_data.deref.val.length at pageLength
  change markerLen.val = (b (a 4).key).copied_data.deref.val.length at markerLength
  obtain ⟨b',v',c',w1',w2',w3',w4',tokenBody',ix',masterBytes',entryProgram,keyBytes,shape',readOnly,tokenRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan verified dispatch append source
  have shapes := shape'.symm.trans shape
  simp only [Body18,Execution21.call.injEq,Execution21.seq.injEq,Execution21.atom.injEq] at shapes
  have states : b' = b ∧ v' = v ∧ c' = c ∧ w1' = w1 ∧ w2' = w2 ∧ w3' = w3 := by aesop
  obtain ⟨hb,hv,hc,hw1,hw2,hw3⟩ := states
  rw [hb,hv] at readOnly
  rw [hv,hc] at tokenRows
  rw [hc,hw1] at wl
  rw [hw1,hw2] at wr
  rw [hw2,hw3] at wf
  have verifierFrame := verifier_frame24 a dispatch b v readOnly
  have tokenFrame := tokenRows.1 ⟨rfl,[(a 14).key],v,c,tokenBody',rfl⟩
  have laneFrame := tokenFrame (a 2).key (write_accounts_unpassed24 token a plan unique built 2 (by decide))
  have pageFrame := tokenFrame (a 3).key (write_accounts_unpassed24 token a plan unique built 3 (by decide))
  have markerFrame := tokenFrame (a 4).key (write_accounts_unpassed24 token a plan unique built 4 (by decide))
  simp only [Execution21.pre,Execution21.post,ite_true] at laneFrame pageFrame markerFrame
  have pageDifferent : (a 3).key ≠ (a 2).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have markerLaneDifferent : (a 4).key ≠ (a 2).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have markerPageDifferent : (a 4).key ≠ (a 3).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have lanePhysical : WriteBounds16 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) c := by
    refine ⟨laneBounds.1,laneBounds.2.1,?_⟩
    rw [laneFrame,verifierFrame,←laneLength]
    exact laneBounds.2.2
  have laneRow := wl lanePhysical.1 lanePhysical.2.1 lanePhysical.2.2 writeCalls.1
  have rootPhysical : WriteBounds16 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 := by
    refine ⟨rootBounds.1,rootBounds.2.1,?_⟩
    rw [laneRow.2.2.2 (a 3).key pageDifferent,pageFrame,verifierFrame,←pageLength]
    exact rootBounds.2.2
  have rootRow := wr rootPhysical.1 rootPhysical.2.1 rootPhysical.2.2 writeCalls.2.1
  have rootLength := AspisRefine.BorrowFix17.write_preserves_length17 _ _ _ _ _ _ rootPhysical wr writeCalls.2.1
  have filledPhysical : WriteBounds16 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 := by
    refine ⟨filledBounds.1,filledBounds.2.1,?_⟩
    rw [rootLength,laneRow.2.2.2 (a 3).key pageDifferent,pageFrame,verifierFrame,←pageLength]
    exact filledBounds.2.2
  have filledRow := wf filledPhysical.1 filledPhysical.2.1 filledPhysical.2.2 writeCalls.2.2.1
  have markerPhysical : WriteBounds16 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) w3 := by
    refine ⟨markerBounds.1,markerBounds.2.1,?_⟩
    rw [filledRow.2.2.2 (a 4).key markerPageDifferent,rootRow.2.2.2 (a 4).key markerPageDifferent,
      laneRow.2.2.2 (a 4).key markerLaneDifferent,markerFrame,verifierFrame,←markerLength]
    exact markerBounds.2.2
  exact ⟨lanePhysical,rootPhysical,filledPhysical,markerPhysical⟩

#print axioms write_physical_admission24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawAudit24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawAudit24.lean`.
```lean
import AspisWithdrawAddresses24
import AspisWithdrawAdmission24
import AspisWithdrawAuthorityPda24
import AspisWithdrawBytes24
import AspisWithdrawCallProjection24
import AspisWithdrawClones24
import AspisWithdrawCounter24
import AspisWithdrawCpiFrame24
import AspisWithdrawDebitAmount24
import AspisWithdrawDepth24
import AspisWithdrawEndpoints24
import AspisWithdrawEntryCounter24
import AspisWithdrawFrames24
import AspisWithdrawJointWitness24
import AspisWithdrawLayer1Statement24
import AspisWithdrawLayer2Plug24
import AspisWithdrawLayout24
import AspisWithdrawNested24
import AspisWithdrawObservations24
import AspisWithdrawPhysical24
import AspisWithdrawPrepare24
import AspisWithdrawProjection24
import AspisWithdrawReceipts24
import AspisWithdrawRegisteredKey24
import AspisWithdrawRegistry24
import AspisWithdrawReturn24
import AspisWithdrawReturnBytes24
import AspisWithdrawReturnProgram24
import AspisWithdrawRootSuccess24
import AspisWithdrawScope24
import AspisWithdrawSignedCall24
import AspisWithdrawSignedInstruction24
import AspisWithdrawSource24
import AspisWithdrawSourceDispatch24
import AspisWithdrawSourceSteps24
import AspisWithdrawStages24
import AspisWithdrawTokenEffects24
import AspisWithdrawTokenFields24
import AspisWithdrawTokenInstruction24
import AspisWithdrawValues24
import AspisWithdrawVaultPda24
import AspisWithdrawVerifierInstruction24
import AspisWithdrawVerifierOutcome24
import AspisWithdrawWire24
import AspisWithdrawWriteBounds24
import contracts.CoreOptionResultCombinators_poolThenSomeUsize24

#print axioms AspisRefine.BorrowFix24.withdraw_layer1_24
#print axioms AspisRefine.BorrowFix24.withdraw_layer2_with_debit24
#print axioms AspisRefine.BorrowFix24.relative_whole_and_consistent24
```

## AspisWithdrawAuthorityPda24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawAuthorityPda24.lean`.
```lean
import AspisWithdrawProjection24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem authority_pda24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    SourceProjection24 pool a data slot rent runtime runtimeOut (fun _ plan _ masterBytes => solana_pubkey.Pubkey.create_program_address
      (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key)) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  exact ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,source,publicEq,keyBytes,authorityCreate⟩

#print axioms authority_pda24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawBytes24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawBytes24.lean`.
```lean
import AspisWithdrawStages24
import AspisDepositVault16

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

/-- A symbolic byte-list lemma; no concrete lane or hash is evaluated. -/
theorem little_endian_from_bytes24 (bytes : List U8) :
    (BitVec.fromLEBytes (bytes.map U8.bv)).toNat = littleEndian1 bytes := by
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
    have low : b.val < 256 := by simpa [UScalar.size_def] using b.hSize
    have high := (BitVec.fromLEBytes (bs.map U8.bv)).isLt
    have bound : (BitVec.fromLEBytes (bs.map U8.bv)).toNat * 256 < 2^(8 * (bs.length + 1)) := by
      simp only [List.length_map] at high
      rw [Nat.mul_add,Nat.pow_add]
      norm_num only [Nat.mul_one,Nat.reducePow]
      omega
    change (b.bv.setWidth (8*((bs.map U8.bv).length+1)) |||
      ((BitVec.fromLEBytes (bs.map U8.bv)).setWidth (8*((bs.map U8.bv).length+1)) <<< 8)).toNat =
        b.val + 256 * littleEndian1 bs
    rw [BitVec.toNat_or,BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth]
    simp only [List.length_map,Nat.shiftLeft_eq]
    have highBound : (BitVec.fromLEBytes (bs.map U8.bv)).toNat < 2^(8*(bs.length+1)) := by
      have high' : (BitVec.fromLEBytes (bs.map U8.bv)).toNat < 2^(8*bs.length) := by
        simpa only [List.length_map] using high
      exact lt_of_lt_of_le high' (Nat.pow_le_pow_right (by decide) (by omega))
    have lowBound : b.bv.toNat < 2^(8*(bs.length+1)) := by
      have powers : 2^8 ≤ 2^(8*(bs.length+1)) := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le low powers
    rw [Nat.mod_eq_of_lt highBound,Nat.mod_eq_of_lt lowBound]
    norm_num only [Nat.reducePow]
    rw [Nat.mod_eq_of_lt bound]
    change b.val ||| ((BitVec.fromLEBytes (bs.map U8.bv)).toNat * 2^8) =
      b.val + 256 * littleEndian1 bs
    rw [Nat.or_comm,Nat.mul_comm _ (2^8),← Nat.two_pow_add_eq_or_of_lt low,ih]
    omega

theorem u64_from_bytes24 (bytes : Array U8 8#usize) :
    (core.num.U64.from_le_bytes bytes).val = littleEndian1 bytes.val := by
  simpa only [core.num.U64.from_le_bytes,UScalar.val,BitVec.toNat_cast] using little_endian_from_bytes24 bytes.val

#print axioms little_endian_from_bytes24
#print axioms u64_from_bytes24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawCallProjection24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawCallProjection24.lean`.
```lean
import AspisWithdrawProjection24
import AspisWithdrawObservations24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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

def CallProjection24 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (claim : pair_forest_dispatch.PlannedPairForestDispatchV1 → pair_forest_dispatch.AuthenticatedPairForestResultV1 → Prop) : Prop :=
  ∃ inputs header marker plan verified dispatch append,
    SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧ claim dispatch verified.authenticated

end AspisRefine.BorrowFix24
end
```

## AspisWithdrawClones24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawClones24.lean`.
```lean
import AspisWithdrawSourceSteps24

namespace AspisRefine.BorrowFix24
open Lean Meta Elab Tactic
open Aeneas Aeneas.Std AspisX2

theorem clone_projection24 (row : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (info : solana_account_info.AccountInfo)
    (out : solana_account_info.AccountInfo × (solana_account_info.AccountInfo → Unit))
    (observed : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone info = .ok out) :
    out.1 = info := by
  rcases out with ⟨copy,back⟩
  exact row info copy back observed

#print axioms clone_projection24

elab "source_clone_step24" row:ident : tactic => withMainContext do
  for decl in ← getLCtx do
    let t := decl.type
    if t.isAppOf ``Eq then
      let args := t.getAppArgs
      let lhs := args[1]!
      let rhs := args[2]!
      if lhs.isAppOf ``solana_account_info.AccountInfo.Insts.CoreCloneClone.clone &&
          rhs.isAppOf ``Aeneas.Std.Result.ok then
        let info := lhs.getAppArgs.back!
        let out := rhs.getAppArgs.back!
        let is ← Term.exprToSyntax info
        let os ← Term.exprToSyntax out
        let hs ← Term.exprToSyntax decl.toExpr
        evalTactic (← `(tactic| (have cloneEq := clone_projection24 $row:ident $is $os $hs; clear $hs; simp only [cloneEq] at *)))
        return
  throwError "no remaining clone value"

macro "source_clones24" row:ident : tactic => `(tactic| repeat' source_clone_step24 $row)

end AspisRefine.BorrowFix24
```

## AspisWithdrawCounter24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawCounter24.lean`.
```lean
import AspisWithdrawBytes24
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem copied_unwrap24 {N : Usize} (s : Slice U8)
    (result : core.result.Result (Array U8 N) core.array.TryFromSliceError) (arr : Array U8 N)
    (copied : core.array.TryFromArrayCopySlice.try_from N core.marker.CopyU8 s = .ok result)
    (unwrapped : core.result.Result.unwrap core.fmt.DebugTryFromSliceError result = .ok arr) :
    arr.val = s.val := by
  unfold core.array.TryFromArrayCopySlice.try_from at copied
  split at copied
  · have same := Result.ok_injective copied
    rw [←same] at unwrapped
    have same := Result.ok_injective unwrapped
    rw [←same]; simp only [Array.from_val]
  · have same := Result.ok_injective copied
    rw [←same] at unwrapped
    exact False.elim (fail_not_ok unwrapped)

theorem range_values24 {T : Type} (bytes out : Slice T) (start stop : Usize)
    (observed : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T)
      bytes ⟨start,stop⟩ = .ok out) : out.val = (bytes.val.drop start.val).take (stop.val-start.val) := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at observed
  split at observed
  · have same := Result.ok_injective observed
    rw [←same]; simp only [Slice.from_val,List.slice]
  · exact False.elim (fail_not_ok observed)

theorem tail_values24 {T : Type} (bytes out : Slice T) (start : Usize)
    (observed : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
      bytes ⟨start⟩ = .ok out) : out.val = bytes.val.drop start.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at observed
  split at observed
  · have same := Result.ok_injective observed
    rw [←same]; simp only [Slice.drop,Slice.from_val]
  · exact False.elim (fail_not_ok observed)

/-- The entry counter is read symbolically; the frontier loop stays opaque. -/
theorem invariant_counter24 (bytes : Slice U8) (master : solana_pubkey.Pubkey)
    (id bump : U8) (lane : Lane12)
    (success : pair_forest.decode_lane_bytes_from_program_invariant_v1 bytes master id bump = .ok (.Ok lane)) :
    lane.tree.next_leaf_index.val = littleEndian1 ((bytes.val.drop 88).take 8) := by
  unfold pair_forest.decode_lane_bytes_from_program_invariant_v1 at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    have converted := Result.ok_injective
      (show lift (core.num.U64.from_le_bytes _) = .ok _ by assumption)
    rw [←converted,u64_from_bytes24]
    congr 1
    have arrayValue := copied_unwrap24 (N := 8#usize) _ _ _ (by assumption) (by assumption)
    have sliceValue := range_values24 _ _ (8#usize) (16#usize) (by assumption)
    have treeValue := tail_values24 bytes _ aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES (by assumption)
    rw [arrayValue,sliceValue,treeValue]
    simp only [List.drop_drop,aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES,UScalar.ofNatCore_val_eq,Nat.reduceAdd,Nat.reduceSub]

#print axioms copied_unwrap24
#print axioms range_values24
#print axioms tail_values24
#print axioms invariant_counter24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawCpiFrame24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawCpiFrame24.lean`.
```lean
import AspisWithdrawValues24
import AspisWithdrawWriteBounds24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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

theorem readonly_unpassed24 (calls : List Execution21) (index : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) (root : Execution21)
    (row : AspisContracts.RuntimeCpi.readonlyAccountsAt18 calls index ix infos root) :
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 calls index ix infos root := by
  intro reached key absent
  apply row reached key
  intro m member eq
  exact False.elim (absent m member eq)

theorem verifier_frame24 (a : Fin 17 → solana_account_info.AccountInfo)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (b v : PhysicalAccountState)
    (row : let child := Execution21.call (VerifierInstruction18 a dispatch) (VerifierInfos18 a) [] b v true (.atom b v)
      AspisContracts.RuntimeCpi.readonlyAccountsAt18 [child] 0 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) child) :
    v = b := by
  apply funext
  intro key
  apply row ⟨rfl,[],b,v,.atom b v,rfl⟩ key
  intro m member _
  exact verifier_metas_readonly22 a dispatch m member

theorem transfer_metas24 (token src mint dst authority : solana_pubkey.Pubkey)
    (amount : U64) (decimals : U8) (ix : solana_instruction.Instruction)
    (built : TransferChecked10 token src mint dst authority amount decimals = .ok ix) :
    ix.accounts.val = [⟨src,false,true⟩,⟨mint,false,false⟩,⟨dst,false,true⟩,⟨authority,true,false⟩] := by
  unfold TransferChecked10 at built
  simp only [lift,bind_ok] at built
  have same := Result.ok_injective built
  subst ix
  simp [alloc.vec.Vec.val,Array.to_slice,Array.make_val,Slice.from_val]

theorem write_accounts_unpassed24 (token : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (unique : Function.Injective (fun i => (a i).key))
    (built : TransferChecked10 token (a 12).key (a 11).key (a 13).key (a 14).key plan.amount plan.decimals = .ok plan.instruction)
    (j : Fin 17) (range : 2 ≤ j.val ∧ j.val ≤ 4) :
    ∀ m ∈ plan.instruction.accounts.val, m.pubkey ≠ (a j).key := by
  rw [transfer_metas24 _ _ _ _ _ _ _ _ built]
  intro m member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals
    intro eq
    have bad := congrArg Fin.val (unique eq)
    norm_num at bad
    omega

#print axioms readonly_unpassed24
#print axioms verifier_frame24
#print axioms transfer_metas24
#print axioms write_accounts_unpassed24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawDebitAmount24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawDebitAmount24.lean`.
```lean
import AspisWithdrawProjection24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem debit_amount24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    SourceProjection24 pool a data slot rent runtime runtimeOut (fun _ plan pub _ => plan.amount.val = pub.amount.val ∧ 0 < plan.amount.val ∧
      instructionOp3 (plan.instruction,[pool]) = some (.transfer (a 12).key (a 13).key plan.amount.val)) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  exact ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,source,publicEq,keyBytes,⟨amount,positive,transfer_operation24 _ _ _ _ _ _ _ _ [pool] built⟩⟩

#print axioms debit_amount24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawDepth24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawDepth24.lean`.
```lean
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem depth24 (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n) :
    depth = 1#usize := by
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  exact accepted.trans topOne

#print axioms depth24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawEndpoints24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawEndpoints24.lean`.
```lean
import AspisWithdrawAdmission24
import AspisDepositTokenEffects16
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem endpoints24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    Endpoints4 pool token [] root := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨b,v,c,w1,w2,w3,w4,tokenBody,ix,masterBytes',entryProgram,keyBytes',shape,readOnly,tokenRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan verified dispatch append source
  have invoked := invoke_at_source24 (source := source)
  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,returnedDecoded⟩ :=
    verifier_return24 a dispatch verified.authenticated fixed clones invoked
  rw [shape]
  simp [Endpoints4,Body18,Execution21.pre,Execution21.post,entryProgram,program,VerifierInstruction18,selected,different,verifierPool,verifierToken]

#print axioms endpoints24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawEntryCounter24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawEntryCounter24.lean`.
```lean
import AspisWithdrawCounter24
import contracts.CoreOptionResultCombinators_poolThenSomeUsize24
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem account_counter24 (pool master : solana_pubkey.Pubkey)
    (info : solana_account_info.AccountInfo) (id : U8) (lane : Lane12)
    (cells : PoolCellBytes) (physical : PhysicalAccountState)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : cells info.data = (physical info.key).copied_data.deref)
    (success : pair_forest.decode_lane_account_from_program_invariant_v1 pool master id info true = .ok (.Ok lane)) :
    lane.tree.next_leaf_index.val = littleEndian1 (((physical info.key).copied_data.deref.val.drop 88).take 8) := by
  unfold pair_forest.decode_lane_account_from_program_invariant_v1 at success
  accepted_steps success
  all_goals repeat' (source_option10 success <;> accepted_steps success)
  all_goals
    have count := invariant_counter24 _ _ _ _ lane success
    have read := carried info _ _ _ (by assumption) (by assumption)
    rw [read,entry] at count
    exact count

theorem loaded_counter24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (cells : PoolCellBytes) (root : Execution21)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : AspisContracts.EntryData cells (Entry18 a) root)
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs)) :
    inputs.lane.tree.next_leaf_index.val =
      littleEndian1 (((root.pre (a 2).key).copied_data.deref.val.drop 88).take 8) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  have laneCounter : ∀ id lane, pair_forest.decode_terminal_lane_box_v1 pool (a 0).key id (a 2) = .ok (.Ok lane) →
      lane.tree.next_leaf_index.val = littleEndian1 (((root.pre (a 2).key).copied_data.deref.val.drop 88).take 8) := by
    intro id lane observed
    unfold pair_forest.decode_terminal_lane_box_v1 at observed
    accepted_steps observed
    all_goals
      have same := core.result.Result.Ok.inj (Result.ok_injective observed)
      rw [←same]
      apply account_counter24 pool (a 0).key (a 2) id _ cells root.pre carried (entry _ _ at2)
      assumption
  unfold pair_forest.load_terminal_inputs_v1 at success
  simp only [at0,at2,bind_ok] at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    apply laneCounter <;> assumption

#print axioms account_counter24
#print axioms loaded_counter24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawFrames24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawFrames24.lean`.
```lean
import AspisWithdrawAdmission24
import AspisDepositTokenEffects16
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem frames24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    Frames4 pool token (a 12).key [] root := by
  have admission := write_physical_admission24 h thenRow
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨b,v,c,w1,w2,w3,w4,tokenBody,ix,masterBytes',entryProgram,keyBytes',shape,readOnly,tokenRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan verified dispatch append source
  have invoked := invoke_at_source24 (source := source)
  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,returnedDecoded⟩ :=
    verifier_return24 a dispatch verified.authenticated fixed clones invoked
  obtain ⟨bl,br,bf,bm⟩ := admission inputs header marker plan verified dispatch append source b v c w1 w2 w3 w4 tokenBody ix shape
  have writes := writes_at_source24 (source := source) (handler := handler)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,writeCalls⟩ := source_write_bounds24 (appended := source.2.2.2.2.2.2) (success := writes)
  have laneDifferent : (a 12).key ≠ (a 2).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have pageDifferent : (a 12).key ≠ (a 3).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have markerDifferent : (a 12).key ≠ (a 4).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have fl := (wl bl.1 bl.2.1 bl.2.2 writeCalls.1).2.2.2 (a 12).key laneDifferent
  have fr := (wr br.1 br.2.1 br.2.2 writeCalls.2.1).2.2.2 (a 12).key pageDifferent
  have ff := (wf bf.1 bf.2.1 bf.2.2 writeCalls.2.2.1).2.2.2 (a 12).key pageDifferent
  have fm := (wm bm.1 bm.2.1 bm.2.2 writeCalls.2.2.2).2.2.2 (a 12).key markerDifferent
  have verifierFrame := verifier_frame24 a dispatch b v readOnly
  rw [shape]
  simp [Frames4,Body18,entryProgram,program,VerifierInstruction18,selected,different,verifierPool,verifierToken,verifierFrame,fl,fr,ff,fm]

#print axioms frames24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawJointWitness24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawJointWitness24.lean`.
```lean
import AspisWithdrawLayer1Statement24
import AspisWithdrawCoherentWitness22
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
def Layer1Conclusion24 (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) (root : Execution21) (depth : Usize) : Prop :=
  LocalPhysical10 pool token (a 12).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (masterBytes : Array U8 32#usize),
    SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
    inputs.request.public = .Withdrawal pub ∧
    plan.instruction.program_id = token ∧ plan.vault = (a 12).key ∧ plan.mint = (a 11).key ∧
    plan.destination = (a 13).key ∧ plan.authority = (a 14).key ∧
    plan.amount.val = pub.amount.val ∧ 0 < plan.amount.val ∧
    TransferChecked10 token (a 12).key (a 11).key (a 13).key (a 14).key
      plan.amount plan.decimals = .ok plan.instruction ∧
    instructionOp3 (plan.instruction,[pool]) = some (.transfer (a 12).key (a 13).key plan.amount.val) ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
    solana_pubkey.Pubkey.create_program_address
      (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
    solana_pubkey.Pubkey.create_program_address
      (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) ∧
    ∃ (reported : solana_pubkey.Pubkey) (returnedBytes : alloc.vec.Vec U8)
      (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      VerifierConclusion22 a dispatch reported returnedBytes entry ∧
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global returnedBytes = .ok verified.authenticated.exact_bytes ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 returnedBytes.deref =
        .ok (.Ok verified.authenticated.value)

def Completed24 (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (images : Fin 17 → Slice U8) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (base : account_write.AccountCopyV1) (bytes : Fin 18 → Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1)
    (entry : EntryValue21) (entryImage : Array U8 192#usize)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (bump : U8) : Prop :=
  Completed22 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified entry entryImage g r bump ∧ LegacyRegistryMode24 pool a wire ∧
  let plan := Plan21 token a bump
  let marker : nullifier.PlannedPairForestNullifierMarkerV1 := ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩
  let append := PageAppend12 (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root)
  let root := WitnessRoot22 pool a wire (Cells18 a images) lamports rest dispatch plan verified marker append
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
    (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8)
  Layer1Conclusion24 pool token a wire slot rent runtime runtime root 1#usize

theorem legacy_mode_of_loaded24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (wire : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (loaded : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs))
    (flag : inputs.master.verifier_policy.flags = 0#u8) : LegacyRegistryMode24 pool a wire := by
  intro other otherLoaded
  have same := core.result.Result.Ok.inj (Result.ok_injective (loaded.symm.trans otherLoaded))
  subst other
  exact flag

theorem relative_whole_and_consistent24
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump rb eb : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 17 → Slice U8) (digest : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (slot : U64)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data)) :
    ∃ (registryKey : solana_pubkey.Pubkey) (bytes : Fin 18 → Array U8 32#usize) (zero : solana_pubkey.Pubkey),
    let a := Accounts22 pool token loader system nativeLoader registryKey raw
    solana_pubkey.Pubkey.new_from_array registry = .ok registryKey ∧
    solana_pubkey.Pubkey.to_bytes registryKey = .ok registry ∧
    solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i)) ∧
    ∀ closed : Closed22c,
    (∀ b ∈ [bytes 17,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release,bytes 2,bytes 9],
      NonzeroBytes18 b) → hints.next_page = 0#u8 →
    ∃ (wire : Slice U8) (requestImage : Array U8 320#usize) (m : Array U8 384#usize)
      (c : Array U8 192#usize) (l : Array U8 768#usize) (inputs : pair_forest.TerminalInputsV1)
      (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
      (ri : Array U8 128#usize) (ei : Array U8 192#usize) (result : TerminalResult18)
      (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize),
    inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13))⟩ ∧
    inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump ∧
    inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
    inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok c) ∧
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
      (MarkerPlain21 (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧ (∀ x ∈ seed.val, x.val < 128) ∧
    result.verified_afterstate.next_pair_index = 2#u64 ∧
    let images := FullImages22 ri ei (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
    let dispatch := Dispatch22 a requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    ObsConsistent21 pool token loader system nativeLoader zero registryKey a bytes registry images inputs hints profile release rb eb
      digest seed hash rent g r back lamports dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) markerImage ∧
    AllocationConsistent22 result nextImage resultImage ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
      AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
      Obs22 pool token loader system nativeLoader registryKey a bytes inputs m c l ri ei images profile release rb eb
        hints digest seed hash base rent lamports g r back dispatch verified markerImage →
      Completed24 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified
        (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb) ei g r hints.vault_authority ∧
      solana_pubkey.Pubkey.create_program_address
        (CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump) pool = .ok (.Ok (a 1).key)) := by
  obtain ⟨registryKey,bytes,zero,registryCtor,registryReturned,zeroCtor,returned,continuation⟩ :=
    relative_whole_and_consistent22c pool token loader system nativeLoader raw deployment registry authority binding profile release
      masterBump checkpointBump laneBump rb eb hints background digest hash base rent runtime lamports rest slot g r back
      fixed total candidateC different verifierPool verifierToken unique systemKey tokenKey guards handles
  refine ⟨registryKey,bytes,zero,registryCtor,registryReturned,zeroCtor,returned,?_⟩
  intro closed nonzero nextZero
  obtain ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,ri,ei,result,nextImage,resultImage,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,nextIndex,
    consistent,allocation,complete⟩ := continuation closed nonzero nextZero
  refine ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,ri,ei,result,nextImage,resultImage,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,nextIndex,
    consistent,allocation,?_⟩
  intro carried cloneRow obs
  obtain ⟨completed,checkpointAddress⟩ := complete carried cloneRow obs
  have mode := legacy_mode_of_loaded24 pool _ wire inputs completed.1.1 (by rw [masterEq]; rfl)
  have concluded := withdraw_layer1_24 thenRow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ completed.2.2.1 mode
  exact ⟨⟨completed,mode,concluded⟩,checkpointAddress⟩

/-- The candidate std row agrees with the finite checkpoint-selector observation. -/
theorem then_some_observation24
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    core.bool.Bool.then_some true (16#usize) = .ok (some (16#usize)) := thenRow true (16#usize)

#print axioms legacy_mode_of_loaded24
#print axioms relative_whole_and_consistent24
#print axioms then_some_observation24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawLayer1Statement24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawLayer1Statement24.lean`.
```lean
import AspisWithdrawPhysical24
import AspisWithdrawDepth24
import AspisWithdrawReceipts24
import AspisWithdrawRegisteredKey24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
def Statement24 : Prop :=
  AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24 →
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n →
  LegacyRegistryMode24 pool a data →
  LocalPhysical10 pool token (a 12).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (masterBytes : Array U8 32#usize),
    SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
    inputs.request.public = .Withdrawal pub ∧
    plan.instruction.program_id = token ∧ plan.vault = (a 12).key ∧ plan.mint = (a 11).key ∧
    plan.destination = (a 13).key ∧ plan.authority = (a 14).key ∧
    plan.amount.val = pub.amount.val ∧ 0 < plan.amount.val ∧
    TransferChecked10 token (a 12).key (a 11).key (a 13).key (a 14).key
      plan.amount plan.decimals = .ok plan.instruction ∧
    instructionOp3 (plan.instruction,[pool]) = some (.transfer (a 12).key (a 13).key plan.amount.val) ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
    solana_pubkey.Pubkey.create_program_address
      (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
    solana_pubkey.Pubkey.create_program_address
      (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) ∧
    ∃ (reported : solana_pubkey.Pubkey) (returnedBytes : alloc.vec.Vec U8)
      (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      VerifierConclusion22 a dispatch reported returnedBytes entry ∧
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global returnedBytes = .ok verified.authenticated.exact_bytes ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 returnedBytes.deref =
        .ok (.Ok verified.authenticated.value)


theorem withdraw_layer1_18_24
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) : Statement18 := by
  intro pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n h
  have physical := physical24 h thenRow
  have one := depth24 h
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  obtain ⟨inputs',header',marker',plan',verified',dispatch',append',pub',masterBytes',source',_,_,receipts⟩ := receipts24 h thenRow
  have coherent := source_plan_unique24 (left := source') (right := source)
  rw [coherent.2] at receipts
  exact ⟨physical,one,inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,program,vaultEq,mint,destination,authority,amount,positive,built,
    transfer_operation24 _ _ _ _ _ _ _ _ [pool] built,receipts,keyBytes,authorityCreate,vaultCreate⟩

/-- Complete Layer 1 conclusion under the named std row and the candidate
legacy-policy caller configuration. No physical clause is a premise. -/
theorem withdraw_layer1_24 : Statement24 := by
  intro thenRow pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n h mode
  obtain ⟨physical,one,inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,program,vaultEq,mint,destination,authority,amount,positive,built,operation,
    receipts,keyBytes,authorityCreate,vaultCreate⟩ :=
    withdraw_layer1_18_24 thenRow pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n h
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  have invoked := invoke_at_source24 (source := source)
  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,decoded⟩ :=
    verifier_return24 a dispatch verified.authenticated fixed clones invoked
  obtain ⟨entry,entryImage,guard,release,borrowed,dereferenced,entryDecoded,registered⟩ :=
    registry_at_source24 (mode := mode) (source := source)
  exact ⟨physical,one,inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,program,vaultEq,mint,destination,authority,amount,positive,built,operation,
    receipts,keyBytes,authorityCreate,vaultCreate,reported,returnedBytes,entry,entryImage,guard,release,
    borrowed,dereferenced,entryDecoded,⟨selected,registered,reportedEq,callOk,rfl,rfl,rfl⟩,allocated,decoded⟩

#print axioms withdraw_layer1_18_24
#print axioms withdraw_layer1_24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawLayer2Plug24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawLayer2Plug24.lean`.
```lean
import AspisWithdrawLayer1Statement24
import AspisWithdrawConsumer18
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.Payment AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
theorem withdraw_layer2_with_debit24 (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPool : PoolCalls11 pool root = 1) :
    PhysicalTransaction pool token (a 12).key t rss ∧
    SolvencyConclusion4 pool token (a 12).key [rss] t.1.before t.1.after ∧
    ∃ amount : Nat, 0 < amount ∧ debits16 pool token (a 12).key rss.flatten = amount := by
  exact withdraw_layer2_with_debit18 (withdraw_layer1_18_24 thenRow) pool token a data slot rent runtime runtimeOut
    cells lamports root entryIx depth top n h system t rss systemDifferent preprocess committed rootEnumeration
    soleRoot threading receiptAssembly onlyPool

#print axioms withdraw_layer2_with_debit24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawLayout24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawLayout24.lean`.
```lean
import AspisWithdrawEntryCounter24
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem layout_same_page24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (lane : Lane12) (withdrawal : Bool)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (n : Nat) (counter : lane.tree.next_leaf_index.val = n)
    (positive : 0 < n) (bounded : n+1 < 2^64) (samePage : n/256 = (n+1)/256)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (success : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) lane withdrawal hints = .ok (.Ok layout)) :
    ∃ header, layout = Layout18 header ∧ withdrawal = true ∧
      pair_forest.validate_lane_current_page pool (a 2) (a 3) lane true (some hints.current_page) = .ok (.Ok header) := by
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  have at3 : Slice.index_usize (Entry18 a) 3#usize = .ok (a 3) := by simp [Entry18,Slice.index_usize]
  have width : Slice.len (Entry18 a) = 17#usize := by apply UScalar.eq_of_val_eq; simp [Entry18,Slice.len]
  have nonzero : lane.tree.next_leaf_index ≠ 0#u64 := by intro e; have bad := congrArg UScalar.val e; simp only [counter,UScalar.ofNatCore_val_eq] at bad; omega
  have nextValue : (U64.wrapping_add lane.tree.next_leaf_index (1#u64)).val = n+1 := by
    rw [U64.wrapping_add_val_eq,counter]
    simp only [UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (by simpa [UScalar.size_def] using bounded)
  obtain ⟨current,currentOk,currentPage,_⟩ := AspisRefine.PoolHash2.root_location_success lane.tree.next_leaf_index
  obtain ⟨next,nextOk,nextPage,_⟩ := AspisRefine.PoolHash2.root_location_success (U64.wrapping_add lane.tree.next_leaf_index (1#u64))
  have pageEq : current.page_number = next.page_number := by
    apply UScalar.eq_of_val_eq
    rw [currentPage,nextPage,counter,nextValue,samePage]
  have w4_1 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize := usize_add_eq _ _ _ (by decide)
  have w4_2 : Usize.wrapping_add (4#usize) (2#usize) = 6#usize := usize_add_eq _ _ _ (by decide)
  have w4_3 : Usize.wrapping_add (4#usize) (3#usize) = 7#usize := usize_add_eq _ _ _ (by decide)
  have w4_5 : Usize.wrapping_add (4#usize) (5#usize) = 9#usize := usize_add_eq _ _ _ (by decide)
  have w4_6 : Usize.wrapping_add (4#usize) (6#usize) = 10#usize := usize_add_eq _ _ _ (by decide)
  have w4_7 : Usize.wrapping_add (4#usize) (7#usize) = 11#usize := usize_add_eq _ _ _ (by decide)
  have w16_1 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize := usize_add_eq _ _ _ (by decide)
  have w11_1 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize := usize_add_eq _ _ _ (by decide)
  have checkedTrue : Usize.checked_add (11#usize) (5#usize) = some (16#usize) := AspisRefine.PoolHash2.checked_add_small2 _ _ _ (by decide)
  have checkedFalse : Usize.checked_add (11#usize) (0#usize) = some (11#usize) := AspisRefine.PoolHash2.checked_add_small2 _ _ _ (by decide)
  unfold AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24 at thenRow
  have count12 : pair_forest.require_exact_account_count (Entry18 a) (12#usize) = .ok (.Err solana_program_error.ProgramError.InvalidArgument) := by
    simp [pair_forest.require_exact_account_count,width]
  have count17 : pair_forest.require_exact_account_count (Entry18 a) (17#usize) = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count,width]
  cases withdrawal <;> unfold pair_forest.plan_pair_forest_spend_layout_v1 at success
  all_goals
    simp only [width,at2,at3,currentOk,nextOk,lift,bind_ok,ite_eq_right nonzero,ite_eq_left pageEq,
      Bool.false_eq_true,ite_false,ite_true,w4_1,w4_2,w4_3,w4_5,w4_6,w4_7,
      checkedTrue,checkedFalse,thenRow,core.option.Option.is_some,Option.isSome,core.convert.num.FromUsizeBool.from,
      w16_1,w11_1,count12,count17,core.result.Result.Insts.CoreOpsTry.branch] at success
    accepted_steps success
    all_goals
      have same := core.result.Result.Ok.inj (Result.ok_injective success)
      exact ⟨_,same.symm,rfl,by assumption⟩

#print axioms layout_same_page24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawNested24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawNested24.lean`.
```lean
import AspisWithdrawAdmission24
import AspisDepositTokenEffects16
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem nested24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    Nested4 pool token [] root := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨b,v,c,w1,w2,w3,w4,tokenBody,ix,masterBytes',entryProgram,keyBytes',shape,readOnly,tokenRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan verified dispatch append source
  have invoked := invoke_at_source24 (source := source)
  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,returnedDecoded⟩ :=
    verifier_return24 a dispatch verified.authenticated fixed clones invoked
  rw [shape]
  simp [Nested4,Body18,entryProgram,program,VerifierInstruction18,selected,different,Ne.symm different,verifierPool,verifierToken]

#print axioms nested24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawObservations24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawObservations24.lean`.
```lean
import AspisWithdrawReturn24
import AspisWithdrawValues24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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

variable (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
  (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
  (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
  (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
  (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
  (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
  (append : history.RootPageAppendOneV1)

theorem invoke_at_source24
    (source : SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append) :
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
      pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
      dispatch (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () =
        .ok (.Ok verified.authenticated,()) := by
  obtain ⟨other,planned,invoked⟩ := verify_dispatch24 pool a inputs header slot verified source.2.2.2.2.1
  have same := core.result.Result.Ok.inj (Result.ok_injective (planned.symm.trans source.2.2.2.1))
  subst other
  exact invoked

theorem writes_at_source24
    (source : SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append)
    (handler : pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) data slot rent runtime = .ok (.Ok (),runtimeOut)) :
    pair_forest.write_terminal_accounts_v1 (Entry18 a) (Layout18 header) inputs.lane verified marker.encoded_marker none = .ok (.Ok ()) := by
  obtain ⟨otherInputs,layout,otherMarker,withdrawal,created,runtime1,otherVerified,loaded,prepared,verifiedOk,settled,writes⟩ :=
    handler_stages24 pool a data slot rent runtime runtimeOut handler
  have inputsEq := core.result.Result.Ok.inj (Result.ok_injective (loaded.symm.trans source.1))
  subst otherInputs
  have prepEq := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (prepared.symm.trans source.2.1)))
  have layoutEq := congrArg Prod.fst prepEq
  have markerEq := congrArg (fun x => x.2.1) prepEq
  have createdEq := congrArg (fun x => x.2.2.2) prepEq
  dsimp only at layoutEq markerEq createdEq
  rw [layoutEq] at verifiedOk writes
  rw [markerEq,createdEq] at writes
  have verifiedEq := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (verifiedOk.symm.trans source.2.2.2.2.1)))
  try dsimp only at verifiedEq
  rw [verifiedEq] at writes
  exact writes

theorem source_plan_unique24
    {otherInputs : pair_forest.TerminalInputsV1} {otherHeader : history.RootPageHeaderV1}
    {otherMarker : nullifier.PlannedPairForestNullifierMarkerV1} {otherPlan : vault.LegacyWithdrawalTransferPlanV1}
    {otherVerified : pair_forest.TerminalVerifiedV1} {otherDispatch : pair_forest_dispatch.PlannedPairForestDispatchV1}
    {otherAppend : history.RootPageAppendOneV1}
    (left : SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append)
    (right : SourceSites18 pool a data slot rent runtime runtimeOut otherInputs otherHeader otherMarker otherPlan otherVerified otherDispatch otherAppend) :
    inputs = otherInputs ∧ plan = otherPlan := by
  have inputsEq := core.result.Result.Ok.inj (Result.ok_injective (left.1.symm.trans right.1))
  subst otherInputs
  have prepEq := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (left.2.1.symm.trans right.2.1)))
  have planEq := congrArg (fun x => x.2.2.1) prepEq
  dsimp only at planEq
  exact ⟨rfl,Option.some.inj planEq⟩

#print axioms source_plan_unique24

#print axioms invoke_at_source24
#print axioms writes_at_source24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawPhysical24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawPhysical24.lean`.
```lean
import AspisWithdrawRootSuccess24
import AspisWithdrawEndpoints24
import AspisWithdrawFrames24
import AspisWithdrawNested24
import AspisWithdrawTokenEffects24
import AspisWithdrawScope24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem physical24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    LocalPhysical10 pool token (a 12).key root :=
  ⟨root_success24 h,endpoints24 h thenRow,frames24 h thenRow,nested24 h thenRow,
    token_effects24 h thenRow,scope24 h thenRow⟩

#print axioms physical24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawPrepare24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawPrepare24.lean`.
```lean
import AspisWithdrawLayout24
import AspisDepositVault16
import AspisWithdrawSourceSteps24

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem prepare_layout24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (withdrawal : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (success : pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok (layout,marker,withdrawal,created),runtimeOut)) :
    pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.hints =
      .ok (.Ok layout) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.prepare_terminal_marker_v1 at success
  simp only [at0,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame,core.convert.FromSame.from] at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    have layoutEq := congrArg Prod.fst same
    dsimp only at layoutEq
    rw [←layoutEq]
    assumption

theorem classify_owned24 (pool : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (preparation : nullifier.NullifierMarkerPreparationV1)
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq) (owner : info.owner = pool)
    (success : nullifier.classify_nullifier_marker_account_v1 pool info = .ok (.Ok preparation)) :
    preparation = .PopulateProgramOwnedZeroed := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at row
  unfold nullifier.classify_nullifier_marker_account_v1 at success
  simp only [owner,row,decide_true,bind_ok] at success
  accepted_steps24 success
  all_goals exact (core.result.Result.Ok.inj (Result.ok_injective success)).symm

theorem marker_plan_owned24 (pool : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (value : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq) (owner : info.owner = pool)
    (success : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool info value = .ok (.Ok marker)) :
    marker.preparation = .PopulateProgramOwnedZeroed := by
  unfold nullifier.plan_pair_forest_nullifier_marker_consumption_v1 at success
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame,core.convert.FromSame.from] at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    apply classify_owned24 pool info _ row owner
    assumption

theorem marker_no_allocate24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (seeds : Slice (Slice U8))
    (planned ready : nullifier.PlannedPairForestNullifierMarkerV1) (created : Option Usize)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (preparation : planned.preparation = .PopulateProgramOwnedZeroed)
    (success : processor.create_pair_forest_nullifier_marker_if_needed_v1 solana runtime pool (a 0) seeds
      (a 4) (a 5) (a 6) planned rent = .ok (.Ok (ready,created),runtimeOut)) :
    ready = planned ∧ created = none := by
  unfold processor.create_pair_forest_nullifier_marker_if_needed_v1 at success
  simp [nullifier.PlannedPairForestNullifierMarkerV1.impl.preparation,preparation,
    nullifier.NullifierMarkerPreparationV1.Insts.CoreCmpPartialEqNullifierMarkerPreparationV1.eq,
    nullifier.NullifierMarkerPreparationV1.read_discriminant,lift,bind_ok,
    Bool.false_eq_true,ite_false,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame,core.convert.FromSame.from] at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    exact ⟨(congrArg Prod.fst same).symm,(congrArg Prod.snd same).symm⟩

theorem loaded_withdrawal24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (flag : inputs.withdrawal = true)
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs)) :
    ∃ pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1,
      inputs.request.public = .Withdrawal pub := by
  unfold pair_forest.load_terminal_inputs_v1 at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same] at flag ⊢
    first | exact ⟨_,rfl⟩ | cases flag

theorem prepare_selected24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (header : history.RootPageHeaderV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (withdrawal : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq) (owner : (a 4).owner = pool)
    (selected : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.hints =
      .ok (.Ok (Layout18 header)))
    (success : pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok (Layout18 header,marker,withdrawal,created),runtimeOut)) :
    marker.preparation = .PopulateProgramOwnedZeroed ∧ created = none ∧
    ∃ masterBytes : Array U8 32#usize,
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0) inputs.master inputs.request
        11#usize inputs.hints = .ok (.Ok withdrawal) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at4 : Slice.index_usize (Entry18 a) 4#usize = .ok (a 4) := by simp [Entry18,Slice.index_usize]
  have at5 : Slice.index_usize (Entry18 a) 5#usize = .ok (a 5) := by simp [Entry18,Slice.index_usize]
  have at6 : Slice.index_usize (Entry18 a) 6#usize = .ok (a 6) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.prepare_terminal_marker_v1 at success
  simp only [at0,selected,Layout18,at4,at5,at6,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame,core.convert.FromSame.from] at success
  accepted_steps24 success
  all_goals
    try casesm* Unit
    have prep := marker_plan_owned24 pool (a 4) _ _ row owner (by assumption)
    have noAlloc := marker_no_allocate24 pool a _ _ _ _ rent runtime runtimeOut prep (by assumption)
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    have markerEq := congrArg (fun x => x.2.1) same
    have planEq := congrArg (fun x => x.2.2.1) same
    have createdEq := congrArg (fun x => x.2.2.2) same
    dsimp only at markerEq planEq createdEq
    refine ⟨?_,?_,_,by assumption,?_⟩
    · rw [←markerEq,noAlloc.1]; exact prep
    · rw [←createdEq]; exact noAlloc.2
    · rw [←planEq]; assumption

#print axioms prepare_layout24
#print axioms classify_owned24
#print axioms marker_plan_owned24
#print axioms marker_no_allocate24
#print axioms loaded_withdrawal24
#print axioms prepare_selected24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawProjection24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawProjection24.lean`.
```lean
import AspisWithdrawValues24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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

def SourceProjection24 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (claim : pair_forest.TerminalInputsV1 → vault.LegacyWithdrawalTransferPlanV1 →
      aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1 → Array U8 32#usize → Prop) : Prop :=
  ∃ inputs header marker plan verified dispatch append pub masterBytes,
    SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
    inputs.request.public = .Withdrawal pub ∧
    solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧ claim inputs plan pub masterBytes

end AspisRefine.BorrowFix24
end
```

## AspisWithdrawReceipts24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawReceipts24.lean`.
```lean
import AspisWithdrawProjection24
import AspisWithdrawObservations24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem receipts24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    SourceProjection24 pool a data slot rent runtime runtimeOut
      (fun _ plan _ _ => scopedReceipts16 token [] root = [(plan.instruction,[pool])]) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨b,v,c,w1,w2,w3,w4,tokenBody,ix,masterBytes',entryProgram,keyBytes',shape,readOnly,tokenRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan verified dispatch append source
  have invoked := invoke_at_source24 (source := source)
  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,returnedDecoded⟩ :=
    verifier_return24 a dispatch verified.authenticated fixed clones invoked
  refine ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,source,publicEq,keyBytes,?_⟩
  rw [shape]
  simp [scopedReceipts16,Body18,entryProgram,program,VerifierInstruction18,selected,different,verifierToken]

#print axioms receipts24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawRegisteredKey24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawRegisteredKey24.lean`.
```lean
import AspisWithdrawRegistry24
import AspisWithdrawCallProjection24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem registry_at_source24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1)
    (mode : LegacyRegistryMode24 pool a data)
    (source : SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append) :
    ∃ (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      solana_pubkey.Pubkey.to_bytes dispatch.selected_verifier = .ok entry.verifier_program := by
  obtain ⟨selection,authenticated,checked,keyBytes⟩ := dispatch_authentication24 pool a inputs slot dispatch source.2.2.2.1
  obtain ⟨entry,entryImage,guard,release,borrowed,dereferenced,decoded,bytesEq⟩ :=
    legacy_registry_entry24 (a 0).key a inputs.master.verifier_policy selection slot authenticated (mode inputs source.1) checked
  exact ⟨entry,entryImage,guard,release,borrowed,dereferenced,decoded,by rw [bytesEq]; exact keyBytes⟩

variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem registered_key24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (mode : LegacyRegistryMode24 pool a data) :
    CallProjection24 pool a data slot rent runtime runtimeOut (fun dispatch _ =>
      dispatch.selected_verifier = (a 9).key ∧
      ∃ (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      solana_pubkey.Pubkey.to_bytes dispatch.selected_verifier = .ok entry.verifier_program) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,destination,
    source,publicEq,keyBytes,identityPlan,writes,invoked⟩ := source24 h thenRow
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,decoded⟩ :=
    verifier_return24 a dispatch verified.authenticated fixed clones invoked
  exact ⟨inputs,header,marker,plan,verified,dispatch,append,source,selected,
    registry_at_source24 (mode := mode) (source := source)⟩

#print axioms registry_at_source24
#print axioms registered_key24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawRegistry24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawRegistry24.lean`.
```lean
import AspisWithdrawObservations24
import AspisPoolHashPolicy3
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Candidate caller configuration: this invocation loads the legacy policy
mode, whose flags are zero. No registry entry, callee or return value occurs
in this premise. -/
def LegacyRegistryMode24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (data : Slice U8) : Prop :=
  ∀ inputs, pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs) →
    inputs.master.verifier_policy.flags = 0#u8

theorem array_ne_false24 {n : Usize} (a b : Array U8 n)
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok false) : a = b := by
  change (do let eq ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b
             Result.ok (!eq)) = .ok false at h
  obtain ⟨eq,he,h⟩ := bind_ok_inv _ _ _ h
  have ht : eq = true := by cases eq <;> simp_all
  subst eq
  have he' : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 (Array.to_slice a) (Array.to_slice b) = .ok true := by
    simpa [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.to_slice] using he
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 (Array.to_slice a) (Array.to_slice b)
    (by intro x y; simp)
  rw [he'] at hs
  have hab : Array.to_slice a = Array.to_slice b := by simpa using hs
  apply Aeneas.Std.Array.ext
  simpa [Array.to_slice] using congrArg Slice.val hab

open Lean Meta Elab Tactic in
elab "name_registry_entry24" entryName:ident : tactic => withMainContext do
  for decl in ← getLCtx do
    if decl.type.isAppOf ``Eq then
      let lhs := decl.type.getAppArgs[1]!
      if lhs.isAppOf ``core.array.equality.PartialEqArray.ne then
        for arg in lhs.getAppArgs do
          if arg.isAppOf ``aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV1.verifier_program then
            let es ← Term.exprToSyntax arg.getAppArgs.back!
            evalTactic (← `(tactic| let $entryName:ident := $es))
            return
  throwError "no checked registry entry"

theorem legacy_registry_entry24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1) (slot : U64) (authenticated : registry.AuthenticatedVerifierSelectionV1)
    (flag : policy.flags = 0#u8)
    (success : registry.authenticate_verifier_selection_v1 pool policy (Registry18 a) selection slot = .ok (.Ok authenticated)) :
    ∃ (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      entry.verifier_program = selection.verifier_program := by
  have registryLength : Slice.len (Registry18 a) = 2#usize := by
    apply UScalar.eq_of_val_eq; simp [Registry18,Slice.len_val]
  have registry0 : Slice.index_usize (Registry18 a) 0#usize = .ok (a 7) := by simp [Registry18,Slice.index_usize]
  have registry1 : Slice.index_usize (Registry18 a) 1#usize = .ok (a 8) := by simp [Registry18,Slice.index_usize]
  have immFlag : aspis_statement.pool_v1.format.POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT = .ok (2#u8) := AspisRefine.PoolHash3.policy_deployment_flag3
  have zeroAnd : ((0#u8) &&& (2#u8)) = 0#u8 := by decide
  unfold registry.authenticate_verifier_selection_v1 at success
  simp only [flag,immFlag,zeroAnd,registryLength,registry0,registry1,lift,bind_ok,
    show (0#u8 != 0#u8) = false from rfl, show (2#usize != 2#usize) = false from rfl,
    Bool.false_eq_true,ite_false] at success
  accepted_steps24 success
  all_goals
    name_registry_entry24 entry
    refine ⟨entry,_,_,_,by assumption,by assumption,?_,?_⟩
    · eapply mapped_source_ok10 <;> assumption
    · apply array_ne_false24
      assumption

theorem dispatch_authentication24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (slot : U64)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (success : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok dispatch)) :
    ∃ (selection : registry.VerifierSelectionV1) (authenticated : registry.AuthenticatedVerifierSelectionV1),
      registry.authenticate_verifier_selection_v1 (a 0).key inputs.master.verifier_policy (Registry18 a) selection slot = .ok (.Ok authenticated) ∧
      solana_pubkey.Pubkey.to_bytes dispatch.selected_verifier = .ok selection.verifier_program := by
  unfold pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 at success
  accepted_steps24 success
  all_goals
    unfold pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1 at success
    accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    exact ⟨_,_,by assumption,by assumption⟩

#print axioms dispatch_authentication24

#print axioms array_ne_false24
#print axioms legacy_registry_entry24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawReturn24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawReturn24.lean`.
```lean
import AspisWithdrawSource24
import AspisWithdrawClones24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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

local notation "verifierRuntime" => pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1

theorem selected_program24 (info : solana_account_info.AccountInfo) (selected : solana_pubkey.Pubkey)
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (success : pair_forest_dispatch.require_verifier_program info selected = .ok (.Ok ())) :
    selected = info.key := by
  unfold pair_forest_dispatch.require_verifier_program at success
  accepted_steps24 success
  all_goals
    have checked : core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey info.key selected = .ok false := by assumption
    exact (ne_false16 row checked).symm

theorem verifier_return24 (a : Fin 17 → solana_account_info.AccountInfo)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (auth : pair_forest_dispatch.AuthenticatedPairForestResultV1) (fixed : Fixed10)
    (clones : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (success : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 verifierRuntime dispatch
      (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () = .ok (.Ok auth,())) :
    ∃ reported returnedBytes,
      dispatch.selected_verifier = (a 9).key ∧ reported = dispatch.selected_verifier ∧
      account_write.invoke_for_return_data_v1 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) =
        .ok (.Ok (some (reported,returnedBytes))) ∧
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global returnedBytes = .ok auth.exact_bytes ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 returnedBytes.deref = .ok (.Ok auth.value) := by
  have registryLength : Slice.len (Registry18 a) = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [Registry18,Slice.len_val]
  have registry0 : Slice.index_usize (Registry18 a) 0#usize = .ok (a 7) := by simp [Registry18,Slice.index_usize]
  have registry1 : Slice.index_usize (Registry18 a) 1#usize = .ok (a 8) := by simp [Registry18,Slice.index_usize]
  have checkpoint0 : Slice.index_usize (VerifierCheckpoint18 a) 0#usize = .ok (a 16) := by simp [VerifierCheckpoint18,Slice.index_usize]
  have metaRow := fixed.2.2.1
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metaRow
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 at success
  simp only [registryLength,registry0,registry1,checkpoint0,Slice.from_val,
    show (2#usize != 2#usize) = false from rfl,Bool.false_eq_true,ite_false,
    metaRow.2,lift,bind_ok,Array.to_slice,Array.make_val,
    pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1,
    pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1] at success
  accepted_steps24 success
  all_goals
    source_clones24 clones
    accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    rw [←same]
    refine ⟨_,_,selected_program24 (a 9) _ fixed.1 (by assumption),ne_false16 fixed.1 (by assumption),?_,by assumption,?_⟩
    · simpa only [VerifierInstruction18,VerifierInfos18,alloc.slice.Slice.into_vec,Array.to_slice,Array.make_val] using (by assumption)
    · eapply mapped_source_ok10 <;> assumption

#print axioms selected_program24
#print axioms verifier_return24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawReturnBytes24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawReturnBytes24.lean`.
```lean
import AspisWithdrawCallProjection24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem return_bytes24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    CallProjection24 pool a data slot rent runtime runtimeOut (fun dispatch auth => ∃ reported returnedBytes, account_write.invoke_for_return_data_v1 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) = .ok (.Ok (some (reported,returnedBytes))) ∧
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global returnedBytes = .ok auth.exact_bytes ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 returnedBytes.deref = .ok (.Ok auth.value)) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,destination,
    source,publicEq,keyBytes,identityPlan,writes,invoked⟩ := source24 h thenRow
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,decoded⟩ :=
    verifier_return24 a dispatch verified.authenticated fixed clones invoked
  exact ⟨inputs,header,marker,plan,verified,dispatch,append,source,⟨reported,returnedBytes,callOk,allocated,decoded⟩⟩

#print axioms return_bytes24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawReturnProgram24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawReturnProgram24.lean`.
```lean
import AspisWithdrawCallProjection24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem return_program24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    CallProjection24 pool a data slot rent runtime runtimeOut (fun dispatch _ => ∃ reported returnedBytes, account_write.invoke_for_return_data_v1 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) = .ok (.Ok (some (reported,returnedBytes))) ∧ reported = dispatch.selected_verifier ∧ dispatch.selected_verifier = (a 9).key) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,destination,
    source,publicEq,keyBytes,identityPlan,writes,invoked⟩ := source24 h thenRow
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,decoded⟩ :=
    verifier_return24 a dispatch verified.authenticated fixed clones invoked
  exact ⟨inputs,header,marker,plan,verified,dispatch,append,source,⟨reported,returnedBytes,callOk,reportedEq,selected⟩⟩

#print axioms return_program24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawRootSuccess24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawRootSuccess24.lean`.
```lean
import AspisWithdrawDepth24
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem root_success24 (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n) :
    root.RootSuccess := by
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨_,signers,b,c,ok,body,shape⟩ := reached
  rw [shape] at allSuccess ⊢
  exact allSuccess.1

#print axioms root_success24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawScope24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawScope24.lean`.
```lean
import AspisWithdrawAdmission24
import AspisDepositTokenEffects16
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem scope24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    Scope4 pool token (a 12).key [] root := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨b,v,c,w1,w2,w3,w4,tokenBody,ix,masterBytes',entryProgram,keyBytes',shape,readOnly,tokenRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan verified dispatch append source
  have invoked := invoke_at_source24 (source := source)
  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,returnedDecoded⟩ :=
    verifier_return24 a dispatch verified.authenticated fixed clones invoked
  have decoded := transfer_operation24 _ _ _ _ _ _ _ _ [pool] built
  rw [shape]
  simp [Scope4,Body18,entryProgram,program,VerifierInstruction18,selected,different,verifierPool,verifierToken,decoded]

#print axioms scope24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawSignedCall24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawSignedCall24.lean`.
```lean
import AspisWithdrawObservations24
import AspisWithdrawClones24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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

theorem withdrawal_infos24 (a : Fin 17 → solana_account_info.AccountInfo)
    (infos : Array solana_account_info.AccountInfo 5#usize)
    (back : core.result.Result (Array solana_account_info.AccountInfo 5#usize) solana_program_error.ProgramError → Unit)
    (fixed : Fixed10) (unique : Function.Injective (fun i => (a i).key))
    (clones : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (success : vault.exact_withdrawal_transfer_account_infos_v1 (Token18 a) = .ok (.Ok infos,back)) :
    Array.to_slice infos = Settlement18 a := by
  have at0 : Slice.index_usize (Token18 a) 0#usize = .ok (a 11) := by simp [Token18,Slice.index_usize]
  have at1 : Slice.index_usize (Token18 a) 1#usize = .ok (a 12) := by simp [Token18,Slice.index_usize]
  have at2 : Slice.index_usize (Token18 a) 2#usize = .ok (a 13) := by simp [Token18,Slice.index_usize]
  have at3 : Slice.index_usize (Token18 a) 3#usize = .ok (a 14) := by simp [Token18,Slice.index_usize]
  have at4 : Slice.index_usize (Token18 a) 4#usize = .ok (a 15) := by simp [Token18,Slice.index_usize]
  unfold vault.exact_withdrawal_transfer_account_infos_v1 at success
  rw [exact_five21 a unique fixed.1] at success
  simp only [at0,at1,at2,at3,at4,bind_ok] at success
  accepted_steps24 success
  all_goals
    source_clones24 clones
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    rw [←same]
    simp [Settlement18,Array.to_slice,Array.make_val]

theorem signed_call_at_source24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) (masterBytes : Array U8 32#usize)
    (fixed : Fixed10) (unique : Function.Injective (fun i => (a i).key))
    (clones : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (keyBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (success : pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry18 a) (a 0) 11#usize (some plan) = .ok (.Ok (),runtimeOut)) :
    ∃ vaultCopy destinationCopy,
      account_write.invoke_signed_copy_two_v1 plan.instruction (Settlement18 a)
        (SignedSeeds18 masterBytes plan.authority_bump) 0#usize 2#usize = .ok (.Ok (vaultCopy,destinationCopy)) := by
  have end16 : Usize.wrapping_add (11#usize) (5#usize) = 16#usize := usize_add_eq _ _ _ (by decide)
  have asRef := fixed.2.2.2.2.2.2.2.2.1 _ _ keyBytes
  unfold pair_forest.settle_terminal_withdrawal_v1 at success
  simp only [end16,token_suffix21,asRef,lift,bind_ok,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1] at success
  accepted_steps24 success
  all_goals
    have observations : ∃ (infos : Array solana_account_info.AccountInfo 5#usize)
      (back : core.result.Result (Array solana_account_info.AccountInfo 5#usize) solana_program_error.ProgramError → Unit)
      (out : account_write.AccountCopyV1 × account_write.AccountCopyV1),
      vault.exact_withdrawal_transfer_account_infos_v1 (Token18 a) = .ok (.Ok infos,back) ∧
      account_write.invoke_signed_copy_two_v1 plan.instruction (Array.to_slice infos)
        (Array.to_slice (Array.make 1#usize [Array.to_slice (Array.make 3#usize
          [vault.POOL_V1_VAULT_AUTHORITY_SEED,Array.to_slice masterBytes,Array.to_slice (Array.make 1#usize [plan.authority_bump])])]))
        0#usize 2#usize = .ok (.Ok out) := ⟨_,_,_,by assumption,by assumption⟩
    obtain ⟨infos,back,⟨vaultCopy,destinationCopy⟩,infoCall,invoked⟩ := observations
    have infosValue := withdrawal_infos24 a infos back fixed unique clones infoCall
    rw [infosValue] at invoked
    refine ⟨vaultCopy,destinationCopy,?_⟩
    simpa only [SignedSeeds18,AuthoritySeeds18,Array.to_slice,Array.make_val] using invoked

#print axioms withdrawal_infos24
#print axioms signed_call_at_source24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawSignedInstruction24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawSignedInstruction24.lean`.
```lean
import AspisWithdrawProjection24
import AspisWithdrawSignedCall24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem signed_instruction24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    SourceProjection24 pool a data slot rent runtime runtimeOut
      (fun _ plan _ masterBytes => ∃ vaultCopy destinationCopy,
        account_write.invoke_signed_copy_two_v1 plan.instruction (Settlement18 a)
          (SignedSeeds18 masterBytes plan.authority_bump) 0#usize 2#usize = .ok (.Ok (vaultCopy,destinationCopy))) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24 h thenRow
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  exact ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,source,publicEq,keyBytes,
    signed_call_at_source24 pool a plan runtime runtimeOut masterBytes fixed unique clones keyBytes source.2.2.2.2.2.1⟩

#print axioms signed_instruction24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawSource24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawSource24.lean`.
```lean
import AspisWithdrawSourceDispatch24
import AspisWithdrawTokenFields24
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem terminal_plan24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (withdrawal : Option vault.LegacyWithdrawalTransferPlanV1)
    (publicEq : inputs.request.public = .Withdrawal pub)
    (success : pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0) inputs.master inputs.request
      11#usize inputs.hints = .ok (.Ok withdrawal)) :
    ∃ (plan : vault.LegacyWithdrawalTransferPlanV1) (destination : solana_pubkey.Pubkey),
    withdrawal = some plan ∧
    solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok destination ∧
    vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool (a 0).key inputs.master.identity
      (Token18 a) destination pub.amount
      (some ⟨inputs.hints.vault_authority,inputs.hints.vault_token_account⟩) = .ok (.Ok plan) := by
  have end16 : Usize.wrapping_add (11#usize) (5#usize) = 16#usize := usize_add_eq _ _ _ (by decide)
  have at4 : Slice.index_usize (Token18 a) 4#usize = .ok (a 15) := by simp [Token18,Slice.index_usize]
  unfold pair_forest.plan_terminal_withdrawal_v1 at success
  simp only [publicEq,end16,token_suffix21,at4,pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault,lift,bind_ok] at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    exact ⟨_,_,same.symm,by assumption,by assumption⟩

theorem write_append24 (a : Fin 17 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (verified : pair_forest.TerminalVerifiedV1)
    (success : pair_forest.write_terminal_accounts_v1 (Entry18 a) (Layout18 header) inputs.lane verified marker.encoded_marker none = .ok (.Ok ())) :
    ∃ append, history.root_page_append_one_v1 header verified.authenticated.value.verified_afterstate.next_root = .ok append := by
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.write_terminal_accounts_v1 pair_forest.terminal_page_write_v1 at success
  simp only [Layout18,at2,pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value,bind_ok] at success
  accepted_steps24 success
  all_goals exact ⟨_,by assumption⟩
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

/-- Every snapshot is extracted from the same successful handler. The only
additional premise is the explicit std value row for the checkpoint selector. -/
theorem source24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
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
  obtain ⟨inputs,layout,marker,withdrawal,created,runtime1,verified,loaded,prepared,verifiedOk,settled,writes⟩ :=
    handler_stages24 pool a data slot rent runtime runtimeOut handler
  have layoutOk := prepare_layout24 pool a inputs layout marker withdrawal created rent runtime runtime1 prepared
  have counter := (loaded_counter24 pool a data inputs cells root carried entryData loaded).trans samePage.2.1
  obtain ⟨header,layoutEq,flag,_⟩ := layout_same_page24 pool a inputs.lane inputs.withdrawal inputs.hints layout n counter
    samePage.2.2.1 samePage.2.2.2.1 samePage.2.2.2.2 thenRow layoutOk
  subst layout
  obtain ⟨preparation,createdEq,masterBytes,keyBytes,planned⟩ :=
    prepare_selected24 pool a inputs header marker withdrawal created rent runtime runtime1 fixed.1 markerOwner layoutOk prepared
  subst created
  obtain ⟨pub,publicEq⟩ := loaded_withdrawal24 pool a data inputs flag loaded
  obtain ⟨plan,destination,planEq,_,identityPlan⟩ := terminal_plan24 pool a inputs pub withdrawal publicEq planned
  subst withdrawal
  have runtimeEq : runtime1 = runtime := Subsingleton.elim _ _
  subst runtime1
  obtain ⟨dispatch,dispatchOk,invoked⟩ := verify_dispatch24 pool a inputs header slot verified verifiedOk
  obtain ⟨append,appended⟩ := write_append24 a inputs header marker verified writes
  exact ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,destination,
    ⟨loaded,prepared,preparation,dispatchOk,verifiedOk,settled,appended⟩,publicEq,keyBytes,identityPlan,writes,invoked⟩

#print axioms terminal_plan24
#print axioms write_append24
#print axioms source24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawSourceDispatch24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawSourceDispatch24.lean`.
```lean
import AspisWithdrawPrepare24
import AspisDepositVault16
import AspisWithdrawSourceSteps24

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

local notation "verifierRuntime" => pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1

theorem verifier_ranges24 (a : Fin 17 → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry18 a) ⟨7#usize,9#usize⟩ = .ok (Registry18 a) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry18 a) ⟨16#usize,17#usize⟩ = .ok (VerifierCheckpoint18 a) := by
  constructor <;> simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    Entry18,Registry18,VerifierCheckpoint18,List.slice,Slice.eq_iff]

theorem host_dispatch24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (slot : U64)
    (auth : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (success : pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify
      () pool (a 0) (a 1) (a 2) inputs.master.verifier_policy (Registry18 a) (a 9) (a 10)
      (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok auth,())) :
    ∃ dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1,
    pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok dispatch) ∧
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 verifierRuntime dispatch
      (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () = .ok (.Ok auth,()) := by
  unfold pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify at success
  obtain ⟨result,dispatched,done⟩ := bind_ok_inv _ _ _ success
  have resultEq := congrArg Prod.fst (Result.ok_injective done)
  dsimp only at resultEq
  rw [resultEq] at dispatched
  unfold pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1 at dispatched
  clear success done resultEq
  have success := dispatched
  accepted_steps24 success
  all_goals
    have same := Result.ok_injective success
    try dsimp only at same
    refine ⟨_,by assumption,?_⟩
    have observed : ∃ out,
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 verifierRuntime _
        (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () = .ok out ∧ out.1 = .Ok auth :=
      ⟨_,by assumption,same⟩
    obtain ⟨⟨r,hostValue⟩,call,eq⟩ := observed
    cases hostValue
    dsimp only at eq
    rw [eq] at call
    exact call

theorem verify_dispatch24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (header : history.RootPageHeaderV1) (slot : U64) (verified : pair_forest.TerminalVerifiedV1)
    (success : pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pool (Entry18 a) inputs (Layout18 header) slot () = .ok (.Ok verified,())) :
    ∃ dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1,
    pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok dispatch) ∧
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 verifierRuntime dispatch
      (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () =
        .ok (.Ok verified.authenticated,()) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at1 : Slice.index_usize (Entry18 a) 1#usize = .ok (a 1) := by simp [Entry18,Slice.index_usize]
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  have at9 : Slice.index_usize (Entry18 a) 9#usize = .ok (a 9) := by simp [Entry18,Slice.index_usize]
  have at10 : Slice.index_usize (Entry18 a) 10#usize = .ok (a 10) := by simp [Entry18,Slice.index_usize]
  have w7 : Usize.wrapping_add (7#usize) (2#usize) = 9#usize := usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize := usize_add_eq _ _ _ (by decide)
  unfold pair_forest.verify_terminal_v1 at success
  simp only [Layout18,at0,at1,at2,at9,at10,w7,w16,(verifier_ranges24 a).1,(verifier_ranges24 a).2,lift,bind_ok] at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    rw [←same]
    apply host_dispatch24
    first | assumption | simpa only [Subsingleton.elim (α := Unit) _ ()] using (by assumption)

#print axioms verifier_ranges24
#print axioms host_dispatch24
#print axioms verify_dispatch24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawSourceSteps24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawSourceSteps24.lean`.
```lean
import AspisWithdrawStages24

/-! Source inversion with explicit product elimination at runtime boundaries.
This splits the returned tuple before analysing its Result projection. -/
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

open Lean in
private partial def productBase24 : Expr → Option Expr
  | .proj _ _ e => productBase24 e
  | .mdata _ e => productBase24 e
  | e@(.fvar _) => some e
  | e => if e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd then productBase24 e.getAppArgs.back! else none

open Lean Meta Elab Tactic in
elab "source_product24" h:ident : tactic => withMainContext do
  let decl ← (← getFVarId h).getDecl
  let lhs := decl.type.getAppArgs[1]!
  unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do throwError "not a bind"
  let mut selected : Option Expr := none
  for pred in lhs.getAppArgs do
    let mut disc : Option Expr := none
    if pred.isAppOf ``core.result.Result.Insts.CoreOpsTry.branch then
      disc := some pred.getAppArgs.back!
    else if let some app ← matchMatcherApp? pred true then
      disc := app.discrs.find? (fun d => !d.isFVar)
    if let some d := disc then
      if !d.isFVar then
        if let some base := productBase24 d then selected := some base
  let some base := selected | throwError "no product discriminant"
  let t ← whnf (← inferType base)
  unless t.isAppOf ``Prod do throwError "discriminant base is not a product"
  let ds ← Term.exprToSyntax base
  evalTactic (← `(tactic| cases ($ds)))

open Lean Meta Elab Tactic in
elab "source_pure_bind24" h:ident : tactic => withMainContext do
  let before := (← (← getFVarId h).getDecl).type
  evalTactic (← `(tactic| simp only [core.convert.FromSame.from,bind_tc_eq,lift,bind_ok,Aeneas.Std.bind_assoc] at $h:ident))
  withMainContext do
    let after := (← (← getFVarId h).getDecl).type
    if before == after then throwError "no pure bind reduction"

macro "accepted_steps24" h:ident : tactic => `(tactic|
  repeat' first
  | source_pure_bind24 $h
  | source_head $h
  | (guard_source_ok $h; solve | (have he := Result.ok_injective $h; cases he))
  | source_product24 $h
  | source_try $h
  | (guard_source_bind $h; obtain ⟨x, hx, $h⟩ := bind_ok_inv _ _ _ $h)
  | source_if $h
  | source_match $h
  | contradiction)

end AspisRefine.BorrowFix24
```

## AspisWithdrawStages24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawStages24.lean`.
```lean
import AspisWithdrawDepth24
import AspisDepositVault16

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

theorem handler_stages24
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (success : pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) data slot rent runtime =
      .ok (.Ok (),runtimeOut)) :
    ∃ inputs layout marker withdrawal created runtime1 verified,
    pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs) ∧
    pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok (layout,marker,withdrawal,created),runtime1) ∧
    pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pool (Entry18 a) inputs layout slot () = .ok (.Ok verified,()) ∧
    pair_forest.settle_terminal_withdrawal_v1 solana runtime1 (Entry18 a) (a 0) layout.token_start withdrawal =
      .ok (.Ok (),runtimeOut) ∧
    pair_forest.write_terminal_accounts_v1 (Entry18 a) layout inputs.lane verified marker.encoded_marker created =
      .ok (.Ok ()) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.process_pair_forest_terminal_v1 at success
  obtain ⟨⟨result,run,hostValue⟩,call,done⟩ := bind_ok_inv _ _ _ success
  have equal := Result.ok_injective done
  have resultEq := congrArg Prod.fst equal
  have runtimeEq := congrArg Prod.snd equal
  dsimp only at resultEq
  subst result
  rw [Subsingleton.elim run runtimeOut] at call
  cases hostValue
  unfold pair_forest.process_pair_forest_terminal_with_host_v1 at call
  simp only [at0,bind_ok,nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker] at call
  have success := call
  accepted_steps success
  all_goals
    have he := Result.ok_injective success
    try casesm* Unit
    exact ⟨_,_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,by assumption⟩

#print axioms handler_stages24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawTokenEffects24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawTokenEffects24.lean`.
```lean
import AspisWithdrawAdmission24
import AspisDepositTokenEffects16
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem token_effects24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    TokenEffects4 pool token (a 12).key [] root := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨b,v,c,w1,w2,w3,w4,tokenBody,ix,masterBytes',entryProgram,keyBytes',shape,readOnly,tokenRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan verified dispatch append source
  have invoked := invoke_at_source24 (source := source)
  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,returnedDecoded⟩ :=
    verifier_return24 a dispatch verified.authenticated fixed clones invoked
  have verifierFrame := verifier_frame24 a dispatch b v readOnly
  have domain : NonNative3 token (v (a 12).key) := by
    rw [verifierFrame]
    simpa only [shape,Execution21.pre] using nonnative
  let child := Execution21.call plan.instruction (Settlement18 a) [(a 14).key] v c true tokenBody
  have reachedChild : ReachedCall [child] 0 plan.instruction (Settlement18 a) child :=
    ⟨rfl,[(a 14).key],v,c,tokenBody,rfl⟩
  obtain ⟨op,observed,raw⟩ := tokenRows.2.2 reachedChild program (a 12).key domain
  have opEq := Option.some.inj (observed.symm.trans operation)
  subst op
  have width := transfer_width16 (a 12).key (a 13).key (a 12).key plan.amount.val (v (a 12).key) (c (a 12).key) raw
  have decodedParent := transfer_operation24 _ _ _ _ _ _ _ _ [pool] built
  rw [shape]
  simpa [TokenEffects4,Body18,entryProgram,program,VerifierInstruction18,selected,different,verifierPool,verifierToken] using
    And.intro domain (And.intro width (show ∃ op, instructionOp3 (plan.instruction,[pool]) = some op ∧
      RawEffect3 op (a 12).key (v (a 12).key) (c (a 12).key) from ⟨_,decodedParent,raw⟩))

#print axioms token_effects24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawTokenFields24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawTokenFields24.lean`.
```lean
import AspisWithdrawStages24
import AspisDepositToken16
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem checked_fields24 (token mint vaultKey destination authority : solana_pubkey.Pubkey)
    (amount : U32) (vaultAmount destinationAmount : U64) (decimals bump : U8)
    (plan : vault.LegacyWithdrawalTransferPlanV1) (fixed : Fixed10)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (success : vault.withdrawal_plan_from_checked_values_v1 mint vaultKey destination authority
      amount vaultAmount destinationAmount decimals bump = .ok (.Ok plan)) :
    plan.instruction.program_id = token ∧ plan.vault = vaultKey ∧ plan.mint = mint ∧
    plan.destination = destination ∧ plan.authority = authority ∧ plan.amount.val = amount.val ∧
    plan.authority_bump = bump ∧
    TransferChecked10 token vaultKey mint destination authority plan.amount plan.decimals = .ok plan.instruction := by
  have metaRow := fixed.2.2.1
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metaRow
  unfold vault.withdrawal_plan_from_checked_values_v1 at success
  simp only [lift,bind_ok,metaRow.1,metaRow.2,tokenId,vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT] at success
  accepted_steps success
  all_goals repeat' (source_option10 success <;> accepted_steps success)
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,?_⟩
    · simp only [core.convert.num.FromU64U32.from_val_eq]
    · apply transfer_built16 <;> assumption

theorem identity_checked24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (destination : solana_pubkey.Pubkey) (amount : U32) (hints : vault.VaultBumpHintsV1)
    (plan : vault.LegacyWithdrawalTransferPlanV1) (fixed : Fixed10)
    (unique : Function.Injective (fun i => (a i).key))
    (success : vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool (a 0).key identity
      (Token18 a) destination amount (some hints) = .ok (.Ok plan)) :
    ∃ (vaultAmount destinationAmount : U64) (decimals bump : U8),
    vault.withdrawal_plan_from_checked_values_v1 (a 11).key (a 12).key (a 13).key (a 14).key
      amount vaultAmount destinationAmount decimals bump = .ok (.Ok plan) ∧
    0 < amount.val ∧
    ∃ empty expectedAuthority,
      vault.withdrawal_vault_authority_v1 pool (a 0).key (a 14).key (a 14).owner (a 14).executable
        (a 14).is_signer (a 14).is_writable empty (some hints) = .ok (.Ok (expectedAuthority,bump)) ∧
      vault.withdrawal_vault_address_ok_v1 pool (a 0).key (a 12).key (some hints) = .ok true := by
  unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at success
  rw [exact_five21 a unique fixed.1] at success
  simp only [bind_ok,uncurry_apply_pair] at success
  simp [Array.index_usize,Array.make] at success
  accepted_steps success
  all_goals
    refine ⟨_,_,_,_,success,?_,_,_,by assumption,by assumption⟩
    have nonzero : amount ≠ 0#u32 := by assumption
    by_contra bad
    apply nonzero
    apply UScalar.eq_of_val_eq
    have : amount.val = 0 := by omega
    simpa using this

#print axioms checked_fields24
#print axioms identity_checked24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawTokenInstruction24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawTokenInstruction24.lean`.
```lean
import AspisWithdrawProjection24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem token_instruction24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    SourceProjection24 pool a data slot rent runtime runtimeOut (fun _ plan _ _ => plan.instruction.program_id = token ∧ plan.vault = (a 12).key ∧
      plan.mint = (a 11).key ∧ plan.destination = (a 13).key ∧ plan.authority = (a 14).key ∧
      TransferChecked10 token (a 12).key (a 11).key (a 13).key (a 14).key plan.amount plan.decimals = .ok plan.instruction) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  exact ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,source,publicEq,keyBytes,⟨program,vaultEq,mint,destination,authority,built⟩⟩

#print axioms token_instruction24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawValues24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawValues24.lean`.
```lean
import AspisWithdrawSource24
import AspisWithdrawAddresses24
import AspisWithdrawWire24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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

def TokenValues24 (token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (plan : vault.LegacyWithdrawalTransferPlanV1) : Prop :=
  plan.instruction.program_id = token ∧ plan.vault = (a 12).key ∧ plan.mint = (a 11).key ∧
  plan.destination = (a 13).key ∧ plan.authority = (a 14).key ∧ plan.amount.val = pub.amount.val ∧
  0 < plan.amount.val ∧
  TransferChecked10 token (a 12).key (a 11).key (a 13).key (a 14).key plan.amount plan.decimals = .ok plan.instruction ∧
  instructionOp3 (plan.instruction,[]) = some (.transfer (a 12).key (a 13).key plan.amount.val)

variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem source_values24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    ∃ inputs header marker plan verified dispatch append pub masterBytes,
      SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
      inputs.request.public = .Withdrawal pub ∧ TokenValues24 token a pub plan ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      solana_pubkey.Pubkey.create_program_address (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
      solana_pubkey.Pubkey.create_program_address (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,destination,
    source,publicEq,keyBytes,identityPlan,_⟩ := source24 h thenRow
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
  rw [amount]; exact positive

#print axioms source_values24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawVaultPda24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawVaultPda24.lean`.
```lean
import AspisWithdrawProjection24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem vault_pda24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    SourceProjection24 pool a data slot rent runtime runtimeOut (fun inputs _ _ masterBytes => solana_pubkey.Pubkey.create_program_address
      (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key)) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  exact ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,source,publicEq,keyBytes,vaultCreate⟩

#print axioms vault_pda24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawVerifierInstruction24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawVerifierInstruction24.lean`.
```lean
import AspisWithdrawCallProjection24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem verifier_instruction24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    CallProjection24 pool a data slot rent runtime runtimeOut (fun dispatch _ =>
      (VerifierInstruction18 a dispatch).program_id = dispatch.selected_verifier ∧
      (VerifierInstruction18 a dispatch).data = dispatch.request_bytes ∧
      (VerifierInstruction18 a dispatch).accounts.val =
        [⟨(a 10).key,false,false⟩,⟨(a 0).key,false,false⟩,⟨(a 1).key,false,false⟩,
         ⟨(a 2).key,false,false⟩,⟨(a 7).key,false,false⟩,⟨(a 8).key,false,false⟩,⟨(a 16).key,false,false⟩] ∧
      ∃ reported returnedBytes, account_write.invoke_for_return_data_v1 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) = .ok (.Ok (some (reported,returnedBytes)))) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,destination,
    source,publicEq,keyBytes,identityPlan,writes,invoked⟩ := source24 h thenRow
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,decoded⟩ :=
    verifier_return24 a dispatch verified.authenticated fixed clones invoked
  exact ⟨inputs,header,marker,plan,verified,dispatch,append,source,⟨rfl,rfl,rfl,reported,returnedBytes,callOk⟩⟩

#print axioms verifier_instruction24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawVerifierOutcome24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawVerifierOutcome24.lean`.
```lean
import AspisWithdrawCallProjection24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem verifier_outcome24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    CallProjection24 pool a data slot rent runtime runtimeOut (fun dispatch _ => ∃ reported returnedBytes, account_write.invoke_for_return_data_v1 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) = .ok (.Ok (some (reported,returnedBytes)))) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,destination,
    source,publicEq,keyBytes,identityPlan,writes,invoked⟩ := source24 h thenRow
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,decoded⟩ :=
    verifier_return24 a dispatch verified.authenticated fixed clones invoked
  exact ⟨inputs,header,marker,plan,verified,dispatch,append,source,⟨reported,returnedBytes,callOk⟩⟩

#print axioms verifier_outcome24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawWire24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawWire24.lean`.
```lean
import AspisWithdrawBytes24
import AspisDepositTokenEffects16
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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

theorem amount_wire24 (amount : U64) :
    littleEndian1 (core.num.U64.to_le_bytes amount).val = amount.val := by
  have bytesValue : (core.num.U64.to_le_bytes amount).val = amount.bv.toLEBytes.map (@UScalar.mk .U8) := by
    unfold core.num.U64.to_le_bytes
    exact Array.from_val _ _
  rw [bytesValue]
  have decoded := little_endian_from_bytes24 (amount.bv.toLEBytes.map (@UScalar.mk .U8))
  have mapped : (amount.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv = amount.bv.toLEBytes := by
    rw [List.map_map]
    exact List.map_id _
  have natural := congrArg (fun bytes => (BitVec.fromLEBytes bytes).toNat) mapped
  have roundtrip := congrArg BitVec.toNat (BitVec.fromLEBytes_toLEBytes (w := 64) (by decide) amount.bv)
  exact decoded.symm.trans (natural.trans (by simpa only [BitVec.toNat_cast,UScalar.val] using roundtrip))

theorem transfer_operation24 (token src mint dst authority : solana_pubkey.Pubkey)
    (amount : U64) (decimals : U8) (ix : solana_instruction.Instruction)
    (ancestors : List solana_pubkey.Pubkey)
    (built : TransferChecked10 token src mint dst authority amount decimals = .ok ix) :
    instructionOp3 (ix,ancestors) = some (.transfer src dst amount.val) := by
  unfold TransferChecked10 at built
  simp only [lift,bind_ok] at built
  have same := Result.ok_injective built
  subst ix
  have width := (core.num.U64.to_le_bytes amount).length_eq
  simp [instructionOp3,decodedFlow1,metaKey1,alloc.vec.Vec.val,Array.to_slice,Array.make_val,
    Slice.from_val,List.length_append,width,List.take_left',amount_wire24]

#print axioms amount_wire24
#print axioms transfer_operation24
end AspisRefine.BorrowFix24
end
```

## AspisWithdrawWriteBounds24.lean
Source: `docs/research/future-version/lean/refine/AspisWithdrawWriteBounds24.lean`.
```lean
import AspisWithdrawSource24
import AspisDepositSourceBounds17
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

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

def NumericBounds24 (len start stop : Usize) (bytes : Slice U8) : Prop :=
  start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧ stop.val ≤ len.val

def FourWrites24 (a : Fin 17 → solana_account_info.AccountInfo)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1) : Prop :=
  account_write.write_account_data_v1 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) = .ok (.Ok ())

open Lean Meta Elab Tactic in
elab "source_fact24" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOf ``Eq do throwError "not equality"
  let head := target.getAppArgs[1]!.getAppFn
  for decl in ← getLCtx do
    if decl.type.isAppOf ``Eq && decl.type.getAppArgs[1]!.getAppFn == head then
      let fits ← withoutModifyingState <| withReducible <| isDefEq target decl.type
      if fits then
        unless ← withReducible (isDefEq target decl.type) do throwError "changed unification"
        (← getMainGoal).assign decl.toExpr
        replaceMainGoal []
        return
  throwError "no matching source fact"

theorem source_write_bounds24 (a : Fin 17 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1)
    (appended : history.root_page_append_one_v1 header verified.authenticated.value.verified_afterstate.next_root = .ok append)
    (success : pair_forest.write_terminal_accounts_v1 (Entry18 a) (Layout18 header) inputs.lane verified marker.encoded_marker none = .ok (.Ok ())) :
    ∃ laneLen pageLen markerLen,
      pair_forest.account_data_len_v1 (a 2) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 3) = .ok (.Ok pageLen) ∧
      pair_forest.account_data_len_v1 (a 4) = .ok (.Ok markerLen) ∧
      NumericBounds24 laneLen 0#usize 768#usize (Array.to_slice verified.next_lane_image) ∧
      NumericBounds24 pageLen append.root_start append.root_end (Array.to_slice append.root_bytes) ∧
      NumericBounds24 pageLen append.filled_start append.filled_end (Array.to_slice append.filled_bytes) ∧
      NumericBounds24 markerLen 0#usize 208#usize (Array.to_slice marker.encoded_marker) ∧
      FourWrites24 a verified marker append := by
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  have at3 : Slice.index_usize (Entry18 a) 3#usize = .ok (a 3) := by simp [Entry18,Slice.index_usize]
  have at4 : Slice.index_usize (Entry18 a) 4#usize = .ok (a 4) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.write_terminal_accounts_v1 pair_forest.terminal_page_write_v1 at success
  simp only [Layout18,at2,at3,at4,appended,bind_ok,lift,uncurry_apply_pair,
    pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value,
    pair_forest.created_or_account_data_len_v1,AspisRefine.BorrowFix12.lane_size12,
    aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES] at success
  unfold pair_forest.write_root_page_v1 at success
  accepted_steps24 success
  all_goals
    try casesm* Unit
    have observations : ∃ laneLen pageLen markerLen,
      pair_forest.account_data_len_v1 (a 2) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 3) = .ok (.Ok pageLen) ∧
      pair_forest.account_data_len_v1 (a 4) = .ok (.Ok markerLen) ∧
      pair_forest.write_range_fits_v1 laneLen 0#usize 768#usize (Slice.len (Array.to_slice verified.next_lane_image)) = .ok true ∧
      pair_forest.write_range_fits_v1 markerLen 0#usize 208#usize (Slice.len (Array.to_slice marker.encoded_marker)) = .ok true ∧
      pair_forest.root_page_write_fits_v1 (.AppendOne append) pageLen = .ok true :=
      ⟨_,_,_,by source_fact24,by source_fact24,by source_fact24,by source_fact24,by source_fact24,by source_fact24⟩
    obtain ⟨laneLen,pageLen,markerLen,laneRead,pageRead,markerRead,laneFits,markerFits,rootFits⟩ := observations
    unfold pair_forest.root_page_write_fits_v1 at rootFits
    simp only [lift,bind_ok] at rootFits
    accepted_steps24 rootFits
    all_goals
      refine ⟨laneLen,pageLen,markerLen,laneRead,pageRead,markerRead,
        AspisRefine.BorrowFix17.range_fits17 _ _ _ _ laneFits,
        AspisRefine.BorrowFix17.range_fits17 _ _ _ _ (by source_fact24),
        AspisRefine.BorrowFix17.range_fits17 _ _ _ _ (by source_fact24),
        AspisRefine.BorrowFix17.range_fits17 _ _ _ _ markerFits,?_⟩
      exact ⟨by source_fact24,by source_fact24,by source_fact24,by source_fact24⟩

theorem entry_length24 (a : Fin 17 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (root : Execution21) (j : Fin 17) (len : Usize)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : AspisContracts.EntryData cells (Entry18 a) root)
    (read : pair_forest.account_data_len_v1 (a j) = .ok (.Ok len)) :
    len.val = (root.pre (a j).key).copied_data.deref.val.length := by
  unfold pair_forest.account_data_len_v1 at read
  accepted_steps24 read
  all_goals
    have same := carried (a j) _ _ _ (by source_fact24) (by source_fact24)
    have physical := entry (Usize.ofNat j.val (by have := j.isLt; scalar_tac)) (a j)
      (by fin_cases j <;> simp [Entry18,Slice.index_usize])
    have equal := core.result.Result.Ok.inj (Result.ok_injective read)
    subst len
    rw [Slice.len_val,same,physical]

#print axioms source_write_bounds24
#print axioms entry_length24
end AspisRefine.BorrowFix24
end
```

## CoreOptionResultCombinators_poolThenSomeUsize24.lean
Source: `docs/research/future-version/lean/refine/contracts/CoreOptionResultCombinators_poolThenSomeUsize24.lean`.
```lean
import AspisX2.Funs

/-! Candidate std instance of CoreOptionResultCombinators (HM-C): the Usize
instance of bool::then_some. This is a value equation with no account or
execution, and precondition none. The pinned nightly-2026-09-17 core source,
library/core/src/bool.rs:36-37, returns Some(t) on true and None on false.
Its SHA256 is 271348257cd1d54b53d0d675ecf165583604f735627e240ac8ba1c9fb2e18118.
Adoption of this additional universal return equation is left to review. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24 : Prop :=
  ∀ (b : Bool) (value : Usize),
    core.bool.Bool.then_some b value = .ok (if b then some value else none)

end AspisX2
```
