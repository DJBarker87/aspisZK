import AspisFeeL1Bounds30
import AspisWithdrawCpiFrame24
import AspisWithdrawAdmission24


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

theorem write_accounts_unpassed19 (token : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (dst : Fin 19) (hdst : 5 ≤ dst.val)
    (plan : vault.LegacyWithdrawalTransferPlanV1)
    (unique : Function.Injective (fun i => (a i).key))
    (built : TransferChecked10 token (a 12).key (a 11).key (a dst).key (a 14).key plan.amount plan.decimals = .ok plan.instruction)
    (j : Fin 19) (range : 2 ≤ j.val ∧ j.val ≤ 4) :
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

def WritePhysicalAdmission19 (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (data : Slice U8) (slot : U64)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) (root : Execution21) : Prop :=
  ∀ inputs header marker plan fplan verified dispatch append,
  SourceSites19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append →
  ∀ b v c d w1 w2 w3 w4 tokenBody feeBody ix,
  root = .call ix (Entry19 a) [] b w4 true
    (Body19 (VerifierInstruction18 (V19 a) dispatch) plan.instruction fplan.instruction a [(a 14).key]
      b v c d w1 w2 w3 w4 tokenBody feeBody) →
  WriteBounds16 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) d ∧
  WriteBounds16 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 ∧
  WriteBounds16 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 ∧
  WriteBounds16 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) w3

variable {pool token : solana_pubkey.Pubkey} {a : Fin 19 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem write_physical_admission19
    (h : FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    WritePhysicalAdmission19 pool a data slot rent runtime runtimeOut root := by
  obtain ⟨inputs',header',marker',plan',fplan',verified',dispatch',append',pub',masterBytes',raw',fee',payout',source',publicEq',values',_,feeValues',_⟩ := source_values19 h thenRow
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  intro inputs header marker plan fplan verified dispatch append source b v c d w1 w2 w3 w4 tokenBody feeBody ix shape
  have coherent := source_plan_unique19 (left := source') (right := source)
  obtain ⟨inputsEq,planEq,feeEq⟩ := coherent
  subst inputs'
  subst plan'
  subst fplan'
  rcases values' with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases feeValues' with ⟨_,fprogram,fvaultEq,fmint,fdestination,fauthority,famount,fpositive,fbuilt,foperation⟩
  have writes := writes_at_source19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append source handler
  obtain ⟨laneLen,pageLen,markerLen,laneRead,pageRead,markerRead,laneBounds,rootBounds,filledBounds,markerBounds,writeCalls⟩ :=
    source_write_bounds19 a inputs header verified marker append source.2.2.2.2.2.2.2 writes
  have laneLength := entry_length19 a cells root 2 laneLen carried entryData laneRead
  have pageLength := entry_length19 a cells root 3 pageLen carried entryData pageRead
  have markerLength := entry_length19 a cells root 4 markerLen carried entryData markerRead
  rw [shape] at laneLength pageLength markerLength
  change laneLen.val = (b (a 2).key).copied_data.deref.val.length at laneLength
  change pageLen.val = (b (a 3).key).copied_data.deref.val.length at pageLength
  change markerLen.val = (b (a 4).key).copied_data.deref.val.length at markerLength
  obtain ⟨b',v',c',d',w1',w2',w3',w4',tokenBody',feeBody',ix',masterBytes',entryProgram,keyBytes,shape',readOnly,tokenRows,feeRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan fplan verified dispatch append source
  have shapes := shape'.symm.trans shape
  simp only [Body19,Execution21.call.injEq,Execution21.seq.injEq,Execution21.atom.injEq] at shapes
  have states : b' = b ∧ v' = v ∧ c' = c ∧ d' = d ∧ w1' = w1 ∧ w2' = w2 ∧ w3' = w3 := by aesop
  obtain ⟨hb,hv,hc,hd,hw1,hw2,hw3⟩ := states
  rw [hb,hv] at readOnly
  rw [hv,hc] at tokenRows
  rw [hc,hd] at feeRows
  rw [hd,hw1] at wl
  rw [hw1,hw2] at wr
  rw [hw2,hw3] at wf
  have verifierFrame := verifier_frame24 (V19 a) dispatch b v readOnly
  have tokenFrame := tokenRows.1 ⟨rfl,[(a 14).key],v,c,tokenBody',rfl⟩
  have feeFrame := feeRows.1 ⟨rfl,[(a 14).key],c,d,feeBody',rfl⟩
  have laneFrame := tokenFrame (a 2).key (write_accounts_unpassed19 token a 13 (by decide) plan unique built 2 (by decide))
  have pageFrame := tokenFrame (a 3).key (write_accounts_unpassed19 token a 13 (by decide) plan unique built 3 (by decide))
  have markerFrame := tokenFrame (a 4).key (write_accounts_unpassed19 token a 13 (by decide) plan unique built 4 (by decide))
  have laneFrame2 := feeFrame (a 2).key (write_accounts_unpassed19 token a 16 (by decide) fplan unique fbuilt 2 (by decide))
  have pageFrame2 := feeFrame (a 3).key (write_accounts_unpassed19 token a 16 (by decide) fplan unique fbuilt 3 (by decide))
  have markerFrame2 := feeFrame (a 4).key (write_accounts_unpassed19 token a 16 (by decide) fplan unique fbuilt 4 (by decide))
  simp only [Execution21.pre,Execution21.post,ite_true] at laneFrame pageFrame markerFrame laneFrame2 pageFrame2 markerFrame2
  have pageDifferent : (a 3).key ≠ (a 2).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have markerLaneDifferent : (a 4).key ≠ (a 2).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have markerPageDifferent : (a 4).key ≠ (a 3).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have lanePhysical : WriteBounds16 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) d := by
    refine ⟨laneBounds.1,laneBounds.2.1,?_⟩
    rw [laneFrame2,laneFrame,verifierFrame,←laneLength]
    exact laneBounds.2.2
  have laneRow := wl lanePhysical.1 lanePhysical.2.1 lanePhysical.2.2 writeCalls.1
  have rootPhysical : WriteBounds16 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 := by
    refine ⟨rootBounds.1,rootBounds.2.1,?_⟩
    rw [laneRow.2.2.2 (a 3).key pageDifferent,pageFrame2,pageFrame,verifierFrame,←pageLength]
    exact rootBounds.2.2
  have rootRow := wr rootPhysical.1 rootPhysical.2.1 rootPhysical.2.2 writeCalls.2.1
  have rootLength := AspisRefine.BorrowFix17.write_preserves_length17 _ _ _ _ _ _ rootPhysical wr writeCalls.2.1
  have filledPhysical : WriteBounds16 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 := by
    refine ⟨filledBounds.1,filledBounds.2.1,?_⟩
    rw [rootLength,laneRow.2.2.2 (a 3).key pageDifferent,pageFrame2,pageFrame,verifierFrame,←pageLength]
    exact filledBounds.2.2
  have filledRow := wf filledPhysical.1 filledPhysical.2.1 filledPhysical.2.2 writeCalls.2.2.1
  have markerPhysical : WriteBounds16 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) w3 := by
    refine ⟨markerBounds.1,markerBounds.2.1,?_⟩
    rw [filledRow.2.2.2 (a 4).key markerPageDifferent,rootRow.2.2.2 (a 4).key markerPageDifferent,
      laneRow.2.2.2 (a 4).key markerLaneDifferent,markerFrame2,markerFrame,verifierFrame,←markerLength]
    exact markerBounds.2.2
  exact ⟨lanePhysical,rootPhysical,filledPhysical,markerPhysical⟩

#print axioms write_physical_admission19

end AspisRefine.FeeL1
end
