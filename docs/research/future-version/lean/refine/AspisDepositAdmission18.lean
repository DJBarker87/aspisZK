import AspisDepositSourceBounds17
import AspisDepositCpiFrame18
import AspisDepositTransferChecked16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18m
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix17
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- In-range overwrite with exactly matching payload preserves data length. -/
theorem write_preserves_length17m (info : solana_account_info.AccountInfo)
    (start stop : Usize) (bytes : Slice U8) (b c : PhysicalAccountState)
    (bounds : WriteBounds16 info start stop bytes b)
    (row : WriteAt10 info start stop bytes b c)
    (success : account_write.write_account_data_v1 info start stop bytes = .ok (.Ok ())) :
    (c info.key).copied_data.deref.val.length = (b info.key).copied_data.deref.val.length := by
  have data := (row bounds.1 bounds.2.1 bounds.2.2 success).2.2.1
  rw [data]
  simp only [List.length_append,List.length_take,List.length_drop]
  obtain ⟨ordered,sized,fits⟩ := bounds
  omega

variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

/-- The physical write guards follow from the emitted checks and adopted
unpassed-account frame at the one settlement occurrence. -/
theorem write_physical_admission17m
    (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n)
    (frame : TokenFrame17m root) : WritePhysicalAdmission16 pool a data root := by
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  intro inputs header plan append source b c w1 w2 w3 body signers ix shape
  have writes := existing_writes16 pool a data rent runtime runtimeOut inputs header plan
    source.1 source.2.1 source.2.2.1 handler
  obtain ⟨laneLen,pageLen,laneRead,pageRead,lo,ls,lf,ro,rs,rf,fo,fs,ff⟩ :=
    source_write_bounds17 a inputs header append source.2.2.2 writes
  have laneLength := entry_length17 a cells root 1 (1#usize) laneLen carried entryData
    (by simp [EntrySlice10,Slice.index_usize]) laneRead
  have pageLength := entry_length17 a cells root 2 (2#usize) pageLen carried entryData
    (by simp [EntrySlice10,Slice.index_usize]) pageRead
  rw [shape] at frame laneLength pageLength
  change laneLen.val = (b (a 1).key).copied_data.deref.val.length at laneLength
  change pageLen.val = (b (a 2).key).copied_data.deref.val.length at pageLength
  have unchanged := token_frame_at17m _ _ a signers b c w1 w2 w3 body frame
  obtain ⟨i0,h0,p0,x0,source0,built0⟩ := transferChecked16
    (show Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n from
      ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
       entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
       accepted,topOne,allSuccess,handler⟩)
  obtain ⟨_,_,planEq,_⟩ := source_sites_unique10 pool a data i0 inputs h0 header p0 plan x0 append source0 source
  rw [planEq] at built0
  obtain ⟨laneUnpassed,pageUnpassed⟩ := lane_page_unpassed17m token a unique _ _ _ built0
  have laneFrame := unchanged (a 1).key laneUnpassed
  have pageFrame := unchanged (a 2).key pageUnpassed
  obtain ⟨b',c',w1',w2',w3',body',signers',ix',entryProgram,shape',rows,wl,wr,wf⟩ :=
    sites inputs header plan append source
  have shapes := shape'.symm.trans shape
  simp only [Body10,Execution21.call.injEq,Execution21.seq.injEq,Execution21.atom.injEq] at shapes
  have states : b' = b ∧ c' = c ∧ w1' = w1 ∧ w2' = w2 := by aesop
  obtain ⟨hb,hc,hw1,hw2⟩ := states
  rw [hc,hw1] at wl
  rw [hw1,hw2] at wr
  have laneBounds : WriteBounds16 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c := by
    refine ⟨lo,ls,?_⟩
    rw [laneFrame,← laneLength]
    exact lf
  obtain ⟨laneWrite,rootWrite,filledWrite⟩ := write_successes16 a inputs header append source.2.2.2 writes
  have pageDifferent : (a 2).key ≠ (a 1).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have firstFrame := (wl laneBounds.1 laneBounds.2.1 laneBounds.2.2 laneWrite).2.2.2 (a 2).key pageDifferent
  have rootBounds : WriteBounds16 (a 2) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 := by
    refine ⟨ro,rs,?_⟩
    rw [firstFrame,pageFrame,← pageLength]
    exact rf
  have rootLength := write_preserves_length17m _ _ _ _ _ _ rootBounds wr rootWrite
  have filledBounds : WriteBounds16 (a 2) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 := by
    refine ⟨fo,fs,?_⟩
    rw [rootLength,firstFrame,pageFrame,← pageLength]
    exact ff
  exact ⟨laneBounds,rootBounds,filledBounds⟩

#print axioms write_preserves_length17m
#print axioms write_physical_admission17m
end AspisRefine.BorrowFix18m
end
