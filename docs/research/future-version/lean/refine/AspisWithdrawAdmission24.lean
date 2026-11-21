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
