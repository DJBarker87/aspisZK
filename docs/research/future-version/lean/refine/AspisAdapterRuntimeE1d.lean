import AspisAdapterE1d
import AspisAdapterSnapshot
import AspisAdapterPoolIdentity
import contracts.S2TrustedSdkBorrow_entryDomain

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_forest_terminal

abbrev Owned := r1_pool_adapter.owned.OwnedAccount

def ownedSeven (a b c d e f g : Owned) : Slice Owned :=
  Array.to_slice (Array.make 7#usize [a,b,c,d,e,f,g])

theorem owned_seven_index_one (a b c d e f g : Owned) :
    Slice.index_usize (ownedSeven a b c d e f g) 1#usize = .ok b := by
  simp [ownedSeven, Slice.index_usize, Array.to_slice, Array.make]

theorem owned_seven_lift_index_one (a b c d e f g : Owned) (s : Slice Owned)
    (h : lift (Array.to_slice (Array.make 7#usize [a,b,c,d,e,f,g])) = .ok s) :
    Slice.index_usize s 1#usize = .ok b := by
  have he : ownedSeven a b c d e f g = s := Result.ok_injective h
  rw [← he]
  exact owned_seven_index_one a b c d e f g

theorem runtime_buffer_no_wrap :
    Usize.wrapping_add 688#usize 55815#usize = 56503#usize :=
  Parser.usize_wrapping_add_eq _ _ _ (by decide)

/-- Source-only extraction of the runtime wrapper's master snapshot and owned call. -/
theorem stage2_runtime_source (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2 program accounts data = .ok (.Ok bytes)) :
    ∃ owned rawMaster ownedMaster current,
      r1_pool_adapter.owned.stage2_owned program owned data current = .ok (.Ok bytes) ∧
      Slice.index_usize accounts 1#usize = .ok rawMaster ∧
      r1_pool_adapter.owned.snapshot rawMaster POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
        POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES = .ok ownedMaster ∧
      Slice.index_usize owned 1#usize = .ok ownedMaster := by
  unfold r1_pool_adapter.owned.stage2 at h
  rw [afterstate_bytes, proof_bytes] at h
  simp only [bind_ok] at h
  rw [runtime_buffer_no_wrap] at h
  accepted_steps h
  all_goals
    exact ⟨_,_,_,_,h,(by assumption),(by assumption),
      owned_seven_lift_index_one _ _ _ _ _ _ _ _ (by assumption)⟩

/-- Runtime e1d, on the named S2-ENTRY domain. The pool identity is decoded from
the SDK master-account data, and the checked public deployment is that identity's. -/
theorem stage2_e1d
    (cellBytes : alloc.rc.Rc (core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (eqContract : AspisContracts.SdkTypeModels.pubkeyEq)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (entry : ∀ i a, Slice.index_usize accounts i = .ok a → AspisContracts.S2TrustedSdkBorrow.S2Entry.domain a)
    (data : Slice U8) (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2 program accounts data = .ok (.Ok bytes)) :
    ∃ owned current v pub proofSlice rawMaster master poolId,
      r1_pool_adapter.owned.stage2_owned program owned data current = .ok (.Ok bytes) ∧
      r1_pool_adapter.owned.validate_asq8 program owned data current = .ok (.Ok v) ∧
      PoolV1PairForestTerminalStatementV1.semantic_public v.statement = .ok pub ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice () = .ok (.Ok ()) ∧
      Slice.index_usize accounts 1#usize = .ok rawMaster ∧
      decode_pool_v1_pair_forest_master_v1 (cellBytes rawMaster.data) = .ok (.Ok master) ∧
      solana_pubkey.Pubkey.to_bytes rawMaster.key = .ok (semanticPayout pub).pool ∧
      master.identity.pool = (semanticPayout pub).pool ∧
      (semanticPayout pub).deployment = master.identity.deployment_domain ∧
      r1_pool_adapter.pool_program_id = .ok poolId ∧
      solana_pubkey.Pubkey.to_bytes rawMaster.owner = .ok poolId := by
  obtain ⟨owned,rawMaster,ownedMaster,current,ho,hi,hs,hio⟩ := stage2_runtime_source program accounts data bytes h
  obtain ⟨v,pub,proofData,proofSlice,ma,mb,master,hv,hpub,hverify,_,hma,hmd,hm,hkey,hpool,hdep⟩ :=
    stage2_owned_e1d program owned data current bytes ho
  have he : ma = ownedMaster := ok_outputs_eq _ _ _ hma hio
  subst ma
  have hb := snapshot_data AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes refBytes borrow deref rawMaster
    (entry 1#usize rawMaster hi) _ _ ownedMaster mb hs hmd
  have hk := (snapshot_metadata rawMaster _ _ ownedMaster hs).1
  obtain ⟨ma,pool,poolId,hmai,hro,hpid,hpoolBytes⟩ :=
    owned_pool_account_authentication program owned data current bytes ho
  have hema : ma = ownedMaster := ok_outputs_eq _ _ _ hmai hio
  subst ma
  have howner := (readonly_account_owner eqContract ownedMaster pool hro).1
  have hmetaOwner := (snapshot_metadata rawMaster _ _ ownedMaster hs).2.1
  have hrawOwner : rawMaster.owner = pool := hmetaOwner.symm.trans howner
  exact ⟨owned,current,v,pub,proofSlice,rawMaster,master,poolId,ho,hv,hpub,hverify,hi,
    hb ▸ hm, hk ▸ hkey,hpool,hdep,hpid,by simpa only [hrawOwner] using hpoolBytes⟩

#print axioms owned_seven_index_one
#print axioms owned_seven_lift_index_one
#print axioms stage2_runtime_source
#print axioms stage2_e1d
end AspisRefine.Adapter
