import AspisAdapterRuntimeE1d
import contracts.S2TrustedSdkBorrow_entryDomain

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_forest_terminal

/-- Runtime e1d, on the named S2-ENTRY domain. The pool identity is decoded from
the SDK master-account data, and the checked public deployment is that identity's. -/
theorem stage2_e1d_s2entry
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
  exact stage2_e1d AspisContracts.S2TrustedSdkBorrow.S2Entry.domain
    cellBytes refBytes borrow deref eqContract program accounts entry data bytes h

#print axioms stage2_e1d_s2entry
end AspisRefine.Adapter
