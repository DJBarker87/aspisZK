import AspisPaymentConcrete

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisX1 AspisRefine.Adapter
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_forest_terminal

/-- Form-5 consequence on the exact snapshot, decoded request and returned
bytes of the concrete graph. Runtime attribution is retained as graph data. -/
theorem concrete_result (dc : DataCells) (lc : LamportCells)
    (instruction : AspisX2.solana_instruction.Instruction)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo) (returned : AspisX2.InvocationReturnData)
    (accepted : ConcreteVerifierAccepts dc lc instruction accounts returned) :
    ∃ owned slot, ∃ (bytes : Array U8 792#usize) (resultData : alloc.vec.Vec U8),
    ∃ request validated pub proofData proofSlice,
      paymentOwnedEntry (accountsToVerifier dc lc accounts) = .ok (owned,slot) ∧
      r1_pool_adapter.owned.stage2_owned instruction.program_id owned instruction.data.slice slot = .ok (.Ok bytes) ∧
      returned = some (instruction.program_id,resultData) ∧ resultData.slice.val = bytes.val ∧
      decode_pool_v1_pair_forest_terminal_request_v1 instruction.data.slice = .ok (.Ok request) ∧
      r1_pool_adapter.owned.validate_asq8 instruction.program_id owned instruction.data.slice slot = .ok (.Ok validated) ∧
      PoolV1PairForestTerminalStatementV1.semantic_public validated.statement = .ok pub ∧
      semanticPayout pub = requestStatement request ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        proofData {start := 688#usize, «end» := 56503#usize} = .ok proofSlice ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice () = .ok (.Ok ()) ∧
      encode_pool_v1_pair_forest_terminal_result_v1 (statementResult validated.statement) = .ok (.Ok bytes) ∧
      set_return_data_v1 (Array.to_slice bytes) = .ok () ∧ bytes.val.length = 792 := by
  obtain ⟨owned,slot,bytes,resultData,hs,ho,hp,h,hr,hb⟩ := accepted
  obtain ⟨request,validated,pub,proofData,proofSlice,hd,hv,hpub,hpayout,hsl,hverify,he⟩ :=
    stage2_e1 _ _ _ _ bytes ho
  obtain ⟨o,s,r,v,p,pd,ps,ho',hd',hv',hpub',hpayout',hsl',hverify',he',hset,hlen⟩ :=
    returned_statement_result _ _ _ bytes hp h
  exact ⟨owned,slot,bytes,resultData,request,validated,pub,proofData,proofSlice,
    hs,ho,hr,hb,hd,hv,hpub,hpayout,hsl,hverify,he,hset,hlen⟩

/-- S2-ENTRY remains the named deployed-entry precondition; O-BORROW is separate. -/
theorem concrete_s2entry
    (cellBytes : alloc.rc.Rc (core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (eqContract : AspisContracts.SdkTypeModels.pubkeyEq)
    (dc : DataCells) (lc : LamportCells)
    (instruction : AspisX2.solana_instruction.Instruction)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (returned : AspisX2.InvocationReturnData)
    (entry : ∀ i a, Slice.index_usize (accountsToVerifier dc lc accounts) i = .ok a → AspisContracts.S2TrustedSdkBorrow.S2Entry.domain a)
    (accepted : ConcreteVerifierAccepts dc lc instruction accounts returned) :
    ∃ (bytes : Array U8 792#usize), ∃ owned current v pub proofSlice rawMaster master poolId,
      r1_pool_adapter.owned.stage2_owned instruction.program_id owned instruction.data.slice current = .ok (.Ok bytes) ∧
      r1_pool_adapter.owned.validate_asq8 instruction.program_id owned instruction.data.slice current = .ok (.Ok v) ∧
      PoolV1PairForestTerminalStatementV1.semantic_public v.statement = .ok pub ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice () = .ok (.Ok ()) ∧
      Slice.index_usize (accountsToVerifier dc lc accounts) 1#usize = .ok rawMaster ∧
      decode_pool_v1_pair_forest_master_v1 (cellBytes rawMaster.data) = .ok (.Ok master) ∧
      solana_pubkey.Pubkey.to_bytes rawMaster.key = .ok (semanticPayout pub).pool ∧
      master.identity.pool = (semanticPayout pub).pool ∧
      (semanticPayout pub).deployment = master.identity.deployment_domain ∧
      r1_pool_adapter.pool_program_id = .ok poolId ∧
      solana_pubkey.Pubkey.to_bytes rawMaster.owner = .ok poolId := by
  obtain ⟨bytes,h⟩ := concrete_stage2 dc lc instruction accounts returned accepted
  exact ⟨bytes, stage2_e1d_s2entry cellBytes refBytes borrow deref eqContract instruction.program_id
    (accountsToVerifier dc lc accounts) entry instruction.data.slice bytes h⟩

set_option pp.fullNames true
set_option pp.universes true
set_option pp.deepTerms true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
#check @concrete_s2entry
#print axioms concrete_s2entry
#check @concrete_result
#print axioms concrete_result
end AspisRefine.Payment
