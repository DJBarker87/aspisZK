import AspisPaymentTransport
import AspisPoolPaymentBridge

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std
open AspisRefine.Stage2
open Join
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open OraclePortStoredExperimentC4
open AspisFuture.StageD

open AspisRefine.Semantic


variable (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
variable
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)

include D X ContractNe ContractMap ContractAny
  ContractUnwrap ContractReserve ContractClone

open AspisRefine.Pool AspisX2
open aspis_statement.pool_v1.pair_forest_terminal

/-- Conditional payment join for the PIN SOURCE. The frozen deployed devnet
Pool ELF 0553a8bd... (3d700effcabe) is not the pin Pool ELF ef97f4f2....
The RuntimeCpi/ReturnData instance still requires selected-program identity,
CPI entry-cell reconstruction and form-5/form-6 attribution; see Round 16. -/
theorem payment_join {R : Type}
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (host hostOut : pair_forest.SolanaPairForestTerminalHostV1)
    (H : Bytes → State) (digest : AspisContracts.RuntimeSha256Value.digest H)
    (h : pair_forest.process_pair_forest_terminal_with_host_v1 inst
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program accounts data slot rent runtime host = .ok (.Ok (),runtimeOut,hostOut)) :
    ∃ inputs layout marker plan created runtime1 runtime2 verified master image
      b selected metas infos sent returned common statement,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      payoutEncode inputs.request (requestPayout inputs.request) = some b ∧
      payoutDecode b = some (requestPayout inputs.request) ∧
      sent.slice.val = b.val ∧
      (((ConcreteVerifierAccepts dc lc) {program_id := selected,accounts := metas,data := sent}
        infos (some (selected,returned)) ∧
        ∃ owned current, ∃ (bytes : Array U8 792#usize),
          paymentOwnedEntry (accountsToVerifier dc lc infos) = .ok (owned,current) ∧
          AspisX1.r1_pool_adapter.owned.stage2_owned selected owned sent.slice current = .ok (.Ok bytes) ∧
          ∃ input, AspisRefine.Stage2.RustAccepts ⟨selected,owned,sent.slice,current⟩ H input ∧
            (Transport.ModelAccepts D H input ∨ AspisRefine.Stage2.Bad D X ⟨selected,owned,sent.slice,current⟩ H input)) ∧
        (∃ owned slot, ∃ (bytes : Array U8 792#usize) (resultData : alloc.vec.Vec U8),
    ∃ request validated pub proofData proofSlice,
      paymentOwnedEntry (accountsToVerifier dc lc infos) = .ok (owned,slot) ∧
      AspisX1.r1_pool_adapter.owned.stage2_owned selected owned sent.slice slot = .ok (.Ok bytes) ∧
      (some (selected,returned) : AspisX2.InvocationReturnData) = some (selected,resultData) ∧ resultData.slice.val = bytes.val ∧
      AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 sent.slice = .ok (.Ok request) ∧
      AspisX1.r1_pool_adapter.owned.validate_asq8 selected owned sent.slice slot = .ok (.Ok validated) ∧
      AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public validated.statement = .ok pub ∧
      AspisRefine.Adapter.semanticPayout pub = AspisRefine.Adapter.requestStatement request ∧
      Aeneas.Std.core.slice.index.Slice.index (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice U8)
        proofData {start := 688#usize, «end» := 56503#usize} = .ok proofSlice ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice () = .ok (.Ok ()) ∧
      AspisX1.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 (AspisRefine.Adapter.statementResult validated.statement) = .ok (.Ok bytes) ∧
      AspisX1.set_return_data_v1 (Array.to_slice bytes) = .ok () ∧ bytes.val.length = 792)) ∧
      terminalStatement common inputs.request.public = .ok statement ∧
      pair_forest.plan_terminal_withdrawal_v1 program accounts master inputs.master inputs.request
        layout.token_start inputs.hints = .ok (.Ok plan) ∧
      pair_forest.settle_terminal_withdrawal_v1 inst runtime1 accounts master layout.token_start plan =
        .ok (.Ok (),runtime2) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker marker = .ok image ∧
      pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified image created = .ok (.Ok ()) ∧
      (∀ p, plan = some p → ∃ pub,
        statement = .Withdrawal common pub ∧
        solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok p.destination ∧
        p.amount.val = pub.amount.val ∧
        ∃ (tokens : Slice solana_account_info.AccountInfo)
          (vs ds : Slice U8 × vault.LegacyTokenAccountV1),
          vault.parse_legacy_token_account_v1 vs.1 = .ok (.Ok vs.2) ∧
          vault.parse_legacy_token_account_v1 ds.1 = .ok (.Ok ds.2) ∧
          vs.2.amount.val + pub.amount.val = p.vault_before.val ∧
          ds.2.amount.val = p.destination_before.val + pub.amount.val ∧
          vault.validate_exact_withdrawal_delta_v1 tokens p vs.1 ds.1 = .ok (.Ok ())) := by
  obtain ⟨inputs,layout,marker,plan,created,runtime1,runtime2,verified,master,image,
      b,selected,metas,infos,sent,returned,common,statement,
      hload,he,hd,hbytes,haccept,hstatement,hplan,hsettle,himage,hwrite,hpayment⟩ :=
    terminal_settlement_bridge (ConcreteVerifierAccepts dc lc) response boundary eqContract neContract
      inst program accounts data slot rent runtime runtimeOut host hostOut h
  refine ⟨inputs,layout,marker,plan,created,runtime1,runtime2,verified,master,image,
    b,selected,metas,infos,sent,returned,common,statement,
    hload,he,hd,hbytes,⟨⟨haccept,?_⟩,concrete_result dc lc _ infos _ haccept⟩,hstatement,hplan,hsettle,himage,hwrite,hpayment⟩
  exact concrete_acceptance_transport D X ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve ContractClone dc lc _ infos _ H digest haccept

set_option pp.fullNames true
set_option pp.universes true
set_option pp.deepTerms true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
#check @payment_join
#print axioms payment_join
end AspisRefine.Payment
end
