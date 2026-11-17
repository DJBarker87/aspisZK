import AspisPublishedNullifier
import AspisCampaignAcceptedReplay
import AspisCampaignNullifier

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PublishedNullifier
open Aeneas Aeneas.Std AspisX1 AspisR1 AspisRefine AspisCampaign
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open aspis_statement.pool_v1.pair_forest_terminal

/-- The STATE interface, with the campaign's accepted replay on these SAME
native arguments and SAME model public. The equality of nullifiers needs no
collision assumption; only the reused accepted-verifier replay does. Form 5
here denotes the source setter call, not a law of the runtime return cell. -/
theorem returned_nullifier_accepted_replay
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (hp : r1_pool_adapter.process program accounts data = .ok (.Ok (some bytes)))
    (h : process_r1_cost_probe_instruction program accounts data = .ok (.Ok ())) :
    ∃ (statement : PoolV1PairForestTerminalStatementV1) (pub : Semantic.EmittedPublic)
      (proof : Slice U8) (mpub : Semantic.ModelPublic)
      (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact),
      PoolV1PairForestTerminalStatementV1.semantic_public statement = .ok pub ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proof () = .ok (.Ok ()) ∧
      encode_pool_v1_pair_forest_terminal_result_v1 (Adapter.statementResult statement) = .ok (.Ok bytes) ∧
      set_return_data_v1 (Array.to_slice bytes) = .ok () ∧
      Semantic.absPublic pub = .ok (some mpub) ∧
      SemanticPublicWire.parsePublic mpub.pubBytes = some decoded ∧
      (bytes.val.drop 72).take 32 = (Pool.digestEncoderBytes (Adapter.statementResult statement).nullifier).val ∧
      Semantic.absDigest (Adapter.statementResult statement).nullifier = decoded.nullifier ∧
      (∀ input, Stage2.InputImage pub proof input →
        input.statement = mpub ∧ SemanticPublicWire.parsePublic input.statement.pubBytes = some decoded) ∧
      (∀ (D : LiteralByteProtocol.Decoder) (item : Submission)
        (coin : GSConcreteByteDecoderBank.RawCoins) (w : SpendRelation.Wspend),
        Nullifier.Extracted D item coin decoded w →
        Semantic.absDigest (Adapter.statementResult statement).nullifier = R0P.nullifierHash w.sk w.salt) ∧
      (∀ (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
        (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
        (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
        (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
        (D : LiteralByteProtocol.Decoder) (s : Observed.Strategy) (Q k : Nat)
        (budget : Observed.Budget D s Q k) (H : Oracle) (item : Submission),
        item ∈ (eval H (Observed.run D s [])).2.2 →
        Parser.PackedCallerAdmitted proof → Stage2.InputImage pub proof item.input →
        aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (dig H) pub proof () .NONE = .ok (.Ok ()) →
        ¬ BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+1111*k)
          (eval H (Observed.run D s [])) →
        aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked
          (dig (SemanticCode.replayOracle (SourceObservations.modelRun D item.input H).1)) pub proof () .NONE =
        aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (dig H) pub proof () .NONE) := by
  obtain ⟨statement,pub,proof,mpub,decoded,hs,hv,he,hset,ha,hd,hbytes,hn,hi⟩ :=
    returned_nullifier_model program accounts data bytes hp h
  refine ⟨statement,pub,proof,mpub,decoded,hs,hv,he,hset,ha,hd,hbytes,hn,?_,?_,?_⟩
  · intro input image
    have eq := hi input image
    exact ⟨eq,eq ▸ hd⟩
  · intro D item coin w extracted
    exact hn.trans (Nullifier.extracted_relation D item coin decoded w extracted).2.1.nullifier
  · intro ContractNe ContractMap ContractAny ContractUnwrap D s Q k budget H item mem admitted image accept clean
    exact SemanticCode.accepted_verifier_replay_off_global_collision ContractNe ContractMap ContractAny
      ContractUnwrap D s Q k budget H item mem pub proof admitted image accept clean

set_option pp.fullNames true
#check @returned_nullifier_accepted_replay
#print axioms returned_nullifier_accepted_replay
end AspisRefine.PublishedNullifier
end
