import AspisStage2Observed
import AspisAdapterDeploymentEntry
import AspisAdapterReturn
import AspisPaymentResultWire
import BindPublicEndpoint
import AspisSemanticPublicProjection

/-! The form-5 source-call nullifier agrees with the decoded model public.
Runtime cell attribution and the Pool marker write are separate obligations. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisRefine.PublishedNullifier
open Aeneas Aeneas.Std AspisX1 AspisR1 AspisRefine
open AspisRefine.Adapter AspisRefine.Semantic
open aspis_statement.pool_v1.pair_forest_terminal
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Projection only: the serializer/parser proofs retain all bytes. -/
theorem statement_nullifier (s : PoolV1PairForestTerminalStatementV1)
    (pub : EmittedPublic) (mpub : ModelPublic)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (hs : PoolV1PairForestTerminalStatementV1.semantic_public s = .ok pub)
    (ha : absPublic pub = .ok (some mpub))
    (hd : SemanticPublicWire.parsePublic mpub.pubBytes = some decoded) :
    absDigest (statementResult s).nullifier = decoded.nullifier := by
  obtain ⟨out,hout,hbytes,_⟩ := SemanticTranscript.abstract_public_bytes pub mpub ha
  have hbytes' : mpub.pubBytes = out.val.map byteAbs := by
    rw [hbytes]
    simp only [codecModelBytes,alloc.vec.Vec.deref,Slice.from_val,byteOf]
    apply List.map_congr_left
    intro b hb
    apply Fin.ext
    rfl
  cases s with
  | PrivateTransfer c p =>
    simp only [PoolV1PairForestTerminalStatementV1.semantic_public] at hs
    cases Result.ok_injective hs
    obtain ⟨hc,ht⟩ := public_transfer_canonical_from_success p c.lane_transition out hout
    obtain ⟨out',hout',hv⟩ := BindPublicEmission.public_transfer_model_bytes p c.lane_transition hc ht
    have eo : out = out' := core.result.Result.Ok.inj (Result.ok_injective (hout.symm.trans hout'))
    rw [eo,hv] at hbytes'
    rw [hbytes'] at hd
    simp only [SemanticPublicWire.parsePublic, SemanticPublicWireRoundTrip.decode_encode,
      Option.bind_some] at hd
    change (if PublicOptionShape.check (SemanticPublicWire.toPublic
      (BindPublicEmission.transferWire p c.lane_transition)) then some
      (SemanticPublicWire.toPublic (BindPublicEmission.transferWire p c.lane_transition))
      else none) = some decoded at hd
    split at hd
    · have ed := Option.some.inj hd
      rw [← ed]
      rfl
    · cases hd
  | Withdrawal c p =>
    simp only [PoolV1PairForestTerminalStatementV1.semantic_public] at hs
    cases Result.ok_injective hs
    obtain ⟨hc,ht⟩ := public_withdrawal_canonical_from_success p c.lane_transition out hout
    obtain ⟨out',hout',hv⟩ := BindPublicEmission.public_withdrawal_model_bytes p c.lane_transition hc ht
    have eo : out = out' := core.result.Result.Ok.inj (Result.ok_injective (hout.symm.trans hout'))
    rw [eo,hv] at hbytes'
    rw [hbytes'] at hd
    simp only [SemanticPublicWire.parsePublic, SemanticPublicWireRoundTrip.decode_encode,
      Option.bind_some] at hd
    change (if PublicOptionShape.check (SemanticPublicWire.toPublic
      (BindPublicEmission.withdrawalWire p c.lane_transition)) then some
      (SemanticPublicWire.toPublic (BindPublicEmission.withdrawalWire p c.lane_transition))
      else none) = some decoded at hd
    split at hd
    · have ed := Option.some.inj hd
      rw [← ed]
      rfl
    · cases hd

/-- Exact position of the nullifier in every successful native result image. -/
theorem result_nullifier_bytes (r : PoolV1PairForestTerminalResultV1)
    (bytes : Array U8 792#usize)
    (he : encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok bytes)) :
    (bytes.val.drop 72).take 32 = (Pool.digestEncoderBytes r.nullifier).val := by
  obtain ⟨a,_,rfl⟩ := Payment.Codecs.result_encode_layout r bytes he
  have hm : r.master_account.val.length = 32 := by have := r.master_account.property; scalar_tac
  have hl : r.selected_lane_account.val.length = 32 := by have := r.selected_lane_account.property; scalar_tac
  have hn : (Pool.digestEncoderBytes r.nullifier).val.length = 32 := by
    have := (Pool.digestEncoderBytes r.nullifier).property; scalar_tac
  have hdm : r.master_account.val.drop 64 = [] := List.drop_eq_nil_of_le (by omega)
  have hdl : r.selected_lane_account.val.drop 32 = [] := List.drop_eq_nil_of_le (by omega)
  have htn : (Pool.digestEncoderBytes r.nullifier).val.take 32 =
      (Pool.digestEncoderBytes r.nullifier).val := List.take_of_length_le (by omega)
  simp only [Nat.reduceAdd,Nat.reduceSub,hdm,hdl,htn,Payment.Codecs.resultWire,Array.from_val,List.append_assoc,
    List.drop_append,List.length_cons,List.length_nil,hm,hl,
    List.drop_succ_cons,List.drop_zero,List.nil_append,List.drop_nil,
    List.take_append,hn,List.take_length,List.take_zero,List.append_nil]

/-- STATE citation point. On the actual accepted emitted return-buffer route,
the 32 bytes at [72,104) encode the very native nullifier whose eight-field
abstraction is the decoded model public's nullifier. The model parse is
DERIVED from the checked statement, and every InputImage of these same verifier
arguments has exactly this model public. No collision or extraction premise. -/
theorem returned_nullifier_model
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (hp : r1_pool_adapter.process program accounts data = .ok (.Ok (some bytes)))
    (h : process_r1_cost_probe_instruction program accounts data = .ok (.Ok ())) :
    ∃ (s : PoolV1PairForestTerminalStatementV1) (pub : EmittedPublic)
      (proof : Slice U8) (mpub : ModelPublic)
      (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact),
      PoolV1PairForestTerminalStatementV1.semantic_public s = .ok pub ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proof () = .ok (.Ok ()) ∧
      encode_pool_v1_pair_forest_terminal_result_v1 (statementResult s) = .ok (.Ok bytes) ∧
      set_return_data_v1 (Array.to_slice bytes) = .ok () ∧
      absPublic pub = .ok (some mpub) ∧
      SemanticPublicWire.parsePublic mpub.pubBytes = some decoded ∧
      (bytes.val.drop 72).take 32 = (Pool.digestEncoderBytes (statementResult s).nullifier).val ∧
      absDigest (statementResult s).nullifier = decoded.nullifier ∧
      ∀ input, Stage2.InputImage pub proof input → input.statement = mpub := by
  obtain ⟨owned,slot,request,v,pub,proofData,proof,ho,hd,hv,hs,_,hsl,hverify,he,hset,_⟩ :=
    returned_statement_result program accounts data bytes hp h
  obtain ⟨v',hv',hchecked⟩ := stage2_owned_checked_statement program owned data slot bytes ho
  have ev : v' = v := core.result.Result.Ok.inj (Result.ok_injective (hv'.symm.trans hv))
  rw [ev] at hchecked
  obtain ⟨mpub,ha,⟨decoded,hparsed⟩,_⟩ := Join.public_endpoint pub ⟨v.statement,hchecked,hs⟩
  refine ⟨v.statement,pub,proof,mpub,decoded,hs,hverify,he,hset,ha,hparsed,
    result_nullifier_bytes _ bytes he,statement_nullifier _ pub mpub decoded hs ha hparsed,?_⟩
  intro input image
  obtain ⟨mpub',parsed,ha',_,_,hi,_⟩ := image
  have em : mpub' = mpub := Option.some.inj (Result.ok_injective (ha'.symm.trans ha))
  exact hi.trans em

set_option pp.fullNames true
#check @statement_nullifier
#print axioms statement_nullifier
#check @result_nullifier_bytes
#print axioms result_nullifier_bytes
#check @returned_nullifier_model
#print axioms returned_nullifier_model
end AspisRefine.PublishedNullifier
end
