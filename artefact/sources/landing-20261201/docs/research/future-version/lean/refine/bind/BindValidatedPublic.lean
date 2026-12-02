import BindValidationTransition
import AspisSemanticPublic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic.BindValidation
open Aeneas Aeneas.Std AspisX1 AspisR1
open aspis_statement.pool_v1
open AspisRefine.Relation (bind_ok_inv)
open BindPublicEmission

theorem validated_transfer_preconditions
    (c : pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (h : pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1
      (.PrivateTransfer c p) = .ok (.Ok ())) :
    (∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++
      p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x) ∧
    CanonTransitionBytes c.lane_transition := by
  simp only [pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1,
    pair_forest_terminal.PoolV1PairForestTerminalStatementV1.common, bind_ok] at h
  have hp : ∃ out, payment_relation.encode_pool_v1_private_transfer_public_v1 p = .ok (.Ok out) := by
    trace_success h
    all_goals (subst_vars; exact ⟨_, by assumption⟩)
  have ht : ∃ input output,
      pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1 c.lane_transition input = .ok (.Ok (),output) := by
    trace_success h
    all_goals (subst_vars; exact ⟨_, _, by assumption⟩)
  obtain ⟨out,hp⟩ := hp
  obtain ⟨input,output,ht⟩ := ht
  exact ⟨BindValidation.transfer_canonical _ (transfer_encoder_validated _ _ hp),
    transition_canonical _ _ _ ht⟩

theorem validated_withdrawal_preconditions
    (c : pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (h : pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1
      (.Withdrawal c p) = .ok (.Ok ())) :
    (∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++
      p.change_commitment.val ++ [p.amount], CanonM31 x) ∧
    CanonTransitionBytes c.lane_transition ∧ absM31 p.amount ≠ 0 := by
  simp only [pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1,
    pair_forest_terminal.PoolV1PairForestTerminalStatementV1.common, bind_ok] at h
  have hp : ∃ out, payment_relation.encode_pool_v1_withdrawal_public_v1 p = .ok (.Ok out) := by
    trace_success h
    all_goals (subst_vars; exact ⟨_, by assumption⟩)
  have ht : ∃ input output,
      pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1 c.lane_transition input = .ok (.Ok (),output) := by
    trace_success h
    all_goals (subst_vars; exact ⟨_, _, by assumption⟩)
  obtain ⟨out,hp⟩ := hp
  obtain ⟨input,output,ht⟩ := ht
  have hc := BindValidation.withdrawal_canonical _ (withdrawal_encoder_validated _ _ hp)
  exact ⟨hc.1, transition_canonical _ _ _ ht, hc.2⟩

/-- Relayer v2 (pin e029f5d5622): the emitted fee guard's success gives the fee bound
`amount < VALUE_LIMIT = 2^30` and the canonical-zero rule. -/
theorem fee_facts_of_validate_fee (amount : U32) (payout : Array U8 32#usize)
    (h : payment_relation.validate_fee amount payout = .ok (.Ok ())) :
    amount.val < 2 ^ 30 ∧ CanonicalFee amount payout := by
  have hv : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
    unfold aspis_statement.spend.VALUE_LIMIT; rfl
  simp only [payment_relation.validate_fee, hv, bind_ok] at h
  split at h
  · simp at h
  rename_i hge
  have hlt : amount.val < 2 ^ 30 := by
    have h1 : ¬ amount.val ≥ 1073741824 := hge
    rw [show (2:Nat) ^ 30 = 1073741824 from rfl]
    omega
  refine ⟨hlt, ?_⟩
  clear hge
  let zero := Array.repeat 32#usize 0#u8
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    payout.to_slice zero.to_slice (by intro x y; simp)
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 payout zero =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 payout.to_slice zero.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
      Array.to_slice, Slice.length]
  rw [← heq] at hs
  cases he : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 payout zero with
  | ret b =>
      have hb : (b = true ↔ payout.to_slice = zero.to_slice) := by simpa [he] using hs
      clear hs heq
      dsimp only [zero] at he
      simp only [he, bind_ok] at h
      change amount = 0#u32 ↔ payout.to_slice = zero.to_slice
      rw [← hb]
      cases b <;> by_cases ha : amount = 0#u32 <;> simp [ha] at h ⊢
  | vis e k => simp [he] at hs
  | div => simp [he] at hs

/-- The canonical-zero rule alone (statement as in pass 3). -/
theorem canonical_of_validate_fee (amount : U32) (payout : Array U8 32#usize)
    (h : payment_relation.validate_fee amount payout = .ok (.Ok ())) :
    CanonicalFee amount payout :=
  (fee_facts_of_validate_fee amount payout h).2

theorem transfer_fee_of_validated (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (h : payment_relation.validate_pool_v1_private_transfer_public_v1 p = .ok (.Ok ())) :
    p.fee_amount.val < 2 ^ 30 ∧ CanonicalFee p.fee_amount p.fee_payout_token_account := by
  simp only [payment_relation.validate_pool_v1_private_transfer_public_v1,
    payment_relation.transfer_common, bind_ok] at h
  obtain ⟨r,hr,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1,hr1,h⟩ := bind_ok_inv _ _ _ h
    cases r1 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok u1 => cases u1; exact fee_facts_of_validate_fee _ _ hr1

theorem withdrawal_fee_of_validated (p : payment_relation.PoolV1WithdrawalPublicV1)
    (h : payment_relation.validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ())) :
    p.fee_amount.val < 2 ^ 30 ∧ CanonicalFee p.fee_amount p.fee_payout_token_account := by
  simp only [payment_relation.validate_pool_v1_withdrawal_public_v1,
    payment_relation.withdrawal_common, bind_ok] at h
  obtain ⟨r,hr,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1,hr1,h⟩ := bind_ok_inv _ _ _ h
    cases r1 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok u1 => cases u1; exact fee_facts_of_validate_fee _ _ hr1

theorem validated_transfer_fee
    (c : pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (h : pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1
      (.PrivateTransfer c p) = .ok (.Ok ())) :
    p.fee_amount.val < 2 ^ 30 ∧ CanonicalFee p.fee_amount p.fee_payout_token_account := by
  simp only [pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1,
    pair_forest_terminal.PoolV1PairForestTerminalStatementV1.common, bind_ok] at h
  have hp : ∃ out, payment_relation.encode_pool_v1_private_transfer_public_v1 p = .ok (.Ok out) := by
    trace_success h
    all_goals (subst_vars; exact ⟨_, by assumption⟩)
  obtain ⟨out,hp⟩ := hp
  exact transfer_fee_of_validated _ (transfer_encoder_validated _ _ hp)

theorem validated_withdrawal_fee
    (c : pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (h : pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1
      (.Withdrawal c p) = .ok (.Ok ())) :
    p.fee_amount.val < 2 ^ 30 ∧ CanonicalFee p.fee_amount p.fee_payout_token_account := by
  simp only [pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1,
    pair_forest_terminal.PoolV1PairForestTerminalStatementV1.common, bind_ok] at h
  have hp : ∃ out, payment_relation.encode_pool_v1_withdrawal_public_v1 p = .ok (.Ok out) := by
    trace_success h
    all_goals (subst_vars; exact ⟨_, by assumption⟩)
  obtain ⟨out,hp⟩ := hp
  exact withdrawal_fee_of_validated _ (withdrawal_encoder_validated _ _ hp)

/-- Checked abstraction uses the entire emitted byte string. -/
theorem abstract_serialized (pub : EmittedPublic) (out : alloc.vec.Vec U8)
    (he : pair_forest_semantic_terminal.r0.Public.public_bytes pub = .ok (.Ok out))
    (hb : 79 + (out.val.map byteAbs).length ≤ SelectedTranscriptParams.L) :
    ∃ mpub, absPublic pub = .ok (some mpub) ∧
      mpub.pubBytes = out.val.map byteAbs ∧ mpub.tag = 2 := by
  obtain ⟨mpub,hm⟩ := (publicOfBytes_domain _).mpr hb
  have hv := publicOfBytes_values _ mpub hm
  refine ⟨mpub, ?_, hv⟩
  have hf : (fun b : U8 =>
      (⟨b.val, by have := U8.le_max b; change b.val ≤ 255 at this; omega⟩ :
        AspisV8R19.DuplexFrames.Byte)) = byteAbs := by
    funext b
    apply Fin.ext
    rfl
  rw [absPublic, he, bind_ok, hf]
  exact congrArg Result.ok hm

/-- Complete transfer public endpoint on the validated terminal domain. -/
theorem validated_transfer
    (c : pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (h : pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1
      (.PrivateTransfer c p) = .ok (.Ok ())) :
    ∃ mpub, absPublic (.Transfer p c.lane_transition) = .ok (some mpub) ∧
      (∃ decoded, SemanticPublicWire.parsePublic mpub.pubBytes = some decoded) ∧ mpub.tag = 2 := by
  obtain ⟨hc,ht⟩ := validated_transfer_preconditions c p h
  obtain ⟨hlt,hfee⟩ := validated_transfer_fee c p h
  obtain ⟨out,he,hb⟩ := public_transfer_model_bytes p c.lane_transition hc ht hfee hlt
  have hbound : 79 + (out.val.map byteAbs).length ≤ SelectedTranscriptParams.L := by
    rw [hb, SemanticPublicWireRoundTrip.encode_length]
    simp only [transferWire, SemanticPublicWireRoundTrip.encodeDestination_length]
    decide
  obtain ⟨mpub,ha,hbytes,htag⟩ := abstract_serialized _ out he hbound
  refine ⟨mpub,ha,⟨SemanticPublicWire.toPublic (transferWire p c.lane_transition), ?_⟩,htag⟩
  rw [hbytes,hb]
  exact SemanticPublicWireRoundTrip.parsePublic_encode _ (BindPublicEmission.transfer_canonical p c.lane_transition hlt hfee)

/-- Complete withdrawal public endpoint on the validated terminal domain. -/
theorem validated_withdrawal
    (c : pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (h : pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1
      (.Withdrawal c p) = .ok (.Ok ())) :
    ∃ mpub, absPublic (.Withdrawal p c.lane_transition) = .ok (some mpub) ∧
      (∃ decoded, SemanticPublicWire.parsePublic mpub.pubBytes = some decoded) ∧ mpub.tag = 2 := by
  obtain ⟨hc,ht,hn⟩ := validated_withdrawal_preconditions c p h
  obtain ⟨hlt,hfee⟩ := validated_withdrawal_fee c p h
  obtain ⟨out,he,hb⟩ := public_withdrawal_model_bytes p c.lane_transition hc ht hfee hlt
  have hbound : 79 + (out.val.map byteAbs).length ≤ SelectedTranscriptParams.L := by
    rw [hb, SemanticPublicWireRoundTrip.encode_length]
    simp only [withdrawalWire, SemanticPublicWireRoundTrip.encodeDestination_length]
    decide
  obtain ⟨mpub,ha,hbytes,htag⟩ := abstract_serialized _ out he hbound
  refine ⟨mpub,ha,⟨SemanticPublicWire.toPublic (withdrawalWire p c.lane_transition), ?_⟩,htag⟩
  rw [hbytes,hb]
  exact SemanticPublicWireRoundTrip.parsePublic_encode _ (BindPublicEmission.withdrawal_canonical p c.lane_transition hn hlt hfee)

#print axioms validated_transfer
#print axioms validated_withdrawal
#print axioms validated_transfer_preconditions
#print axioms validated_withdrawal_preconditions
#print axioms abstract_serialized
#print axioms fee_facts_of_validate_fee
#print axioms canonical_of_validate_fee
#print axioms validated_transfer_fee
#print axioms validated_withdrawal_fee
end AspisRefine.Semantic.BindValidation
