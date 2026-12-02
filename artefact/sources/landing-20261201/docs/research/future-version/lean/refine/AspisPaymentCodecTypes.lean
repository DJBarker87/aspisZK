import AspisX1.Funs
import AspisX2.Funs

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std

/-! Total field-for-field translations. These definitions assert no decoder
correspondence. P1ACC-JOIN-CODECS below is a remaining source-proof target,
never an axiom or an assumed runtime contract. -/

def poolPoolV1PrivateTransferPublicV1 (x : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1) : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1 :=
  { fee_amount := x.fee_amount, fee_payout_token_account := x.fee_payout_token_account, delivery_digest := x.delivery_digest, pool := x.pool, deployment_domain := x.deployment_domain, anchor_sequence := x.anchor_sequence, anchor_root := x.anchor_root, nullifier := x.nullifier, asset_id := x.asset_id, recipient_commitment := x.recipient_commitment, change_commitment := x.change_commitment }

def poolPoolV1WithdrawalPublicV1 (x : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1) : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1 :=
  { fee_amount := x.fee_amount, fee_payout_token_account := x.fee_payout_token_account, delivery_digest := x.delivery_digest, pool := x.pool, deployment_domain := x.deployment_domain, anchor_sequence := x.anchor_sequence, anchor_root := x.anchor_root, nullifier := x.nullifier, asset_id := x.asset_id, amount := x.amount, destination_token_account := x.destination_token_account, change_commitment := x.change_commitment }

def poolPoolV1PairForestTerminalPaymentV1 (x : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1) : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1 :=
  match x with
| .PrivateTransfer x => .PrivateTransfer (poolPoolV1PrivateTransferPublicV1 x)
| .Withdrawal x => .Withdrawal (poolPoolV1WithdrawalPublicV1 x)

def poolPoolV1PairForestTerminalRequestV1 (x : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1 :=
  { verifier_profile := x.verifier_profile, verifier_release := x.verifier_release, pool_program := x.pool_program, «public» := poolPoolV1PairForestTerminalPaymentV1 x.«public» }

def poolPoolV1TransitionKind (x : AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind) : AspisX2.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind :=
  match x with
| .PrivateTransfer => .PrivateTransfer
| .Withdrawal => .Withdrawal

def poolPoolV1PairVerifiedAfterstateV1 (x : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1) : AspisX2.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1 :=
  { next_pair_index := x.next_pair_index, next_root := x.next_root, next_frontier := x.next_frontier }

def poolPoolV1PairForestTerminalResultV1 (x : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1) : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1 :=
  { transition_kind := poolPoolV1TransitionKind x.transition_kind, master_account := x.master_account, selected_lane_account := x.selected_lane_account, output_lane := x.output_lane, nullifier := x.nullifier, verified_afterstate := poolPoolV1PairVerifiedAfterstateV1 x.verified_afterstate }

def poolPoolV1PaymentStatementFormatError (x : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1PaymentStatementFormatError) : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1PaymentStatementFormatError :=
  match x with
| .WrongLength => .WrongLength
| .WrongMagic => .WrongMagic
| .WrongVersion => .WrongVersion
| .WrongTransitionKind => .WrongTransitionKind
| .WrongDigestEncoding => .WrongDigestEncoding
| .NonZeroReserved => .NonZeroReserved
| .ZeroRequiredBinding => .ZeroRequiredBinding
| .InvalidAnchorSequence => .InvalidAnchorSequence
| .NonCanonicalDigest => .NonCanonicalDigest
| .NonCanonicalAssetId => .NonCanonicalAssetId
| .InvalidFee => .InvalidFee
| .InvalidWithdrawalAmount => .InvalidWithdrawalAmount
| .InvalidDestination => .InvalidDestination
| .InvalidEnvelope => .InvalidEnvelope
| .EnvelopeMismatch => .EnvelopeMismatch

def poolPoolV1PairLiveSnapshotErrorV1 (x : AspisX1.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotErrorV1) : AspisX2.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotErrorV1 :=
  match x with
| .WrongLength => .WrongLength
| .WrongMagic => .WrongMagic
| .WrongVersion => .WrongVersion
| .WrongFormatBinding => .WrongFormatBinding
| .NonZeroReserved => .NonZeroReserved
| .ZeroRequiredBinding => .ZeroRequiredBinding
| .SequenceIndexMismatch => .SequenceIndexMismatch
| .TreeFull => .TreeFull
| .NonCanonicalDigest => .NonCanonicalDigest

def poolPoolV1PairVerifierTransportErrorV1 (x : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifierTransportErrorV1) : AspisX2.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifierTransportErrorV1 :=
  match x with
| .WrongLength => .WrongLength
| .WrongMagic => .WrongMagic
| .WrongVersion => .WrongVersion
| .WrongStatementVersion => .WrongStatementVersion
| .WrongDigestEncoding => .WrongDigestEncoding
| .InvalidTransitionKind => .InvalidTransitionKind
| .WrongSuccessCode => .WrongSuccessCode
| .WrongPairFormat => .WrongPairFormat
| .ZeroRequiredBinding => .ZeroRequiredBinding
| .InvalidProofBodyLength => .InvalidProofBodyLength
| .InvalidStatementPayloadLength => .InvalidStatementPayloadLength
| .InvalidLiveSnapshotPayloadLength => .InvalidLiveSnapshotPayloadLength
| .NonCanonicalOutputPair => .NonCanonicalOutputPair
| .InvalidAfterstateIndex => .InvalidAfterstateIndex
| .NonCanonicalAfterstate => .NonCanonicalAfterstate

def poolPoolV1PairLatePublicStatementErrorV1 (x : AspisX1.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementErrorV1) : AspisX2.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementErrorV1 :=
  match x with
| .WrongLength => .WrongLength
| .WrongMagic => .WrongMagic
| .WrongVersion => .WrongVersion
| .WrongItemCount => .WrongItemCount
| .WrongHeaderLength => .WrongHeaderLength
| .WrongSnapshotLength => .WrongSnapshotLength
| .WrongAfterstateLength => .WrongAfterstateLength
| .WrongTotalLength => .WrongTotalLength
| .NonZeroReserved => .NonZeroReserved
| .Snapshot x => .Snapshot (poolPoolV1PairLiveSnapshotErrorV1 x)
| .Afterstate x => .Afterstate (poolPoolV1PairVerifierTransportErrorV1 x)
| .AfterstateIndexMismatch => .AfterstateIndexMismatch

def poolPoolV1TreeError (x : AspisX1.aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError) : AspisX2.aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError :=
  match x with
| .TreeFull => .TreeFull
| .InsufficientCapacity => .InsufficientCapacity
| .IndexOutOfRange => .IndexOutOfRange
| .RootMismatch => .RootMismatch
| .NonCanonicalFrontier => .NonCanonicalFrontier
| .WrongLength => .WrongLength
| .WrongMagic => .WrongMagic
| .WrongVersion => .WrongVersion
| .WrongDepth => .WrongDepth
| .WrongTreeHash => .WrongTreeHash
| .WrongDigestEncoding => .WrongDigestEncoding
| .NonCanonicalDigest => .NonCanonicalDigest
| .NonZeroReserved => .NonZeroReserved

def poolPoolV1PairForestAccountErrorV1 (x : AspisX1.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1) : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1 :=
  match x with
| .WrongLength => .WrongLength
| .WrongMagic => .WrongMagic
| .WrongVersion => .WrongVersion
| .WrongLaneCount => .WrongLaneCount
| .WrongDigestEncoding => .WrongDigestEncoding
| .WrongDepth => .WrongDepth
| .WrongFormatBinding => .WrongFormatBinding
| .NonZeroReserved => .NonZeroReserved
| .ZeroRequiredBinding => .ZeroRequiredBinding
| .InvalidBoolean => .InvalidBoolean
| .InvalidMasterState => .InvalidMasterState
| .InvalidLane => .InvalidLane
| .LaneMasterMismatch => .LaneMasterMismatch
| .LaneOrderMismatch => .LaneOrderMismatch
| .LaneSequenceDecreased => .LaneSequenceDecreased
| .DuplicateCheckpoint => .DuplicateCheckpoint
| .CheckpointSequenceOverflow => .CheckpointSequenceOverflow
| .NonCanonicalDigest => .NonCanonicalDigest
| .Identity => .Identity
| .Policy => .Policy
| .Tree x => .Tree (poolPoolV1TreeError x)

def poolPoolV1PairForestTerminalFormatErrorV1 (x : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalFormatErrorV1) : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalFormatErrorV1 :=
  match x with
| .WrongLength => .WrongLength
| .WrongMagic => .WrongMagic
| .WrongVersion => .WrongVersion
| .WrongDigestEncoding => .WrongDigestEncoding
| .InvalidTransitionKind => .InvalidTransitionKind
| .InvalidOutputLane => .InvalidOutputLane
| .NonZeroBinding => .NonZeroBinding
| .NonCanonicalDigest => .NonCanonicalDigest
| .OutputLaneMismatch => .OutputLaneMismatch
| .MasterBindingMismatch => .MasterBindingMismatch
| .DeploymentBindingMismatch => .DeploymentBindingMismatch
| .HistoricalAnchorMismatch => .HistoricalAnchorMismatch
| .CheckpointBindingMismatch => .CheckpointBindingMismatch
| .SelectedLaneBindingMismatch => .SelectedLaneBindingMismatch
| .LiveSnapshotMismatch => .LiveSnapshotMismatch
| .CandidateAfterstateMismatch => .CandidateAfterstateMismatch
| .ResultBindingMismatch => .ResultBindingMismatch
| .WithdrawalDestinationMismatch => .WithdrawalDestinationMismatch
| .Payment x => .Payment (poolPoolV1PaymentStatementFormatError x)
| .LaneTransition x => .LaneTransition (poolPoolV1PairLatePublicStatementErrorV1 x)
| .Afterstate x => .Afterstate (poolPoolV1PairVerifierTransportErrorV1 x)
| .Account x => .Account (poolPoolV1PairForestAccountErrorV1 x)

def mapDecoded {α β ε δ : Type} (f : α → β) (g : ε → δ)
    (r : Result (core.result.Result α ε)) : Result (core.result.Result β δ) := do
  let inner ← r
  match inner with
  | .Ok x => .ok (.Ok (f x))
  | .Err e => .ok (.Err (g e))

/-- P1ACC-JOIN-CODECS-REQUEST: preserves success, exact format error,
Aeneas failure and divergence, on the entire emitted slice domain. OPEN. -/
def RequestCodecAgreement : Prop := ∀ b : Slice U8,
  AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b =
  mapDecoded poolPoolV1PairForestTerminalRequestV1 poolPoolV1PairForestTerminalFormatErrorV1
    (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b)

/-- P1ACC-JOIN-CODECS-RESULT: the verifier emission has an ENCODER but
no result decoder. The required call-path statement is therefore this
cross-program round trip, on every successful verifier encoding. OPEN. -/
def ResultCodecAgreement : Prop :=
  ∀ (r : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (b : Array U8 792#usize),
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok b) →
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 (Array.to_slice b) =
      .ok (.Ok (poolPoolV1PairForestTerminalResultV1 r))

theorem withdrawal_fields
    (p : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1) :
    (poolPoolV1WithdrawalPublicV1 p).amount = p.amount ∧
    (poolPoolV1WithdrawalPublicV1 p).destination_token_account = p.destination_token_account ∧
    (poolPoolV1WithdrawalPublicV1 p).pool = p.pool ∧
    (poolPoolV1WithdrawalPublicV1 p).deployment_domain = p.deployment_domain := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem result_fields
    (r : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1) :
    (poolPoolV1PairForestTerminalResultV1 r).nullifier = r.nullifier ∧
    (poolPoolV1PairForestTerminalResultV1 r).verified_afterstate.next_frontier = r.verified_afterstate.next_frontier ∧
    (poolPoolV1PairForestTerminalResultV1 r).verified_afterstate.next_root = r.verified_afterstate.next_root ∧
    (poolPoolV1PairForestTerminalResultV1 r).verified_afterstate.next_pair_index = r.verified_afterstate.next_pair_index := by
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms withdrawal_fields
#print axioms result_fields
end AspisRefine.Payment.Codecs
