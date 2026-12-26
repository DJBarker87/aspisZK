import AspisV2Prover.Funs
import AspisV2Client.Funs

namespace V2.ClientProof
open Aeneas Aeneas.Std
set_option autoImplicit false

abbrev CTrace := AspisV2Client.aspis_statement.pool_v1.f5w24_trace.Trace24
abbrev PTrace := AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.Trace24
abbrev CPublic := AspisV2Client.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24
abbrev PPublic := AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24

-- The two M31 representations reduce to U32, including inside both arrays of vectors.
def trace (x : CTrace) : PTrace := ⟨x.state, x.aux⟩
def untrace (x : PTrace) : CTrace := ⟨x.state, x.aux⟩

theorem trace_roundtrip (x : CTrace) : untrace (trace x) = x := rfl
theorem trace_inverse (x : PTrace) : trace (untrace x) = x := rfl

def statement (s : CPublic) : PPublic :=
  let t := s.transition
  let a := t.live_snapshot
  let b := t.candidate_afterstate
  ⟨match s.payment with
    | .PrivateTransfer p => .PrivateTransfer
      ⟨p.pool, p.deployment_domain, p.anchor_sequence, p.anchor_root, p.nullifier, p.asset_id,
       p.recipient_commitment, p.change_commitment, p.fee_amount, p.fee_payout_token_account,
       p.delivery_digest, p.expiry_slot⟩
    | .Withdrawal p => .Withdrawal
      ⟨p.pool, p.deployment_domain, p.anchor_sequence, p.anchor_root, p.nullifier, p.asset_id,
       p.amount, p.destination_token_account, p.change_commitment, p.fee_amount,
       p.fee_payout_token_account, p.delivery_digest, p.expiry_slot⟩,
   ⟨⟨a.pool, a.deployment_domain, a.sequence, a.next_pair_index, a.current_root, a.frontier⟩,
    ⟨b.next_pair_index, b.next_root, b.next_frontier⟩, t.output_lane, t.checkpoint_sequence⟩⟩

def unstatement (s : PPublic) : CPublic :=
  let t := s.transition
  let a := t.live_snapshot
  let b := t.candidate_afterstate
  ⟨match s.payment with
    | .PrivateTransfer p => .PrivateTransfer
      ⟨p.pool, p.deployment_domain, p.anchor_sequence, p.anchor_root, p.nullifier, p.asset_id,
       p.recipient_commitment, p.change_commitment, p.fee_amount, p.fee_payout_token_account,
       p.delivery_digest, p.expiry_slot⟩
    | .Withdrawal p => .Withdrawal
      ⟨p.pool, p.deployment_domain, p.anchor_sequence, p.anchor_root, p.nullifier, p.asset_id,
       p.amount, p.destination_token_account, p.change_commitment, p.fee_amount,
       p.fee_payout_token_account, p.delivery_digest, p.expiry_slot⟩,
   ⟨⟨a.pool, a.deployment_domain, a.sequence, a.next_pair_index, a.current_root, a.frontier⟩,
    ⟨b.next_pair_index, b.next_root, b.next_frontier⟩, t.output_lane, t.checkpoint_sequence⟩⟩

theorem statement_roundtrip (x : CPublic) : unstatement (statement x) = x := by
  obtain ⟨p, t⟩ := x
  cases p <;> rfl

theorem statement_inverse (x : PPublic) : statement (unstatement x) = x := by
  obtain ⟨p, t⟩ := x
  cases p <;> rfl

#print axioms trace_roundtrip
#print axioms trace_inverse
#print axioms statement_roundtrip
#print axioms statement_inverse
end V2.ClientProof
