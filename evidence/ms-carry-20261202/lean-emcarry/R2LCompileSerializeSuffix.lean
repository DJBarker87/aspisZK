import R2LCompileSerializeSuccess
import R2LCompilePublic

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Precisely the canonical-word obligations of the public serializer. These
are source-data obligations, not a serialization-success hypothesis. -/
structure PublicCanonical (p : SemanticPublic) : Prop where
  anchor : ∀ v ∈ p.anchor.val, v < aspis_core.field.P
  nullifier : ∀ v ∈ p.nullifier.val, v < aspis_core.field.P
  asset : p.asset_id < aspis_core.field.P
  recipient : ∀ r, p.recipient = some r → ∀ v ∈ r.val, v < aspis_core.field.P
  change : ∀ v ∈ p.change.val, v < aspis_core.field.P
  amount : ∀ v, p.withdrawal_amount = some v → v < aspis_core.field.P
  live : ∀ row ∈ frontierWords p.transition.live_snapshot.frontier,
    ∀ v ∈ row, v < aspis_core.field.P
  root : ∀ v ∈ p.transition.candidate_afterstate.next_root.val, v < aspis_core.field.P
  frontier : ∀ row ∈ frontierWords p.transition.candidate_afterstate.next_frontier,
    ∀ v ∈ row, v < aspis_core.field.P
  feeValid : aspis_statement.pool_v1.payment_relation.validate_fee p.fee_amount
    p.fee_payout_token_account = ok (.Ok ())

/-- The common suffix returns under its canonicality obligations and a
small, explicit byte budget. Every selected Vec operation is discharged. -/
theorem public_suffix_success (p : SemanticPublic) (canonical : PublicCanonical p)
    (out : alloc.vec.Vec U8) (size : out.val.length + 1600 ≤ Usize.max) :
    ∃ result, publicSuffix p out = ok (.Ok result) := by
  have hindex : (core.num.U64.to_le_bytes p.transition.live_snapshot.next_pair_index).val.length = 8 :=
    (core.num.U64.to_le_bytes _).property
  have hroot : p.transition.candidate_afterstate.next_root.val.length = 8 :=
    p.transition.candidate_afterstate.next_root.property
  have hpool : p.pool.val.length = 32 := p.pool.property
  have hdomain : p.deployment_domain.val.length = 32 := p.deployment_domain.property
  obtain ⟨o1,h1,l1⟩ := append_bytes_success out
    (core.num.U64.to_le_bytes p.transition.live_snapshot.next_pair_index).val
    (by rw [hindex]; omega)
  rw [hindex] at l1
  obtain ⟨o2,h2,l2⟩ := chunks_run_success _ canonical.live o1
    (by rw [frontier_bytes_length]; omega)
  rw [frontier_bytes_length] at l2
  obtain ⟨o3,h3,l3⟩ := fields_run_success _ canonical.root o2 (by rw [hroot]; omega)
  rw [hroot] at l3
  obtain ⟨o4,h4,l4⟩ := chunks_run_success _ canonical.frontier o3
    (by rw [frontier_bytes_length]; omega)
  rw [frontier_bytes_length] at l4
  obtain ⟨o5,h5,l5⟩ := append_bytes_success o4 p.pool.val (by rw [hpool]; omega)
  rw [hpool] at l5
  obtain ⟨o6,h6,l6⟩ := append_bytes_success o5 p.deployment_domain.val (by rw [hdomain]; omega)
  rw [hdomain] at l6
  obtain ⟨o7,h7,l7⟩ := push_byte_success o6
    (core.convert.num.FromU8Bool.from (core.option.Option.is_some p.destination)) (by omega)
  have hfee : (core.num.U32.to_le_bytes p.fee_amount).val.length = 4 :=
    (core.num.U32.to_le_bytes _).property
  have hpayout : p.fee_payout_token_account.val.length = 32 := p.fee_payout_token_account.property
  have hdeliv : p.delivery_digest.val.length = 32 := p.delivery_digest.property
  have hseq : (core.num.U64.to_le_bytes p.anchor_sequence).val.length = 8 :=
    (core.num.U64.to_le_bytes _).property
  have feeTail : ∀ (o8 : alloc.vec.Vec U8), o8.val.length + 76 ≤ Usize.max →
      ∃ result : alloc.vec.Vec U8,
        (Aeneas.Std.bind (appendBytes o8 (core.num.U32.to_le_bytes p.fee_amount).val) fun out9 =>
         Aeneas.Std.bind (appendBytes out9 p.fee_payout_token_account.val) fun out10 =>
         Aeneas.Std.bind (appendBytes out10 p.delivery_digest.val) fun out11 =>
         Aeneas.Std.bind (appendBytes out11 (core.num.U64.to_le_bytes p.anchor_sequence).val) fun out12 =>
         ok ((core.result.Result.Ok out12) : PublicBytesResult)) = ok ((core.result.Result.Ok result) : PublicBytesResult) := by
    intro o8 ho8
    obtain ⟨o9,h9,l9⟩ := append_bytes_success o8 (core.num.U32.to_le_bytes p.fee_amount).val (by rw [hfee]; omega)
    rw [hfee] at l9
    obtain ⟨o10,h10,l10⟩ := append_bytes_success o9 p.fee_payout_token_account.val (by rw [hpayout]; omega)
    rw [hpayout] at l10
    obtain ⟨o11,h11,l11⟩ := append_bytes_success o10 p.delivery_digest.val (by rw [hdeliv]; omega)
    rw [hdeliv] at l11
    obtain ⟨o12,h12,_⟩ := append_bytes_success o11 (core.num.U64.to_le_bytes p.anchor_sequence).val (by rw [hseq]; omega)
    exact ⟨o12, by simp only [h9,h10,h11,h12,Aeneas.Std.bind_ok]⟩
  cases hd : p.destination with
  | none =>
    simp only [hd] at h7
    obtain ⟨result,hres⟩ := feeTail o7 (by omega)
    refine ⟨result, ?_⟩
    simpa only [publicSuffix,h1,h2,h3,h4,h5,h6,h7,passPublic,
      Aeneas.Std.bind_ok,Aeneas.Std.uncurry_apply_pair,hd] using hres
  | some d =>
    simp only [hd] at h7
    have hdest : d.val.length = 32 := d.property
    obtain ⟨o8,h8,l8⟩ := append_bytes_success o7 d.val (by rw [hdest]; omega)
    rw [hdest] at l8
    obtain ⟨result,hres⟩ := feeTail o8 (by omega)
    refine ⟨result, ?_⟩
    simpa only [publicSuffix,h1,h2,h3,h4,h5,h6,h7,passPublic,
      Aeneas.Std.bind_ok,Aeneas.Std.uncurry_apply_pair,hd,h8] using hres

#print axioms public_suffix_success
end PTOP.R2L.Compile
