import R2LInhabGuards

namespace PTOP.R2L.Inhab
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_trace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

abbrev Digest := Array aspis_core.field.M31 8#usize
abbrev Context := payment_relation.PoolV1PaymentRelationContextV1
abbrev Snapshot := pair_tree_profile.PoolV1PairLiveSnapshotV1

/-- Entry conditions only. The three source subcall conditions are explicit
residual obligations, not a claim that data well-formedness has discharged them.
There is no compiler return or output compilation field in this structure. -/
structure TransferEntryWF (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1) (ctx : Context)
    (s : Snapshot) (anchor : Digest) : Prop where
  canonical : Compile.WitnessCanonical w.input (some w.recipient) w.change s p.asset_id
  lane : lane_root w.input.pair = ok (.Ok anchor)
  statement : payment_relation.validate_pool_v1_private_transfer_public_v1
    {p with anchor_root := anchor} = ok (.Ok ())
  common : pair_trace.validate_common p.pool p.deployment_domain p.anchor_sequence
    anchor p.nullifier p.asset_id w.input.pair
    {ctx with runtime_binding := {ctx.runtime_binding with anchor_root := anchor}} = ok (.Ok ())
  pool : s.pool = p.pool
  domain : s.deployment_domain = p.deployment_domain
  recipient_nonzero : w.recipient.value ≠ 0#u32
  recipient_bound : ¬ w.recipient.value ≥ 1073741824#u32
  change_bound : ¬ w.change.value ≥ 1073741824#u32
  conservation : w.recipient.value.val + w.change.value.val + p.fee_amount.val = w.input.pair.value.val

structure WithdrawalEntryWF (p : payment_relation.PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1) (ctx : Context)
    (s : Snapshot) (anchor : Digest) : Prop where
  canonical : Compile.WitnessCanonical w.input none w.change s p.asset_id
  lane : lane_root w.input.pair = ok (.Ok anchor)
  statement : payment_relation.validate_pool_v1_withdrawal_public_v1
    {p with anchor_root := anchor} = ok (.Ok ())
  common : pair_trace.validate_common p.pool p.deployment_domain p.anchor_sequence
    anchor p.nullifier p.asset_id w.input.pair
    {ctx with runtime_binding := {ctx.runtime_binding with anchor_root := anchor}} = ok (.Ok ())
  pool : s.pool = p.pool
  domain : s.deployment_domain = p.deployment_domain
  change_bound : ¬ w.change.value ≥ 1073741824#u32
  conservation : p.amount.val + w.change.value.val + p.fee_amount.val = w.input.pair.value.val

def transferForestPublic (p : payment_relation.PoolV1PrivateTransferPublicV1) : ForestPublic :=
  {anchor := p.anchor_root, nullifier := p.nullifier,
   recipient_commitment := some p.recipient_commitment,
   change_commitment := p.change_commitment, asset := p.asset_id}

def withdrawalForestPublic (p : payment_relation.PoolV1WithdrawalPublicV1) : ForestPublic :=
  {anchor := p.anchor_root, nullifier := p.nullifier, recipient_commitment := none,
   change_commitment := p.change_commitment, asset := p.asset_id}

/-- Helper: two-step checked addition for fee conservation. -/
private theorem checked_add3_steps (a b fee total : U32)
    (hsum : a.val + b.val + fee.val = total.val) :
    ∃ ab : U32, U32.checked_add a b = some ab ∧ U32.checked_add ab fee = some total := by
  have hab_lt : a.val + b.val < 2 ^ 32 := by
    have ht := total.hmax; change total.val < 4294967296 at ht; omega
  let ab : U32 := UScalar.ofNatCore (a.val + b.val) (by change a.val + b.val < 2 ^ 32; exact hab_lt)
  exact ⟨ab, checked_add_of_conservation a b ab rfl, checked_add_of_conservation ab fee total hsum⟩

/-- All entry guards and their monadic plumbing disappear under EntryWF.
The entire residual forest outcome (including failure/divergence) is preserved. -/
theorem transfer_eq_forest (platform : I1.PlatformWord64)
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1) (ctx : Context)
    (s : Snapshot) (anchor : Digest) (wf : TransferEntryWF p w ctx s anchor) :
    compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s =
      compile_forest_from_copies w.input w.recipient.value (some w.recipient) w.change
        (transferForestPublic p) anchor s := by
  unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1
  rw [Compile.witness_canonical_spec platform]
  simp only [wf.canonical, ↓reduceIte, bind_ok, bind_tc_eq,
    core.result.Result.Insts.CoreOpsTry.branch, wf.lane, wf.statement,
    core.result.Result.map_err, temporary_context, wf.common]
  rw [wf.pool, wf.domain, byte_array_ne_self, byte_array_ne_self]
  obtain ⟨ab, hab, htotal⟩ := checked_add3_steps _ _ _ _ wf.conservation
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, wf.recipient_nonzero,
    I1.value_limit_eq, wf.recipient_bound, wf.change_bound, lift, hab, htotal,
    bne_self_eq_false, transferForestPublic]
  rfl

theorem withdrawal_eq_forest (platform : I1.PlatformWord64)
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1) (ctx : Context)
    (s : Snapshot) (anchor : Digest) (wf : WithdrawalEntryWF p w ctx s anchor) :
    compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s =
      compile_forest_from_copies w.input p.amount none w.change
        (withdrawalForestPublic p) anchor s := by
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1
  rw [Compile.witness_canonical_spec platform]
  simp only [wf.canonical, ↓reduceIte, bind_ok, bind_tc_eq,
    core.result.Result.Insts.CoreOpsTry.branch, wf.lane, wf.statement,
    core.result.Result.map_err, temporary_context, wf.common]
  rw [wf.pool, wf.domain, byte_array_ne_self, byte_array_ne_self]
  obtain ⟨ab, hab, htotal⟩ := checked_add3_steps _ _ _ _ wf.conservation
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte,
    I1.value_limit_eq, wf.change_bound, lift, hab, htotal,
    bne_self_eq_false, withdrawalForestPublic]
  rfl

/-- Conditional join only: forest returningness remains visible. -/
theorem transfer_compileReturn (platform : I1.PlatformWord64)
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1) (ctx : Context)
    (s : Snapshot) (anchor : Digest) (wf : TransferEntryWF p w ctx s anchor)
    (forest : ∃ c, compile_forest_from_copies w.input w.recipient.value
      (some w.recipient) w.change (transferForestPublic p) anchor s = ok (.Ok c)) :
    ∃ c, I3.CompileReturn32 (.PrivateTransfer p) c := by
  obtain ⟨c,hc⟩ := forest
  exact ⟨c,w,ctx,s,(transfer_eq_forest platform p w ctx s anchor wf).trans hc⟩

theorem withdrawal_compileReturn (platform : I1.PlatformWord64)
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1) (ctx : Context)
    (s : Snapshot) (anchor : Digest) (wf : WithdrawalEntryWF p w ctx s anchor)
    (forest : ∃ c, compile_forest_from_copies w.input p.amount none w.change
      (withdrawalForestPublic p) anchor s = ok (.Ok c)) :
    ∃ c, I3.CompileReturn32 (.Withdrawal p) c := by
  obtain ⟨c,hc⟩ := forest
  exact ⟨c,w,ctx,s,(withdrawal_eq_forest platform p w ctx s anchor wf).trans hc⟩

#print axioms transfer_eq_forest
#print axioms withdrawal_eq_forest
#print axioms transfer_compileReturn
#print axioms withdrawal_compileReturn
end PTOP.R2L.Inhab
