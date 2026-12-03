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

/-- Helper: three-way checked addition for fee conservation. -/
private theorem checked_add3_eq (a b fee total : U32)
    (hsum : a.val + b.val + fee.val = total.val) :
    (U32.checked_add a b).bind (fun ab => U32.checked_add ab fee) = some total := by
  have hab_lt : a.val + b.val < 2 ^ 32 := by
    have ht := total.hmax; change total.val < 4294967296 at ht; omega
  let ab : U32 := UScalar.ofNatCore (a.val + b.val) (by change a.val + b.val < 2 ^ 32; exact hab_lt)
  have h1 : U32.checked_add a b = some ab := checked_add_of_conservation a b ab rfl
  have h2 : U32.checked_add ab fee = some total := checked_add_of_conservation ab fee total hsum
  simp only [h1, Option.bind_some, h2]

/-- All entry guards and their monadic plumbing disappear under EntryWF.
The entire residual forest outcome (including failure/divergence) is preserved. -/
theorem transfer_eq_forest (platform : I1.PlatformWord64) (std : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22)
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
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, wf.recipient_nonzero,
    I1.value_limit_eq, wf.recipient_bound, wf.change_bound, lift]
  rw [andT]
  have hsum : (U32.checked_add w.recipient.value w.change.value).bind
      (fun ab => U32.checked_add ab p.fee_amount) = some w.input.pair.value :=
    checked_add3_eq _ _ _ _ wf.conservation
  rw [hsum]
  have hne : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32)
      (some w.input.pair.value) (some w.input.pair.value) = ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption]
    rw [std]
    simp
  simp only [bind_tc_eq, bind_ok, hne, Bool.false_eq_true, ↓reduceIte, transferForestPublic]

theorem withdrawal_eq_forest (platform : I1.PlatformWord64) (std : I1.StdOptionEqU32)
    (andW : I1.StdFeeAndThenWithdrawal22)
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
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte,
    I1.value_limit_eq, wf.change_bound, lift]
  rw [andW]
  have hsum : (U32.checked_add p.amount w.change.value).bind
      (fun ab => U32.checked_add ab p.fee_amount) = some w.input.pair.value :=
    checked_add3_eq _ _ _ _ wf.conservation
  rw [hsum]
  have hne : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32)
      (some w.input.pair.value) (some w.input.pair.value) = ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption]
    rw [std]
    simp
  simp only [bind_tc_eq, bind_ok, hne, Bool.false_eq_true, ↓reduceIte, withdrawalForestPublic]

/-- Conditional join only: forest returningness remains visible. -/
theorem transfer_compileReturn (platform : I1.PlatformWord64) (std : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22)
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1) (ctx : Context)
    (s : Snapshot) (anchor : Digest) (wf : TransferEntryWF p w ctx s anchor)
    (forest : ∃ c, compile_forest_from_copies w.input w.recipient.value
      (some w.recipient) w.change (transferForestPublic p) anchor s = ok (.Ok c)) :
    ∃ c, I3.CompileReturn32 (.PrivateTransfer p) c := by
  obtain ⟨c,hc⟩ := forest
  exact ⟨c,w,ctx,s,(transfer_eq_forest platform std andT p w ctx s anchor wf).trans hc⟩

theorem withdrawal_compileReturn (platform : I1.PlatformWord64) (std : I1.StdOptionEqU32)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1) (ctx : Context)
    (s : Snapshot) (anchor : Digest) (wf : WithdrawalEntryWF p w ctx s anchor)
    (forest : ∃ c, compile_forest_from_copies w.input p.amount none w.change
      (withdrawalForestPublic p) anchor s = ok (.Ok c)) :
    ∃ c, I3.CompileReturn32 (.Withdrawal p) c := by
  obtain ⟨c,hc⟩ := forest
  exact ⟨c,w,ctx,s,(withdrawal_eq_forest platform std andW p w ctx s anchor wf).trans hc⟩

#print axioms transfer_eq_forest
#print axioms withdrawal_eq_forest
#print axioms transfer_compileReturn
#print axioms withdrawal_compileReturn
end PTOP.R2L.Inhab
