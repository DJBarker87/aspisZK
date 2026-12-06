import R2LInhabEntry
import R2LInhabStmt
import R2LInhabLane

noncomputable section
namespace PTOP.R2L.Inhab
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_trace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local instance] Classical.propDecidable

/-- Symbolic list core of reflexivity for M31 array equality. -/
theorem m31_allM_self (xs : List aspis_core.field.M31) :
    List.allM (fun xy : aspis_core.field.M31 × aspis_core.field.M31 =>
      (do let b ← core.cmp.PartialEq.ne.default
            aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq xy.1 xy.2
          ok (decide (¬ b = true)))) (xs.zip xs) = ok true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa [List.zip, List.allM, core.cmp.PartialEq.ne.default,
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_tc_eq, bind_ok] using ih

/-- Reflexivity of native M31 array inequality (`PartialEqArray.ne`). -/
theorem m31_array_ne_self {n : Usize} (a : Array aspis_core.field.M31 n) :
    core.array.equality.PartialEqArray.ne
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a = ok false := by
  have he : core.array.equality.PartialEqArray.eq
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a = ok true := by
    unfold core.array.equality.PartialEqArray.eq
    simp only [Array.length, a.property, ↓reduceIte,
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31, core.cmp.PartialEq.ne.trait_default]
    exact m31_allM_self a.val
  unfold core.array.equality.PartialEqArray.ne
  rw [he]
  simp only [bind_tc_eq, bind_ok, not_true_eq_false, decide_false]

/-- Standard-library behavioral rows for the opaque slice/iterator axioms
used in `pair_trace.validate_common` (`FunsExternal.lean`: `Iter.all`, `Iter.any`,
plus `Slice.contains` on `Digest`). -/
structure StdSliceIterRows : Prop where
  contains_false : ∀ (spent : Slice Digest) (nf : Digest),
    nf ∉ spent.val →
    core.slice.Slice.contains
      (Array.Insts.CoreCmpPartialEqArray 8#usize
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31) spent nf = ok false
  digest_canonical_true : ∀ (d : Digest),
    Compile.DigestTail d 0 →
    pair_trace.digest_canonical d = ok true
  siblings_any_false : ∀ (sibs : Array Digest 20#usize),
    Compile.DigestsTail sibs 0 →
    ∃ it it_out,
      core.slice.Slice.iter (Array.to_slice sibs) = ok it ∧
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
        pair_trace.validate_common.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayM318Bool
        it () = ok (false, it_out)

/-- Data-only well-formedness for Step 4 (`pair_trace.validate_common`). -/
structure CommonInputWF (public_pool public_domain : Array U8 32#usize)
    (anchor_sequence : U64) (anchor nullifier : Digest) (asset : aspis_core.field.M31)
    (input : pair_trace.PoolV1PairInputNoteWitnessV1) (ctx : Context) : Prop where
  bind_pool : ctx.runtime_binding.pool = public_pool
  bind_domain : ctx.runtime_binding.deployment_domain = public_domain
  bind_seq : ctx.runtime_binding.anchor_sequence = anchor_sequence
  bind_anchor : ctx.runtime_binding.anchor_root = anchor
  bind_asset : ctx.runtime_binding.asset_id = asset
  unspent : nullifier ∉ ctx.spent_nullifiers.val
  nk_canon : Compile.DigestTail input.nullifier_key 0
  salt_canon : Compile.DigestTail input.salt 0
  sibs_canon : Compile.DigestsTail input.membership.siblings 0
  value_nonzero : input.value ≠ 0#u32
  value_bound : ¬ input.value ≥ 1073741824#u32
  index_bound : ¬ input.membership.index ≥ 1048576#u32
  leaf_wf : PairLeafWF input.pair_leaf
  selected_spendable : input.selected_second = true →
    input.pair_leaf.second_occupied = aspis_core.field.M31.ONE

/-- Step 4: `pair_trace.validate_common` returns `ok (.Ok ())` under `CommonInputWF`. -/
theorem validate_common_ok (platform : I1.PlatformWord64) (iterRows : StdSliceIterRows)
    (public_pool public_domain : Array U8 32#usize) (anchor_sequence : U64)
    (anchor nullifier : Digest) (asset : aspis_core.field.M31)
    (input : pair_trace.PoolV1PairInputNoteWitnessV1) (ctx : Context)
    (wf : CommonInputWF public_pool public_domain anchor_sequence anchor nullifier asset input ctx) :
    pair_trace.validate_common public_pool public_domain anchor_sequence anchor nullifier
      asset input ctx = ok (.Ok ()) := by
  have hshl : Std.U32.wrapping_shl 1#u32 20#u32 = 1048576#u32 := by decide
  obtain ⟨it, it_out, hit, hany⟩ := iterRows.siblings_any_false input.membership.siblings wf.sibs_canon
  have hspend := pair_leaf_spendable_ok platform input.pair_leaf input.selected_second
    wf.leaf_wf wf.selected_spendable
  unfold pair_trace.validate_common
  rw [wf.bind_pool, wf.bind_domain, wf.bind_seq, wf.bind_anchor, wf.bind_asset]
  rw [byte_array_ne_self, byte_array_ne_self, m31_array_ne_self, m31_ne_self]
  rw [iterRows.contains_false ctx.spent_nullifiers nullifier wf.unspent]
  rw [iterRows.digest_canonical_true input.nullifier_key wf.nk_canon]
  rw [iterRows.digest_canonical_true input.salt wf.salt_canon]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, lift, hit, hany,
    wf.value_nonzero, I1.value_limit_eq, wf.value_bound, hshl, wf.index_bound,
    hspend, core.result.Result.map_err]
  rfl

/-- Pure data-only outer well-formedness for private transfer (Steps 1–5).
Contains zero subcall-return hypotheses. -/
structure TransferOuterWF (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1) (ctx : Context)
    (s : Snapshot) : Prop where
  canonical : Compile.WitnessCanonical w.input (some w.recipient) w.change s p.asset_id
  leaf_wf : PairLeafWF w.input.pair.pair_leaf
  selected_spendable : w.input.pair.selected_second = true →
    w.input.pair.pair_leaf.second_occupied = aspis_core.field.M31.ONE
  pool_nonzero : p.pool.val ≠ stmtZeroBinding.val
  domain_nonzero : p.deployment_domain.val ≠ stmtZeroBinding.val
  sequence_bound : p.anchor_sequence.val ≤ 1048576
  nullifier_canon : Compile.DigestTail p.nullifier 0
  recipient_commit_canon : Compile.DigestTail p.recipient_commitment 0
  change_commit_canon : Compile.DigestTail p.change_commitment 0
  bind_pool : ctx.runtime_binding.pool = p.pool
  bind_domain : ctx.runtime_binding.deployment_domain = p.deployment_domain
  bind_seq : ctx.runtime_binding.anchor_sequence = p.anchor_sequence
  bind_asset : ctx.runtime_binding.asset_id = p.asset_id
  unspent : p.nullifier ∉ ctx.spent_nullifiers.val
  input_nonzero : w.input.pair.value ≠ 0#u32
  input_bound : ¬ w.input.pair.value ≥ 1073741824#u32
  index_bound : ¬ w.input.pair.membership.index ≥ 1048576#u32
  snap_pool : s.pool = p.pool
  snap_domain : s.deployment_domain = p.deployment_domain
  recipient_nonzero : w.recipient.value ≠ 0#u32
  recipient_bound : ¬ w.recipient.value ≥ 1073741824#u32
  change_bound : ¬ w.change.value ≥ 1073741824#u32
  fee_valid : payment_relation.validate_fee p.fee_amount p.fee_payout_token_account = ok (.Ok ())
  conservation : w.recipient.value.val + w.change.value.val + p.fee_amount.val = w.input.pair.value.val

/-- Pure data-only outer well-formedness for withdrawal (Steps 1–5).
Contains zero subcall-return hypotheses. -/
structure WithdrawalOuterWF (p : payment_relation.PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1) (ctx : Context)
    (s : Snapshot) : Prop where
  canonical : Compile.WitnessCanonical w.input none w.change s p.asset_id
  leaf_wf : PairLeafWF w.input.pair.pair_leaf
  selected_spendable : w.input.pair.selected_second = true →
    w.input.pair.pair_leaf.second_occupied = aspis_core.field.M31.ONE
  pool_nonzero : p.pool.val ≠ stmtZeroBinding.val
  domain_nonzero : p.deployment_domain.val ≠ stmtZeroBinding.val
  sequence_bound : p.anchor_sequence.val ≤ 1048576
  nullifier_canon : Compile.DigestTail p.nullifier 0
  amount_nonzero : p.amount ≠ 0#u32
  amount_bound : ¬ p.amount ≥ 1073741824#u32
  destination_nonzero : p.destination_token_account.val ≠ stmtZeroBinding.val
  change_commit_canon : Compile.DigestTail p.change_commitment 0
  bind_pool : ctx.runtime_binding.pool = p.pool
  bind_domain : ctx.runtime_binding.deployment_domain = p.deployment_domain
  bind_seq : ctx.runtime_binding.anchor_sequence = p.anchor_sequence
  bind_asset : ctx.runtime_binding.asset_id = p.asset_id
  unspent : p.nullifier ∉ ctx.spent_nullifiers.val
  input_nonzero : w.input.pair.value ≠ 0#u32
  input_bound : ¬ w.input.pair.value ≥ 1073741824#u32
  index_bound : ¬ w.input.pair.membership.index ≥ 1048576#u32
  snap_pool : s.pool = p.pool
  snap_domain : s.deployment_domain = p.deployment_domain
  change_bound : ¬ w.change.value ≥ 1073741824#u32
  fee_valid : payment_relation.validate_fee p.fee_amount p.fee_payout_token_account = ok (.Ok ())
  conservation : p.amount.val + w.change.value.val + p.fee_amount.val = w.input.pair.value.val

/-- Steps 1–5 totality (private transfer): under pure data-only `TransferOuterWF`,
all five outer fallible checks succeed and the compiler reduces to `compile_forest_from_copies`. -/
theorem transfer_outer_eq_forest (platform : I1.PlatformWord64) (std : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22)
    (iterRows : StdSliceIterRows)
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1) (ctx : Context) (s : Snapshot)
    (wf : TransferOuterWF p w ctx s) :
    ∃ anchor, Compile.DigestTail anchor 0 ∧
      compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s =
        compile_forest_from_copies w.input w.recipient.value (some w.recipient) w.change
          (transferForestPublic p) anchor s := by
  rcases wf.canonical with ⟨hnk, hsalt, _, _, _, _, _, _, hasset, _, hsibs, _, _⟩
  obtain ⟨anchor, hlane, hanc_canon⟩ := lane_root_ok platform w.input.pair wf.leaf_wf hsibs
  have hstmt : payment_relation.validate_pool_v1_private_transfer_public_v1
      { p with anchor_root := anchor } = ok (.Ok ()) :=
    stmt_transfer_ok { p with anchor_root := anchor }
      { pool := wf.pool_nonzero, domain := wf.domain_nonzero,
        sequence := wf.sequence_bound, anchor := hanc_canon,
        nullifier := wf.nullifier_canon, asset := hasset }
      wf.fee_valid wf.recipient_commit_canon wf.change_commit_canon
  have hcomm : pair_trace.validate_common p.pool p.deployment_domain p.anchor_sequence
      anchor p.nullifier p.asset_id w.input.pair
      { ctx with runtime_binding := { ctx.runtime_binding with anchor_root := anchor } } =
      ok (.Ok ()) :=
    validate_common_ok platform iterRows p.pool p.deployment_domain p.anchor_sequence
      anchor p.nullifier p.asset_id w.input.pair
      { ctx with runtime_binding := { ctx.runtime_binding with anchor_root := anchor } }
      { bind_pool := wf.bind_pool, bind_domain := wf.bind_domain, bind_seq := wf.bind_seq,
        bind_anchor := rfl, bind_asset := wf.bind_asset, unspent := wf.unspent,
        nk_canon := hnk, salt_canon := hsalt, sibs_canon := hsibs,
        value_nonzero := wf.input_nonzero, value_bound := wf.input_bound,
        index_bound := wf.index_bound, leaf_wf := wf.leaf_wf,
        selected_spendable := wf.selected_spendable }
  refine ⟨anchor, hanc_canon, transfer_eq_forest platform std andT p w ctx s anchor
    { canonical := wf.canonical, lane := hlane, statement := hstmt, common := hcomm,
      pool := wf.snap_pool, domain := wf.snap_domain,
      recipient_nonzero := wf.recipient_nonzero, recipient_bound := wf.recipient_bound,
      change_bound := wf.change_bound, conservation := wf.conservation }⟩

/-- Steps 1–5 totality (withdrawal): under pure data-only `WithdrawalOuterWF`,
all five outer fallible checks succeed and the compiler reduces to `compile_forest_from_copies`. -/
theorem withdrawal_outer_eq_forest (platform : I1.PlatformWord64) (std : I1.StdOptionEqU32)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (iterRows : StdSliceIterRows)
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1) (ctx : Context) (s : Snapshot)
    (wf : WithdrawalOuterWF p w ctx s) :
    ∃ anchor, Compile.DigestTail anchor 0 ∧
      compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s =
        compile_forest_from_copies w.input p.amount none w.change
          (withdrawalForestPublic p) anchor s := by
  rcases wf.canonical with ⟨hnk, hsalt, _, _, _, _, _, _, hasset, _, hsibs, _, _⟩
  obtain ⟨anchor, hlane, hanc_canon⟩ := lane_root_ok platform w.input.pair wf.leaf_wf hsibs
  have hstmt : payment_relation.validate_pool_v1_withdrawal_public_v1
      { p with anchor_root := anchor } = ok (.Ok ()) :=
    stmt_withdrawal_ok { p with anchor_root := anchor }
      { pool := wf.pool_nonzero, domain := wf.domain_nonzero,
        sequence := wf.sequence_bound, anchor := hanc_canon,
        nullifier := wf.nullifier_canon, asset := hasset }
      wf.fee_valid wf.amount_nonzero wf.amount_bound wf.destination_nonzero wf.change_commit_canon
  have hcomm : pair_trace.validate_common p.pool p.deployment_domain p.anchor_sequence
      anchor p.nullifier p.asset_id w.input.pair
      { ctx with runtime_binding := { ctx.runtime_binding with anchor_root := anchor } } =
      ok (.Ok ()) :=
    validate_common_ok platform iterRows p.pool p.deployment_domain p.anchor_sequence
      anchor p.nullifier p.asset_id w.input.pair
      { ctx with runtime_binding := { ctx.runtime_binding with anchor_root := anchor } }
      { bind_pool := wf.bind_pool, bind_domain := wf.bind_domain, bind_seq := wf.bind_seq,
        bind_anchor := rfl, bind_asset := wf.bind_asset, unspent := wf.unspent,
        nk_canon := hnk, salt_canon := hsalt, sibs_canon := hsibs,
        value_nonzero := wf.input_nonzero, value_bound := wf.input_bound,
        index_bound := wf.index_bound, leaf_wf := wf.leaf_wf,
        selected_spendable := wf.selected_spendable }
  refine ⟨anchor, hanc_canon, withdrawal_eq_forest platform std andW p w ctx s anchor
    { canonical := wf.canonical, lane := hlane, statement := hstmt, common := hcomm,
      pool := wf.snap_pool, domain := wf.snap_domain,
      change_bound := wf.change_bound, conservation := wf.conservation }⟩

#print axioms m31_array_ne_self
#print axioms validate_common_ok
#print axioms transfer_outer_eq_forest
#print axioms withdrawal_outer_eq_forest
end PTOP.R2L.Inhab
end
