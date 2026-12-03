import R2LInhabGuards

noncomputable section
namespace PTOP.R2L.Inhab
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local instance] Classical.propDecidable

/-- Symbolic list equality check for byte arrays. -/
theorem stmt_byte_lists_eq (xs ys : List U8) (hlen : xs.length = ys.length) :
    List.allM (fun xy : U8 × U8 =>
      (do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne xy.1 xy.2
          ok (decide (¬ b = true)))) (xs.zip ys) = ok (decide (xs = ys)) := by
  have hf : ∀ a b : U8,
      (do let r ← liftFun2 core.cmp.impls.PartialEqU8.ne a b
          ok (decide (¬ r = true))) = ok (decide (a = b)) := by
    intro a b
    by_cases h : a = b
    · subst h; simp [core.cmp.impls.PartialEqU8.ne, liftFun2, bind_tc_eq, bind_ok]
    · have hv : a.val ≠ b.val := fun he => h (UScalar.eq_of_val_eq he)
      simp [core.cmp.impls.PartialEqU8.ne, liftFun2, bind_tc_eq, bind_ok, h, hv]
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      rw [List.zip_cons_cons, List.allM_cons, hf x y, bind_tc_eq, bind_ok]
      by_cases hxy : x = y
      · subst hxy
        simp only [decide_true, ↓reduceIte, List.cons.injEq, true_and]
        exact ih ys hlen'
      · have hcons : ¬ (x :: xs = y :: ys) := fun h => hxy (List.cons.inj h).1
        simp only [decide_eq_false hxy, Bool.false_eq_true, ↓reduceIte,
          decide_eq_false hcons]
        rfl

theorem stmt_byte_array_eq (n : Usize) (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      ok (decide (a.val = b.val)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hlen : a.val.length = b.val.length := by rw [a.property, b.property]
  simp only [Array.length, a.property, b.property, ↓reduceIte]
  exact stmt_byte_lists_eq a.val b.val hlen

/-- Payment-relation canonical-digest check returns `ok true` on canonical digests. -/
theorem stmt_digest_ok (d : Array aspis_core.field.M31 8#usize)
    (hc : Compile.DigestTail d 0) :
    payment_relation.digest_is_canonical d = ok true := by
  unfold payment_relation.digest_is_canonical
  rw [I2.idx_ok29 d 0#usize (by decide), I2.idx_ok29 d 1#usize (by decide),
    I2.idx_ok29 d 2#usize (by decide), I2.idx_ok29 d 3#usize (by decide),
    I2.idx_ok29 d 4#usize (by decide), I2.idx_ok29 d 5#usize (by decide),
    I2.idx_ok29 d 6#usize (by decide), I2.idx_ok29 d 7#usize (by decide)]
  have h0 : d[(0#usize).val]! < aspis_core.field.P := hc 0 (by omega) (by decide)
  have h1 : d[(1#usize).val]! < aspis_core.field.P := hc 1 (by omega) (by decide)
  have h2 : d[(2#usize).val]! < aspis_core.field.P := hc 2 (by omega) (by decide)
  have h3 : d[(3#usize).val]! < aspis_core.field.P := hc 3 (by omega) (by decide)
  have h4 : d[(4#usize).val]! < aspis_core.field.P := hc 4 (by omega) (by decide)
  have h5 : d[(5#usize).val]! < aspis_core.field.P := hc 5 (by omega) (by decide)
  have h6 : d[(6#usize).val]! < aspis_core.field.P := hc 6 (by omega) (by decide)
  have h7 : d[(7#usize).val]! < aspis_core.field.P := hc 7 (by omega) (by decide)
  simp only [bind_ok, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, decide_true]

abbrev stmtZeroBinding : Array U8 32#usize := Array.repeat 32#usize 0#u8

/-- Data-only preconditions for `payment_relation.validate_common`. -/
structure StmtCommonWF (p : payment_relation.CommonPublicV1) : Prop where
  pool : p.pool.val ≠ stmtZeroBinding.val
  domain : p.deployment_domain.val ≠ stmtZeroBinding.val
  sequence : p.anchor_sequence.val ≤ 1048576
  anchor : Compile.DigestTail p.anchor_root 0
  nullifier : Compile.DigestTail p.nullifier 0
  asset : p.asset_id < aspis_core.field.P

theorem stmt_common_ok (p : payment_relation.CommonPublicV1) (wf : StmtCommonWF p) :
    payment_relation.validate_common p = ok (.Ok ()) := by
  have cap : incremental_merkle.POOL_V1_LEAF_CAPACITY = ok 1048576#u64 := by
    unfold incremental_merkle.POOL_V1_LEAF_CAPACITY format.POOL_V1_TREE_DEPTH
    rfl
  have seq : ¬ p.anchor_sequence > 1048576#u64 := by
    simp only [UScalar.lt_equiv]
    exact Nat.not_lt_of_ge wf.sequence
  have asset : ¬ p.asset_id ≥ aspis_core.field.P := not_le_of_gt wf.asset
  unfold payment_relation.validate_common
  dsimp only
  rw [stmt_byte_array_eq, stmt_byte_array_eq]
  simp only [wf.pool, wf.domain, decide_false, bind_ok, Bool.false_eq_true,
    ↓reduceIte, cap, seq, stmt_digest_ok _ wf.anchor,
    stmt_digest_ok _ wf.nullifier, asset]

def stmtTransferCommon (p : payment_relation.PoolV1PrivateTransferPublicV1) :
    payment_relation.CommonPublicV1 :=
  { pool := p.pool, deployment_domain := p.deployment_domain,
    anchor_sequence := p.anchor_sequence, anchor_root := p.anchor_root,
    nullifier := p.nullifier, asset_id := p.asset_id }

def stmtWithdrawalCommon (p : payment_relation.PoolV1WithdrawalPublicV1) :
    payment_relation.CommonPublicV1 :=
  { pool := p.pool, deployment_domain := p.deployment_domain,
    anchor_sequence := p.anchor_sequence, anchor_root := p.anchor_root,
    nullifier := p.nullifier, asset_id := p.asset_id }

/-- Zero fee with zero payout account passes `payment_relation.validate_fee`. -/
theorem stmt_validate_fee_zero :
    payment_relation.validate_fee 0#u32 stmtZeroBinding = ok (.Ok ()) := by
  unfold payment_relation.validate_fee
  simp only [I1.value_limit_eq, bind_ok]
  have hlt : ¬ (0#u32 ≥ 1073741824#u32) := by decide
  simp only [hlt, ↓reduceIte]
  rw [stmt_byte_array_eq]
  simp

/-- Step 3 (private transfer): `validate_pool_v1_private_transfer_public_v1` returns `Ok ()`. -/
theorem stmt_transfer_ok (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (common : StmtCommonWF (stmtTransferCommon p))
    (fee : payment_relation.validate_fee p.fee_amount p.fee_payout_token_account = ok (.Ok ()))
    (recipient : Compile.DigestTail p.recipient_commitment 0)
    (change : Compile.DigestTail p.change_commitment 0) :
    payment_relation.validate_pool_v1_private_transfer_public_v1 p = ok (.Ok ()) := by
  unfold payment_relation.validate_pool_v1_private_transfer_public_v1
  have hc : payment_relation.transfer_common p = ok (stmtTransferCommon p) := rfl
  rw [hc, bind_ok, stmt_common_ok _ common]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, fee,
    stmt_digest_ok _ recipient, stmt_digest_ok _ change, ↓reduceIte]

/-- Step 3 (withdrawal): `validate_pool_v1_withdrawal_public_v1` returns `Ok ()`. -/
theorem stmt_withdrawal_ok (p : payment_relation.PoolV1WithdrawalPublicV1)
    (common : StmtCommonWF (stmtWithdrawalCommon p))
    (fee : payment_relation.validate_fee p.fee_amount p.fee_payout_token_account = ok (.Ok ()))
    (nonzero : p.amount ≠ 0#u32) (bound : ¬ p.amount ≥ 1073741824#u32)
    (destination : p.destination_token_account.val ≠ stmtZeroBinding.val)
    (change : Compile.DigestTail p.change_commitment 0) :
    payment_relation.validate_pool_v1_withdrawal_public_v1 p = ok (.Ok ()) := by
  unfold payment_relation.validate_pool_v1_withdrawal_public_v1
  have hc : payment_relation.withdrawal_common p = ok (stmtWithdrawalCommon p) := rfl
  rw [hc, bind_ok, stmt_common_ok _ common]
  dsimp only
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_eq, fee,
    nonzero, I1.value_limit_eq, bound, ↓reduceIte]
  rw [stmt_byte_array_eq]
  simp only [destination, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte,
    stmt_digest_ok _ change]

#print axioms stmt_byte_lists_eq
#print axioms stmt_byte_array_eq
#print axioms stmt_digest_ok
#print axioms stmt_common_ok
#print axioms stmt_transfer_ok
#print axioms stmt_withdrawal_ok
end PTOP.R2L.Inhab
end
