import BindPublicEmission
import CompilerRowBindEntry32b
import G37Poseidon

/-! G37 Part 2: Public wire bridge between `ProverAspis` (`I3.publicOf32 payment compiled`)
and `AspisX1` (`BindPublicEmission.transferWire` / `withdrawalWire` + `SemanticPublicWire.parsePublic`).
32-bit unconditional, zero extra axioms. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AspisRefine.G37
open Aeneas Aeneas.Std Result
open AspisV8R15.ExactTowerBase
open AspisRefine.Semantic AspisRefine.Semantic.BindPublicEmission
open AspisR1

/-! ### Structural translation `ProverAspis → AspisX1` for public statements -/

def trLiveSnapshot
    (s : ProverAspis.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1) :
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1 :=
  ⟨s.pool, s.deployment_domain, s.sequence, s.next_pair_index, s.current_root, s.frontier⟩

def trAfterstate
    (s : ProverAspis.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1) :
    AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1 :=
  ⟨s.next_pair_index, s.next_root, s.next_frontier⟩

def trLatePublic
    (s : ProverAspis.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1) :
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1 :=
  ⟨trLiveSnapshot s.live_snapshot, trAfterstate s.candidate_afterstate⟩

def trTransferPublic
    (s : ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1) :
    AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1 :=
  ⟨s.pool, s.deployment_domain, s.anchor_sequence, s.anchor_root, s.nullifier,
   s.asset_id, s.recipient_commitment, s.change_commitment, s.fee_amount,
   s.fee_payout_token_account, s.delivery_digest⟩

def trWithdrawalPublic
    (s : ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1) :
    AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1 :=
  ⟨s.pool, s.deployment_domain, s.anchor_sequence, s.anchor_root, s.nullifier,
   s.asset_id, s.amount, s.destination_token_account, s.change_commitment, s.fee_amount,
   s.fee_payout_token_account, s.delivery_digest⟩

def trPublic :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public →
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public
  | .Transfer p t => .Transfer (trTransferPublic p) (trLatePublic t)
  | .Withdrawal p t => .Withdrawal (trWithdrawalPublic p) (trLatePublic t)

/-- The model `R0P.Public M31Exact` corresponding to `I3.publicOf32 payment compiled`. -/
def modelPublicOf32 (payment : I3.Payment32) (compiled : I1.Compilation) :
    R0P.Public M31Exact :=
  match payment with
  | .PrivateTransfer p =>
      SemanticPublicWire.toPublic
        (transferWire (trTransferPublic p) (trLatePublic compiled.public_statement))
  | .Withdrawal p =>
      SemanticPublicWire.toPublic
        (withdrawalWire (trWithdrawalPublic p) (trLatePublic compiled.public_statement))

/-! ### `public_bytes` agreement on `.Ok` returns (`AspisX1 → ProverAspis`) -/

private theorem validate_fee_pa_of_x1 (amount : U32) (payout : Array U8 32#usize)
    (h : AspisX1.aspis_statement.pool_v1.payment_relation.validate_fee amount payout =
      ok (.Ok ())) :
    ProverAspis.aspis_statement.pool_v1.payment_relation.validate_fee amount payout =
      ok (.Ok ()) := by
  unfold AspisX1.aspis_statement.pool_v1.payment_relation.validate_fee at h
  unfold ProverAspis.aspis_statement.pool_v1.payment_relation.validate_fee
  have hvl : ProverAspis.aspis_statement.spend.VALUE_LIMIT =
      AspisX1.aspis_statement.spend.VALUE_LIMIT := by
    unfold ProverAspis.aspis_statement.spend.VALUE_LIMIT
      AspisX1.aspis_statement.spend.VALUE_LIMIT
    rfl
  rw [hvl]
  obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
  rw [hi, bind_ok]
  split at h
  · cases Result.ok_injective h
  · rename_i hge
    rw [if_neg hge]
    dsimp only at h ⊢
    obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
    rw [hb, bind_ok]
    split at h
    · cases Result.ok_injective h
    · rename_i hne
      rw [if_neg hne]

private theorem fields_loop_pa_of_x1
    (it : core.slice.iter.Iter U32) (out out' : alloc.vec.Vec U8)
    (h : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop
      it out = ok (.Ok (), out')) :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop
      it out = ok (.Ok (), out') := by
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop at h
  rw [loop.eq_1] at h
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop
  rw [loop.eq_1]
  dsimp only at h ⊢
  obtain ⟨cf, hbody, h⟩ := I1.bind_returns _ _ _ h
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop.body at hbody
  obtain ⟨⟨o, iter1⟩, hnext, hbody⟩ := I1.bind_returns _ _ _ hbody
  cases o with
  | none =>
    have hcf : cf = .done (.Ok (), out) := (Result.ok_injective hbody).symm
    subst hcf
    have hbody' : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop.body
        it out = ok (.done (.Ok (), out)) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop.body
      rw [hnext, bind_ok]
      rfl
    rw [hbody', bind_ok]
    dsimp only at h ⊢
    have hx := (Prod.mk.inj (Result.ok_injective h)).2
    rw [hx]
  | some value =>
    change (if value >= AspisX1.aspis_core.field.P then _ else _) = ok cf at hbody
    have hP : ProverAspis.aspis_core.field.P = AspisX1.aspis_core.field.P := by
      unfold ProverAspis.aspis_core.field.P AspisX1.aspis_core.field.P; rfl
    split at hbody
    · have hcf : cf = .done (.Err AspisX1.aspis_core.state_only_prefix.r0.Error.Public, out) :=
        (Result.ok_injective hbody).symm
      subst hcf
      dsimp only at h
      have he := Result.ok_injective h
      cases (Prod.mk.inj he).1
    · rename_i hlt
      simp only [lift, bind_ok] at hbody
      obtain ⟨out1, hext, hbody⟩ := I1.bind_returns _ _ _ hbody
      have hcf : cf = .cont (iter1, out1) := (Result.ok_injective hbody).symm
      subst hcf
      have hbody' : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop.body
          it out = ok (.cont (iter1, out1)) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop.body
        rw [hnext, bind_ok]
        change (if value >= ProverAspis.aspis_core.field.P then _ else _) = _
        rw [hP, if_neg hlt]
        simp only [lift, bind_ok, hext]
      rw [hbody', bind_ok]
      dsimp only at h ⊢
      have hdec : iter1.slice.val.length - iter1.i < it.slice.val.length - it.i := by
        unfold core.slice.iter.IteratorSliceIter.next at hnext
        split at hnext
        · rename_i hlti
          have he := Prod.mk.inj (Result.ok_injective hnext)
          have hiter : iter1 = { it with i := it.i + 1 } := he.2.symm
          rw [hiter]; dsimp only
          have hlen : it.slice.len.val = it.slice.val.length := Slice.len_val it.slice
          omega
        · have he := Prod.mk.inj (Result.ok_injective hnext)
          cases he.1
      exact fields_loop_pa_of_x1 iter1 out1 out' h
termination_by it.slice.val.length - it.i

private theorem fields_pa_of_x1 (out out' : alloc.vec.Vec U8) (values : Slice U32)
    (h : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields
      out values = ok (.Ok (), out')) :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields
      out values = ok (.Ok (), out') := by
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields at h
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields
  obtain ⟨iter, hiter, h⟩ := I1.bind_returns _ _ _ h
  rw [hiter, bind_ok]
  exact fields_loop_pa_of_x1 iter out out' h

private theorem frontier_step_pa_of_x1
    (values : Array (Array U32 8#usize) 20#usize) (idx : Usize) (out : alloc.vec.Vec U8)
    (k1 : alloc.vec.Vec U8 → Result ((core.result.Result Unit AspisX1.aspis_core.state_only_prefix.r0.Error) × alloc.vec.Vec U8))
    (k2 : alloc.vec.Vec U8 → Result ((core.result.Result Unit ProverAspis.aspis_core.state_only_prefix.r0.Error) × alloc.vec.Vec U8))
    (out' : alloc.vec.Vec U8)
    (hk : ∀ o, k1 o = ok (.Ok (), out') → k2 o = ok (.Ok (), out'))
    (h : (do
      let a ← Array.index_usize values idx
      let s ← lift (Array.to_slice a)
      let (r, o) ← AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields out s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => k1 o
      | .Break residual =>
        let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame AspisX1.aspis_core.state_only_prefix.r0.Error) residual
        ok (r', o)) = ok (.Ok (), out')) :
    (do
      let a ← Array.index_usize values idx
      let s ← lift (Array.to_slice a)
      let (r, o) ← ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields out s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => k2 o
      | .Break residual =>
        let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame ProverAspis.aspis_core.state_only_prefix.r0.Error) residual
        ok (r', o)) = ok (.Ok (), out') := by
  obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
  rw [ha, bind_ok]
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨⟨r, o⟩, hf, h⟩ := I1.bind_returns _ _ _ h
  rcases r with ⟨⟩ | e
  · rw [fields_pa_of_x1 _ _ _ hf, bind_ok]
    simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using
      hk o (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h)
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h

private theorem frontier_pa_of_x1 (out out' : alloc.vec.Vec U8)
    (values : Array (Array U32 8#usize) 20#usize)
    (h : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier
      out values = ok (.Ok (), out')) :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier
      out values = ok (.Ok (), out') := by
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier at h
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier
  repeat' (refine frontier_step_pa_of_x1 values _ _ _ _ out' (fun _ h => ?_) h)
  have hx := (Prod.mk.inj (Result.ok_injective h)).2
  rw [hx]

private theorem fields_cont_pa_of_x1
    (out : alloc.vec.Vec U8) (s : Slice U32) (out' : alloc.vec.Vec U8)
    (k1 : alloc.vec.Vec U8 → Result (core.result.Result (alloc.vec.Vec U8) AspisX1.aspis_core.state_only_prefix.r0.Error))
    (k2 : alloc.vec.Vec U8 → Result (core.result.Result (alloc.vec.Vec U8) ProverAspis.aspis_core.state_only_prefix.r0.Error))
    (hk : ∀ o, k1 o = ok (.Ok out') → k2 o = ok (.Ok out'))
    (h : (do
      let (r, o) ← AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields out s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => k1 o
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (alloc.vec.Vec U8) (core.convert.FromSame AspisX1.aspis_core.state_only_prefix.r0.Error) residual) = ok (.Ok out')) :
    (do
      let (r, o) ← ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields out s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => k2 o
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (alloc.vec.Vec U8) (core.convert.FromSame ProverAspis.aspis_core.state_only_prefix.r0.Error) residual) = ok (.Ok out') := by
  obtain ⟨⟨r, o⟩, hf, h⟩ := I1.bind_returns _ _ _ h
  rcases r with ⟨⟩ | e
  · rw [fields_pa_of_x1 _ _ _ hf, bind_ok]
    simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using
      hk o (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h)
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h

private theorem frontier_cont_pa_of_x1
    (out : alloc.vec.Vec U8) (values : Array (Array U32 8#usize) 20#usize) (out' : alloc.vec.Vec U8)
    (k1 : alloc.vec.Vec U8 → Result (core.result.Result (alloc.vec.Vec U8) AspisX1.aspis_core.state_only_prefix.r0.Error))
    (k2 : alloc.vec.Vec U8 → Result (core.result.Result (alloc.vec.Vec U8) ProverAspis.aspis_core.state_only_prefix.r0.Error))
    (hk : ∀ o, k1 o = ok (.Ok out') → k2 o = ok (.Ok out'))
    (h : (do
      let (r, o) ← AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier out values
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => k1 o
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (alloc.vec.Vec U8) (core.convert.FromSame AspisX1.aspis_core.state_only_prefix.r0.Error) residual) = ok (.Ok out')) :
    (do
      let (r, o) ← ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier out values
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => k2 o
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (alloc.vec.Vec U8) (core.convert.FromSame ProverAspis.aspis_core.state_only_prefix.r0.Error) residual) = ok (.Ok out') := by
  obtain ⟨⟨r, o⟩, hf, h⟩ := I1.bind_returns _ _ _ h
  rcases r with ⟨⟩ | e
  · rw [frontier_pa_of_x1 _ _ _ hf, bind_ok]
    simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using
      hk o (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h)
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h

private theorem public_bytes_pa_of_x1
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (out : alloc.vec.Vec U8)
    (h : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      (trPublic pub) = ok (.Ok out)) :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      pub = ok (.Ok out) := by
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes at h
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
  cases pub with
  | Transfer p t =>
    simp only [trPublic, trTransferPublic, trLatePublic, trLiveSnapshot, trAfterstate,
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic,
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public,
      bind_ok] at h ⊢
    obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
    rcases r with ⟨⟩ | e
    · rw [validate_fee_pa_of_x1 _ _ hr, bind_ok]
      rw [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h ⊢
      simp only [core.option.Option.is_some, Option.isSome, core.convert.num.FromU8Bool.from,
        lift, bind_ok] at h ⊢
      repeat' first
        | (have hx := core.result.Result.Ok.inj (Result.ok_injective h); rw [hx])
        | (refine fields_cont_pa_of_x1 _ _ out _ _ (fun _ h => ?_) h; try simp only [lift, bind_ok] at h ⊢)
        | (refine frontier_cont_pa_of_x1 _ _ out _ _ (fun _ h => ?_) h; try simp only [lift, bind_ok] at h ⊢)
        | (obtain ⟨v, hv, h⟩ := I1.bind_returns _ _ _ h; rw [hv, bind_ok]; try simp only [lift, bind_ok] at h ⊢)
    · simp [core.result.Result.map_err,
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Withdrawal p t =>
    simp only [trPublic, trWithdrawalPublic, trLatePublic, trLiveSnapshot, trAfterstate,
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic,
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public,
      bind_ok] at h ⊢
    obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
    rcases r with ⟨⟩ | e
    · rw [validate_fee_pa_of_x1 _ _ hr, bind_ok]
      rw [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h ⊢
      simp only [core.option.Option.is_some, Option.isSome, core.convert.num.FromU8Bool.from,
        lift, bind_ok] at h ⊢
      repeat' first
        | (have hx := core.result.Result.Ok.inj (Result.ok_injective h); rw [hx])
        | (refine fields_cont_pa_of_x1 _ _ out _ _ (fun _ h => ?_) h; try simp only [lift, bind_ok] at h ⊢)
        | (refine frontier_cont_pa_of_x1 _ _ out _ _ (fun _ h => ?_) h; try simp only [lift, bind_ok] at h ⊢)
        | (obtain ⟨v, hv, h⟩ := I1.bind_returns _ _ _ h; rw [hv, bind_ok]; try simp only [lift, bind_ok] at h ⊢)
    · simp [core.result.Result.map_err,
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

/-! ### Public wire round-trip for `ProverAspis` transfer and withdrawal -/

theorem public_bytes_transfer_parsePublic
    (p : ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : ProverAspis.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++
      p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x)
    (ht : CanonTransitionBytes (trLatePublic t))
    (hlt : p.fee_amount.val < 2 ^ 30)
    (hfee : CanonicalFee p.fee_amount p.fee_payout_token_account) :
    ∃ out, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      (.Transfer p t) = ok (.Ok out) ∧
      SemanticPublicWire.parsePublic (out.val.map byteAbs) =
        some (SemanticPublicWire.toPublic (transferWire (trTransferPublic p) (trLatePublic t))) := by
  obtain ⟨out, hout, hbytes⟩ :=
    public_transfer_model_bytes (trTransferPublic p) (trLatePublic t) hc ht hfee hlt
  refine ⟨out, public_bytes_pa_of_x1 (.Transfer p t) out hout, ?_⟩
  rw [hbytes]
  exact SemanticPublicWireRoundTrip.parsePublic_encode _
    (transfer_canonical (trTransferPublic p) (trLatePublic t) hlt hfee)

theorem public_bytes_withdrawal_parsePublic
    (p : ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : ProverAspis.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++
      p.change_commitment.val ++ [p.amount], CanonM31 x)
    (ht : CanonTransitionBytes (trLatePublic t))
    (hn : absM31 p.amount ≠ 0)
    (hlt : p.fee_amount.val < 2 ^ 30)
    (hfee : CanonicalFee p.fee_amount p.fee_payout_token_account) :
    ∃ out, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      (.Withdrawal p t) = ok (.Ok out) ∧
      SemanticPublicWire.parsePublic (out.val.map byteAbs) =
        some (SemanticPublicWire.toPublic (withdrawalWire (trWithdrawalPublic p) (trLatePublic t))) := by
  obtain ⟨out, hout, hbytes⟩ :=
    public_withdrawal_model_bytes (trWithdrawalPublic p) (trLatePublic t) hc ht hfee hlt
  refine ⟨out, public_bytes_pa_of_x1 (.Withdrawal p t) out hout, ?_⟩
  rw [hbytes]
  exact SemanticPublicWireRoundTrip.parsePublic_encode _
    (withdrawal_canonical (trWithdrawalPublic p) (trLatePublic t) hn hlt hfee)

#print axioms public_bytes_transfer_parsePublic
#print axioms public_bytes_withdrawal_parsePublic

end AspisRefine.G37
