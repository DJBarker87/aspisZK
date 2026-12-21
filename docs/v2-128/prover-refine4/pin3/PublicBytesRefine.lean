import Prover4Base

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.ProverRefine2 V2.ProverRefine3
open AspisV2Prover.aspis_core.field
open AspisV2Prover.aspis_statement.pool_v1.f5w24_types
open AspisV2Prover.aspis_statement.poseidon24
open scoped Classical
noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

/-! ## `encode_public_bytes` Refinement (`PublicBytesRefine`)

Discharges the `hpub` hypothesis of `AttemptRefine.prove_f5w24_attempt_refines_to_commit_helpers`
directly against `AspisV2Prover/Funs.lean` (`4dced9af`).

For any `PairForestTerminalStatement24` whose `payment` satisfies `PaymentPublic24Valid`
(the exact predicate checked by `PaymentPublic24.validate`: `pool ≠ 0`,
`deployment_domain ≠ 0`, `asset_id < P`, all Poseidon24 digests `< P`,
`fee_amount < 2^30`, `(fee_amount = 0) ↔ (fee_payout_token_account = 0)`,
and for withdrawals `0 < amount < 2^30` and `destination_token_account ≠ 0`),
`PairForestTerminalStatement24.encode_public_bytes` succeeds and returns a
`2,037`-byte vector beginning with `"ASF24V01"`.
-/

/-- Exact predicate checked by `PaymentPublic24.validate`. -/
def PaymentPublic24Valid (pub : PaymentPublic24) : Prop :=
  let zero32 : Array U8 32#usize := Array.repeat 32#usize 0#u8
  match pub with
  | .PrivateTransfer p =>
    p.pool ≠ zero32 ∧
    p.deployment_domain ≠ zero32 ∧
    p.asset_id.val < aspis_core.field.P.val ∧
    (∀ i : Fin 10, (p.anchor_root.val[i.val]'(by rw [p.anchor_root.property]; exact i.isLt)).val < aspis_core.field.P.val) ∧
    (∀ i : Fin 10, (p.nullifier.val[i.val]'(by rw [p.nullifier.property]; exact i.isLt)).val < aspis_core.field.P.val) ∧
    (∀ i : Fin 10, (p.recipient_commitment.val[i.val]'(by rw [p.recipient_commitment.property]; exact i.isLt)).val < aspis_core.field.P.val) ∧
    (p.recipient_commitment.val[9]'(by rw [p.recipient_commitment.property]; decide)) ≠ aspis_core.field.M31.ZERO ∧
    (∀ i : Fin 10, (p.change_commitment.val[i.val]'(by rw [p.change_commitment.property]; exact i.isLt)).val < aspis_core.field.P.val) ∧
    (p.change_commitment.val[9]'(by rw [p.change_commitment.property]; decide)) ≠ aspis_core.field.M31.ZERO ∧
    p.fee_amount.val < 2 ^ 30 ∧
    ((p.fee_amount = 0#u32) ↔ (p.fee_payout_token_account = zero32))
  | .Withdrawal p =>
    p.pool ≠ zero32 ∧
    p.deployment_domain ≠ zero32 ∧
    p.asset_id.val < aspis_core.field.P.val ∧
    p.amount ≠ 0#u32 ∧
    p.amount.val < 2 ^ 30 ∧
    p.fee_amount.val < 2 ^ 30 ∧
    p.destination_token_account ≠ zero32 ∧
    (∀ i : Fin 10, (p.anchor_root.val[i.val]'(by rw [p.anchor_root.property]; exact i.isLt)).val < aspis_core.field.P.val) ∧
    (∀ i : Fin 10, (p.nullifier.val[i.val]'(by rw [p.nullifier.property]; exact i.isLt)).val < aspis_core.field.P.val) ∧
    (∀ i : Fin 10, (p.change_commitment.val[i.val]'(by rw [p.change_commitment.property]; exact i.isLt)).val < aspis_core.field.P.val) ∧
    (p.change_commitment.val[9]'(by rw [p.change_commitment.property]; decide)) ≠ aspis_core.field.M31.ZERO ∧
    ((p.fee_amount = 0#u32) ↔ (p.fee_payout_token_account = zero32))

private theorem arr_idx_pb {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < a.val.length) :
    Array.index_usize a i = Result.ok (a.val[i.val]'hi) := by
  simp [Array.index_usize, List.getElem?_eq_getElem hi]

private theorem arr_upd_pb {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (hi : i.val < a.val.length) :
    ∃ a' : Array α n, Array.update a i x = Result.ok a' ∧ a'.val = a.val.set i.val x :=
  ⟨Aeneas.Std.Array.set a i x,
    by simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hi], by simp⟩

private theorem digest_elems_val : POSEIDON24_DIGEST_ELEMS.val = 10 := by
  simp only [POSEIDON24_DIGEST_ELEMS]; rfl

private theorem tree_depth_val : TREE_DEPTH_24.val = 20 := by
  simp only [TREE_DEPTH_24]; rfl

private theorem digest_bytes_val : POSEIDON24_DIGEST_BYTES.val = 40 := by
  simp only [POSEIDON24_DIGEST_BYTES]; rfl

private theorem payment_bytes_val : PAYMENT_STATEMENT_24_BYTES.val = 316 := by
  simp only [PAYMENT_STATEMENT_24_BYTES]; rfl

private theorem value_limit_ok : aspis_statement.spend.VALUE_LIMIT = Result.ok (1073741824#u32) := by
  unfold aspis_statement.spend.VALUE_LIMIT
  change UScalar.shiftLeft_IScalar 1#u32 30#i32 = Result.ok 1073741824#u32
  unfold UScalar.shiftLeft_IScalar
  rw [ite_eq_left (by decide : (30#i32).val ≥ 0)]
  unfold UScalar.shiftLeft
  rw [ite_eq_left (by decide : (30#i32).val.toNat < UScalarTy.U32.numBits)]
  exact congrArg Result.ok (UScalar.val_eq_imp _ _ (by
    change ((1#u32).bv <<< 30).toNat = 1073741824; decide))

private theorem tree_state_bytes_ok : TREE_STATE_24_BYTES = Result.ok 848#usize := by
  unfold TREE_STATE_24_BYTES
  have htd : TREE_DEPTH_24 = 20#usize := UScalar.val_eq_imp _ _ tree_depth_val
  have hdb : POSEIDON24_DIGEST_BYTES = 40#usize := UScalar.val_eq_imp _ _ digest_bytes_val
  have htry : ∀ (n : ℕ) (c : Usize), n = c.val → UScalar.tryMk UScalarTy.Usize n = Result.ok c := by
    intro n c hnc
    unfold UScalar.tryMk UScalar.tryMkOpt
    have hcb : UScalar.check_bounds UScalarTy.Usize n = true := by
      have := c.bv.isLt; change c.val < 2 ^ System.Platform.numBits at this
      simp only [UScalar.check_bounds, decide_eq_true_eq]
      rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.numBits, hb] at this ⊢ <;> omega
    rw [dite_eq_left hcb]
    exact congrArg Result.ok (UScalar.val_eq_imp _ _ (by simp [hnc]))
  rw [htd, hdb]
  change (UScalar.tryMk .Usize (1 + 20) >>= fun i =>
    UScalar.tryMk .Usize (40 * i.val) >>= fun i1 =>
    UScalar.tryMk .Usize (8 + i1.val)) = Result.ok 848#usize
  refine (congrArg (· >>= _) (htry (1 + 20) 21#usize (by decide))).trans ?_
  refine (bind_ok (21#usize) _).trans ?_
  refine (congrArg (· >>= _) (htry (40 * (21#usize).val) 840#usize (by decide))).trans ?_
  refine (bind_ok (840#usize) _).trans ?_
  exact htry (8 + (840#usize).val) 848#usize (by decide)

private theorem arr_range_index_mut_ok {n : Usize} (out : Array U8 n) (a b : Usize)
    (hab : a.val ≤ b.val) (hbl : b.val ≤ n.val) :
    ∃ (sub : Slice U8) (back : Slice U8 → Array U8 n),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8)) out
        { start := a, «end» := b } = Result.ok (sub, back) ∧
      sub.val.length = b.val - a.val := by
  have hcond : a ≤ b ∧ b.val ≤ out.to_slice.length := by
    change a.val ≤ b.val ∧ b.val ≤ out.to_slice.val.length
    rw [Array.val_to_slice, out.property]; exact ⟨hab, hbl⟩
  unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
    core.slice.index.SliceIndexRangeUsizeSlice core.slice.index.Slice.index_mut
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut
  dsimp only
  simp only [ite_eq_left hcond]
  refine ⟨_, _, (bind_ok _ _), ?_⟩
  simp [List.slice, List.length_take, List.length_drop, out.property]; omega

private theorem copy_from_slice_ok_pb (s src : Slice U8) (hlen : s.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = Result.ok src := by
  unfold core.slice.Slice.copy_from_slice
  have h1 : s.len = src.len := UScalar.val_eq_imp _ _ hlen
  exact ite_eq_left h1

private theorem vec_extend_from_slice_ok (v : alloc.vec.Vec U8) (s : Slice U8)
    (h : v.val.length + s.val.length ≤ 2 ^ 30) :
    ∃ v' : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = Result.ok v' ∧
      v'.val = v.val ++ s.val := by
  have hmax : v.length + s.length ≤ Usize.max := by
    have := usize_max_ge_big (2 ^ 30) le_rfl
    change v.val.length + s.val.length ≤ Usize.max; omega
  have hclone : List.clone core.clone.CloneU8.clone s.val = Result.ok ⟨s.val, rfl⟩ := by
    unfold List.clone
    generalize s.val = l
    induction l with
    | nil => rfl
    | cons a t ih =>
      unfold List.mapM_with_length
      dsimp only
      rw [ih]
      refine (bind_ok (⟨t, rfl⟩ : { l' : List U8 // l'.length = t.length }) _).trans ?_
      exact (bind_ok a _).trans rfl
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left hmax, hclone]
  exact ⟨_, (bind_ok _ _), by simp⟩

private theorem vec_push_ok_pb (v : alloc.vec.Vec U8) (x : U8) (h : v.val.length < 2 ^ 30) :
    ∃ v' : alloc.vec.Vec U8, alloc.vec.Vec.push v x = Result.ok v' ∧ v'.val = v.val ++ [x] := by
  have hlt : v.length < Usize.max := by
    have := usize_max_ge_big (2 ^ 30) le_rfl
    change v.val.length < Usize.max; omega
  refine ⟨alloc.vec.Vec.from (v.val ++ [x]) (by simp; omega), ?_, by simp⟩
  unfold alloc.vec.Vec.push
  simp [hlt]

/-- Helper: `PartialEqArray.eq PartialEqU8 x y = Result.ok (decide (x = y))`. -/
private theorem partial_eq_array_u8 (x y : Array U8 32#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 x y = Result.ok (decide (x = y)) := by
  have hall : ∀ (l1 l2 : List U8), l1.length = l2.length →
      List.allM (fun (p : U8 × U8) => do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne p.1 p.2; Result.ok (decide (¬ b)))
        (List.zip l1 l2) = Result.ok (decide (l1 = l2)) := by
    intro l1; induction l1 with
    | nil =>
      intro l2 hlen
      cases l2 with
      | nil => exact rfl
      | cons _ _ => simp at hlen
    | cons a l1t ih =>
      intro l2 hlen
      cases l2 with
      | nil => simp at hlen
      | cons b l2t =>
        have hlen' : l1t.length = l2t.length := by simpa using hlen
        have hne_ab : liftFun2 core.cmp.impls.PartialEqU8.ne a b = Result.ok (decide (a ≠ b)) := by
          simp [core.cmp.impls.PartialEqU8.ne, liftFun2]
        simp only [List.zip_cons_cons, List.allM]
        rw [show (do let b_1 ← liftFun2 core.cmp.impls.PartialEqU8.ne a b; Result.ok (decide (¬ b_1 = true))) =
            Result.ok (decide (a = b)) by
          rw [hne_ab, bind_ok]
          by_cases hab : a = b <;> simp [hab]]
        refine (bind_ok (decide (a = b)) _).trans ?_
        by_cases hab : a = b
        · subst hab
          simp only [decide_true]
          rw [ih l2t hlen']; simp [List.cons.injEq]
        · simp [hab]; rfl
  unfold core.array.equality.PartialEqArray.eq
  have hlen : x.length = y.length := by
    change x.val.length = y.val.length; rw [x.property, y.property]
  rw [ite_eq_left hlen]
  have hres := hall x.val y.val (by rw [x.property, y.property])
  have heq : (x = y) ↔ (x.val = y.val) :=
    ⟨congrArg (fun a : Array U8 32#usize => a.val), Aeneas.Std.Array.ext x y⟩
  rw [show decide (x = y) = decide (x.val = y.val) from decide_eq_decide.mpr heq]
  exact hres

/-- Refinement of `digest24_canonical`: returns `true` whenever all 10 limbs are `< P`. -/
theorem digest24_canonical_ok (d : Array M31 10#usize)
    (hd : ∀ i : Fin 10, (d.val[i.val]'(by rw [d.property]; exact i.isLt)).val < aspis_core.field.P.val) :
    digest24_canonical d = Result.ok true := by
  have hloop : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = 10),
      digest24_canonical_loop d i = Result.ok true := by
    intro rem; induction rem with
    | zero =>
      intro i hi
      have hge : ¬ (i < POSEIDON24_DIGEST_ELEMS) := by
        change ¬ i.val < POSEIDON24_DIGEST_ELEMS.val; rw [digest_elems_val]; omega
      unfold digest24_canonical_loop; rw [loop]
      unfold digest24_canonical_loop.body
      rw [ite_eq_right hge]; exact bind_ok _ _
    | succ rem ih =>
      intro i hi
      have hilt : i.val < 10 := by omega
      have hlt : i < POSEIDON24_DIGEST_ELEMS := by
        change i.val < POSEIDON24_DIGEST_ELEMS.val; rw [digest_elems_val]; exact hilt
      have hidx := arr_idx_pb d i (by rw [d.property]; exact hilt)
      have hnot_ge : ¬ (d.val[i.val]'(by rw [d.property]; exact hilt) ≥ aspis_core.field.P) := by
        change ¬ (d.val[i.val]'(by rw [d.property]; exact hilt)).val ≥ aspis_core.field.P.val
        have := hd ⟨i.val, hilt⟩; exact not_le_of_gt this
      let i1 := Usize.wrapping_add i 1#usize
      have hi1 : i1.val = i.val + 1 := by
        unfold i1; rw [Usize.wrapping_add_val_eq, UScalar.size_def, show (1#usize).val = 1 from rfl]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      unfold digest24_canonical_loop; rw [loop]
      have hbd : digest24_canonical_loop.body d i = Result.ok (ControlFlow.cont i1) := by
        unfold digest24_canonical_loop.body
        rw [ite_eq_left hlt, hidx, bind_ok, ite_eq_right hnot_ge, bind_lift]
      rw [hbd, bind_ok]; exact ih i1 (by omega)
  unfold digest24_canonical; exact hloop 10 0#usize (by decide)

/-- `encode_digest24_canonical` always succeeds and returns a 40-byte array. -/
theorem encode_digest24_canonical_ok (d : Array M31 10#usize) :
    ∃ out : Array U8 40#usize, encode_digest24_canonical d = Result.ok out := by
  have hloop : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = 10) (out : Array U8 40#usize),
      ∃ out' : Array U8 40#usize, encode_digest24_canonical_loop d out i = Result.ok out' := by
    intro rem; induction rem with
    | zero =>
      intro i hi out
      have hge : ¬ (i < POSEIDON24_DIGEST_ELEMS) := by
        change ¬ i.val < POSEIDON24_DIGEST_ELEMS.val; rw [digest_elems_val]; omega
      refine ⟨out, ?_⟩
      unfold encode_digest24_canonical_loop; rw [loop]
      unfold encode_digest24_canonical_loop.body
      dsimp only
      rw [ite_eq_right hge]; exact bind_ok _ _
    | succ rem ih =>
      intro i hi out
      have hilt : i.val < 10 := by omega
      have hlt : i < POSEIDON24_DIGEST_ELEMS := by
        change i.val < POSEIDON24_DIGEST_ELEMS.val; rw [digest_elems_val]; exact hilt
      have hidx := arr_idx_pb d i (by rw [d.property]; exact hilt)
      let bs := core.num.U32.to_le_bytes (d.val[i.val]'(by rw [d.property]; exact hilt))
      have hbsl : bs.val.length = 4 := bs.property
      have h0 := arr_idx_pb bs 0#usize (by rw [hbsl]; change 0 < 4; decide)
      have h1 := arr_idx_pb bs 1#usize (by rw [hbsl]; change 1 < 4; decide)
      have h2 := arr_idx_pb bs 2#usize (by rw [hbsl]; change 2 < 4; decide)
      have h3 := arr_idx_pb bs 3#usize (by rw [hbsl]; change 3 < 4; decide)
      have h4i : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def, show (4#usize).val = 4 from rfl]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      have hu0 : (Usize.wrapping_mul 4#usize i).val < out.val.length := by
        rw [out.property, h4i]; change 4 * i.val < 40; omega
      have hu1 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize).val < 40 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, h4i, show (1#usize).val = 1 from rfl,
            Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))]; omega
      have hu2 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize).val < 40 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, h4i, show (2#usize).val = 2 from rfl,
            Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))]; omega
      have hu3 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize).val < 40 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, h4i, show (3#usize).val = 3 from rfl,
            Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))]; omega
      obtain ⟨o1, ho1, _⟩ := arr_upd_pb out _ _ hu0
      obtain ⟨o2, ho2, _⟩ := arr_upd_pb o1 _ _ (by rw [o1.property]; exact hu1)
      obtain ⟨o3, ho3, _⟩ := arr_upd_pb o2 _ _ (by rw [o2.property]; exact hu2)
      obtain ⟨o4, ho4, _⟩ := arr_upd_pb o3 _ _ (by rw [o3.property]; exact hu3)
      let i12 := Usize.wrapping_add i 1#usize
      have hi12 : i12.val = i.val + 1 := by
        unfold i12; rw [Usize.wrapping_add_val_eq, UScalar.size_def, show (1#usize).val = 1 from rfl]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      obtain ⟨out', hout'⟩ := ih i12 (by omega) o4
      refine ⟨out', ?_⟩
      unfold encode_digest24_canonical_loop; rw [loop]
      have hbd : encode_digest24_canonical_loop.body d out i = Result.ok (ControlFlow.cont (o4, i12)) := by
        unfold encode_digest24_canonical_loop.body
        rw [ite_eq_left hlt, hidx, bind_ok, bind_lift]
        rw [h0, bind_ok, bind_lift, ho1, bind_ok]
        rw [h1, bind_ok, bind_lift, bind_lift, ho2, bind_ok]
        rw [h2, bind_ok, bind_lift, bind_lift, ho3, bind_ok]
        rw [h3, bind_ok, bind_lift, bind_lift, ho4, bind_ok, bind_lift]
      dsimp only
      rw [hbd, bind_ok]; exact hout'
  unfold encode_digest24_canonical
  exact hloop 10 0#usize (by decide) (Array.repeat 40#usize 0#u8)

/-- `IncrementalMerkleTree24.encode` always succeeds and returns an 848-byte array. -/
theorem incremental_merkle_tree24_encode_ok (tree : IncrementalMerkleTree24) :
    ∃ out : Array U8 848#usize, IncrementalMerkleTree24.encode tree = Result.ok out := by
  have hloop : ∀ (rem : ℕ) (l : Usize) (_ : l.val + rem = 20) (out : Array U8 848#usize),
      ∃ out' : Array U8 848#usize,
        IncrementalMerkleTree24.encode_loop tree.frontier out l = Result.ok out' := by
    intro rem; induction rem with
    | zero =>
      intro l hl out
      have hge : ¬ (l < TREE_DEPTH_24) := by
        change ¬ l.val < TREE_DEPTH_24.val; rw [tree_depth_val]; omega
      refine ⟨out, ?_⟩
      unfold IncrementalMerkleTree24.encode_loop; rw [loop]
      unfold IncrementalMerkleTree24.encode_loop.body
      dsimp only
      rw [ite_eq_right hge]; exact bind_ok _ _
    | succ rem ih =>
      intro l hl out
      have hllt : l.val < 20 := by omega
      have hlt : l < TREE_DEPTH_24 := by
        change l.val < TREE_DEPTH_24.val; rw [tree_depth_val]; exact hllt
      let i := Usize.wrapping_mul 40#usize l
      let s := Usize.wrapping_add 48#usize i
      let i1 := Usize.wrapping_add s 40#usize
      have hi : i.val = 40 * l.val := by
        unfold i; rw [Usize.wrapping_mul_val_eq, UScalar.size_def, show (40#usize).val = 40 from rfl]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      have hs : s.val = 48 + 40 * l.val := by
        unfold s; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hi, show (48#usize).val = 48 from rfl]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      have hi1 : i1.val = 88 + 40 * l.val := by
        unfold i1; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hs, show (40#usize).val = 40 from rfl]
        have hlt_pow := usize_lt_pow_big (88 + 40 * l.val) (by omega)
        have heq_add : 48 + 40 * l.val + 40 = 88 + 40 * l.val := by omega
        rw [heq_add]; exact Nat.mod_eq_of_lt hlt_pow
      obtain ⟨sub, back, hmut, hsub_l⟩ := arr_range_index_mut_ok out s i1 (by omega) (by change i1.val ≤ 848; omega)
      have hidx := arr_idx_pb tree.frontier l (by rw [tree.frontier.property]; exact hllt)
      obtain ⟨enc, henc⟩ := encode_digest24_canonical_ok (tree.frontier.val[l.val]'(by rw [tree.frontier.property]; exact hllt))
      have hcopy := copy_from_slice_ok_pb sub (Array.to_slice enc) (by rw [hsub_l, Array.val_to_slice, enc.property]; change i1.val - s.val = 40; omega)
      let l1 := Usize.wrapping_add l 1#usize
      have hl1 : l1.val = l.val + 1 := by
        unfold l1; rw [Usize.wrapping_add_val_eq, UScalar.size_def, show (1#usize).val = 1 from rfl]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      obtain ⟨out', hout'⟩ := ih l1 (by omega) (back (Array.to_slice enc))
      refine ⟨out', ?_⟩
      unfold IncrementalMerkleTree24.encode_loop; rw [loop]
      have hbd : IncrementalMerkleTree24.encode_loop.body tree.frontier out l =
          Result.ok (ControlFlow.cont (back (Array.to_slice enc), l1)) := by
        unfold IncrementalMerkleTree24.encode_loop.body
        rw [ite_eq_left hlt, bind_lift, bind_lift, bind_lift, hmut, prod_bind_ok,
            hidx, bind_ok, henc, bind_ok, bind_lift, hcopy, bind_ok, bind_lift]
      dsimp only
      rw [hbd, bind_ok]; exact hout'
  unfold IncrementalMerkleTree24.encode
  dsimp only
  obtain ⟨s0, b0, hm0, hs0⟩ := arr_range_index_mut_ok (Array.repeat 848#usize 0#u8) 0#usize 8#usize (by decide) (by decide)
  have hc0 := copy_from_slice_ok_pb s0 (Array.to_slice (core.num.U64.to_le_bytes tree.next_leaf_index))
    (by rw [hs0, Array.val_to_slice, (core.num.U64.to_le_bytes tree.next_leaf_index).property]; decide)
  let out1 := b0 (Array.to_slice (core.num.U64.to_le_bytes tree.next_leaf_index))
  obtain ⟨s1, b1, hm1, hs1⟩ := arr_range_index_mut_ok out1 8#usize 48#usize (by decide) (by decide)
  obtain ⟨root_enc, hroot_enc⟩ := encode_digest24_canonical_ok tree.root
  have hc1 := copy_from_slice_ok_pb s1 (Array.to_slice root_enc)
    (by rw [hs1, Array.val_to_slice, root_enc.property]; decide)
  rw [hm0, prod_bind_ok, bind_lift, bind_lift, hc0, bind_ok, hm1, prod_bind_ok,
      hroot_enc, bind_ok, bind_lift, hc1, bind_ok]
  exact hloop 20 0#usize (by decide) _

/-- `PaymentPublic24.validate` returns `Ok ()` under `PaymentPublic24Valid`. -/
theorem payment_public24_validate_ok (pub : PaymentPublic24) (hv : PaymentPublic24Valid pub) :
    PaymentPublic24.validate pub = Result.ok (core.result.Result.Ok ()) := by
  have hm31_eq : ∀ (a b : M31), M31.Insts.CoreCmpPartialEqM31.eq a b = Result.ok (decide (a = b)) := by
    intro a b
    unfold M31.Insts.CoreCmpPartialEqM31.eq
    rfl
  cases pub with
  | PrivateTransfer p =>
    obtain ⟨hpool, hdom, hasset, hanc, hnul, hrec, hrec9, hchg, hchg9, hfee, hfzero⟩ := hv
    unfold PaymentPublic24.validate
    dsimp only
    have hp_f : decide (p.pool = Array.repeat 32#usize 0#u8) = false := decide_eq_false hpool
    have hd_f : decide (p.deployment_domain = Array.repeat 32#usize 0#u8) = false := decide_eq_false hdom
    have ha_ng : ¬ (p.asset_id ≥ aspis_core.field.P) := not_le_of_gt hasset
    have hf_ng : ¬ (p.fee_amount ≥ 1073741824#u32) := by
      change ¬ p.fee_amount.val ≥ 1073741824; omega
    have hf_eq : (decide (p.fee_amount = 0#u32)) = decide (p.fee_payout_token_account = Array.repeat 32#usize 0#u8) :=
      decide_eq_decide.mpr hfzero
    have hr9_f : decide ((p.recipient_commitment.val[(9#usize).val]'(by rw [p.recipient_commitment.property]; decide)) = aspis_core.field.M31.ZERO) = false :=
      decide_eq_false hrec9
    have hc9_f : decide ((p.change_commitment.val[(9#usize).val]'(by rw [p.change_commitment.property]; decide)) = aspis_core.field.M31.ZERO) = false :=
      decide_eq_false hchg9
    rw [partial_eq_array_u8, bind_ok, hp_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [partial_eq_array_u8, bind_ok, hd_f]; simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right ha_ng]
    rw [digest24_canonical_ok p.anchor_root hanc, bind_ok]; simp only [↓reduceIte]
    rw [digest24_canonical_ok p.nullifier hnul, bind_ok]; simp only [↓reduceIte]
    rw [digest24_canonical_ok p.recipient_commitment hrec, bind_ok]; simp only [↓reduceIte]
    rw [arr_idx_pb p.recipient_commitment 9#usize (by rw [p.recipient_commitment.property]; decide), bind_ok,
        hm31_eq, bind_ok, hr9_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [digest24_canonical_ok p.change_commitment hchg, bind_ok]; simp only [↓reduceIte]
    rw [arr_idx_pb p.change_commitment 9#usize (by rw [p.change_commitment.property]; decide), bind_ok,
        hm31_eq, bind_ok, hc9_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [value_limit_ok, bind_ok, ite_eq_right hf_ng, partial_eq_array_u8, bind_ok, ← hf_eq]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  | Withdrawal p =>
    obtain ⟨hpool, hdom, hasset, hanz, hamt, hfee, hdest, hanc, hnul, hchg, hchg9, hfzero⟩ := hv
    unfold PaymentPublic24.validate
    dsimp only
    have hp_f : decide (p.pool = Array.repeat 32#usize 0#u8) = false := decide_eq_false hpool
    have hd_f : decide (p.deployment_domain = Array.repeat 32#usize 0#u8) = false := decide_eq_false hdom
    have hdest_f : decide (p.destination_token_account = Array.repeat 32#usize 0#u8) = false := decide_eq_false hdest
    have ha_ng : ¬ (p.asset_id ≥ aspis_core.field.P) := not_le_of_gt hasset
    have hamt_ng : ¬ (p.amount ≥ 1073741824#u32) := by
      change ¬ p.amount.val ≥ 1073741824; omega
    have hf_ng : ¬ (p.fee_amount ≥ 1073741824#u32) := by
      change ¬ p.fee_amount.val ≥ 1073741824; omega
    have hf_eq : (decide (p.fee_amount = 0#u32)) = decide (p.fee_payout_token_account = Array.repeat 32#usize 0#u8) :=
      decide_eq_decide.mpr hfzero
    have hc9_f : decide ((p.change_commitment.val[(9#usize).val]'(by rw [p.change_commitment.property]; decide)) = aspis_core.field.M31.ZERO) = false :=
      decide_eq_false hchg9
    rw [partial_eq_array_u8, bind_ok, hp_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [partial_eq_array_u8, bind_ok, hd_f]; simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right ha_ng, ite_eq_right hanz]
    rw [value_limit_ok, bind_ok, ite_eq_right hamt_ng, partial_eq_array_u8, bind_ok, hdest_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [digest24_canonical_ok p.anchor_root hanc, bind_ok]; simp only [↓reduceIte]
    rw [digest24_canonical_ok p.nullifier hnul, bind_ok]; simp only [↓reduceIte]
    rw [digest24_canonical_ok p.change_commitment hchg, bind_ok]; simp only [↓reduceIte]
    rw [arr_idx_pb p.change_commitment 9#usize (by rw [p.change_commitment.property]; decide), bind_ok,
        hm31_eq, bind_ok, hc9_f]; simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hf_ng]
    rw [partial_eq_array_u8, bind_ok, ← hf_eq]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-- `PaymentPublic24.encode` succeeds and produces a 316-byte array under `PaymentPublic24Valid`. -/
theorem payment_public24_encode_ok (pub : PaymentPublic24) (hv : PaymentPublic24Valid pub) :
    ∃ out : Array U8 316#usize, PaymentPublic24.encode pub = Result.ok (core.result.Result.Ok out) := by
  have hval := payment_public24_validate_ok pub hv
  unfold PaymentPublic24.encode
  rw [hval, bind_ok]
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ()) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue ()) from rfl, bind_ok]
  dsimp only
  cases pub with
  | PrivateTransfer p =>
    obtain ⟨s0, b0, hm0, hs0⟩ := arr_range_index_mut_ok (Array.repeat 316#usize 0#u8) 0#usize 8#usize (by decide) (by decide)
    have hc0 := copy_from_slice_ok_pb s0 (Array.to_slice MAGIC_TRANSFER_24) (by rw [hs0, Array.val_to_slice, MAGIC_TRANSFER_24.property]; decide)
    obtain ⟨s1, b1, hm1, hs1⟩ := arr_range_index_mut_ok (b0 _) 8#usize 40#usize (by decide) (by decide)
    have hc1 := copy_from_slice_ok_pb s1 (Array.to_slice p.pool) (by rw [hs1, Array.val_to_slice, p.pool.property]; decide)
    obtain ⟨s2, b2, hm2, hs2⟩ := arr_range_index_mut_ok (b1 _) 40#usize 72#usize (by decide) (by decide)
    have hc2 := copy_from_slice_ok_pb s2 (Array.to_slice p.deployment_domain) (by rw [hs2, Array.val_to_slice, p.deployment_domain.property]; decide)
    obtain ⟨s3, b3, hm3, hs3⟩ := arr_range_index_mut_ok (b2 _) 72#usize 80#usize (by decide) (by decide)
    have hc3 := copy_from_slice_ok_pb s3 (Array.to_slice (core.num.U64.to_le_bytes p.anchor_sequence)) (by rw [hs3, Array.val_to_slice, (core.num.U64.to_le_bytes p.anchor_sequence).property]; decide)
    obtain ⟨s4, b4, hm4, hs4⟩ := arr_range_index_mut_ok (b3 _) 80#usize 84#usize (by decide) (by decide)
    have hc4 := copy_from_slice_ok_pb s4 (Array.to_slice (core.num.U32.to_le_bytes p.asset_id)) (by rw [hs4, Array.val_to_slice, (core.num.U32.to_le_bytes p.asset_id).property]; decide)
    obtain ⟨a2, ha2⟩ := encode_digest24_canonical_ok p.anchor_root
    obtain ⟨s5, b5, hm5, hs5⟩ := arr_range_index_mut_ok (b4 _) 84#usize 124#usize (by decide) (by decide)
    have hc5 := copy_from_slice_ok_pb s5 (Array.to_slice a2) (by rw [hs5, Array.val_to_slice, a2.property]; decide)
    obtain ⟨a3, ha3⟩ := encode_digest24_canonical_ok p.nullifier
    obtain ⟨s6, b6, hm6, hs6⟩ := arr_range_index_mut_ok (b5 _) 124#usize 164#usize (by decide) (by decide)
    have hc6 := copy_from_slice_ok_pb s6 (Array.to_slice a3) (by rw [hs6, Array.val_to_slice, a3.property]; decide)
    obtain ⟨a4, ha4⟩ := encode_digest24_canonical_ok p.recipient_commitment
    obtain ⟨s7, b7, hm7, hs7⟩ := arr_range_index_mut_ok (b6 _) 164#usize 204#usize (by decide) (by decide)
    have hc7 := copy_from_slice_ok_pb s7 (Array.to_slice a4) (by rw [hs7, Array.val_to_slice, a4.property]; decide)
    obtain ⟨a5, ha5⟩ := encode_digest24_canonical_ok p.change_commitment
    obtain ⟨s8, b8, hm8, hs8⟩ := arr_range_index_mut_ok (b7 _) 204#usize 244#usize (by decide) (by decide)
    have hc8 := copy_from_slice_ok_pb s8 (Array.to_slice a5) (by rw [hs8, Array.val_to_slice, a5.property]; decide)
    obtain ⟨s9, b9, hm9, hs9⟩ := arr_range_index_mut_ok (b8 _) 244#usize 248#usize (by decide) (by decide)
    have hc9 := copy_from_slice_ok_pb s9 (Array.to_slice (core.num.U32.to_le_bytes p.fee_amount)) (by rw [hs9, Array.val_to_slice, (core.num.U32.to_le_bytes p.fee_amount).property]; decide)
    obtain ⟨s10, b10, hm10, hs10⟩ := arr_range_index_mut_ok (b9 _) 248#usize 280#usize (by decide) (by decide)
    have hc10 := copy_from_slice_ok_pb s10 (Array.to_slice p.fee_payout_token_account) (by rw [hs10, Array.val_to_slice, p.fee_payout_token_account.property]; decide)
    obtain ⟨s11, b11, hm11, hs11⟩ := arr_range_index_mut_ok (b10 _) 280#usize 312#usize (by decide) (by decide)
    have hc11 := copy_from_slice_ok_pb s11 (Array.to_slice p.delivery_digest) (by rw [hs11, Array.val_to_slice, p.delivery_digest.property]; decide)
    refine ⟨b11 (Array.to_slice p.delivery_digest), ?_⟩
    dsimp only
    rw [hm0, prod_bind_ok, bind_lift, hc0, bind_ok,
        hm1, prod_bind_ok, bind_lift, hc1, bind_ok,
        hm2, prod_bind_ok, bind_lift, hc2, bind_ok,
        hm3, prod_bind_ok, bind_lift, bind_lift, hc3, bind_ok,
        hm4, prod_bind_ok, bind_lift, bind_lift, hc4, bind_ok,
        hm5, prod_bind_ok, ha2, bind_ok, bind_lift, hc5, bind_ok,
        hm6, prod_bind_ok, ha3, bind_ok, bind_lift, hc6, bind_ok,
        hm7, prod_bind_ok, ha4, bind_ok, bind_lift, hc7, bind_ok,
        hm8, prod_bind_ok, ha5, bind_ok, bind_lift, hc8, bind_ok,
        hm9, prod_bind_ok, bind_lift, bind_lift, hc9, bind_ok,
        hm10, prod_bind_ok, bind_lift, hc10, bind_ok,
        hm11, prod_bind_ok, bind_lift, hc11, bind_ok]
  | Withdrawal p =>
    obtain ⟨s0, b0, hm0, hs0⟩ := arr_range_index_mut_ok (Array.repeat 316#usize 0#u8) 0#usize 8#usize (by decide) (by decide)
    have hc0 := copy_from_slice_ok_pb s0 (Array.to_slice MAGIC_WITHDRAWAL_24) (by rw [hs0, Array.val_to_slice, MAGIC_WITHDRAWAL_24.property]; decide)
    obtain ⟨s1, b1, hm1, hs1⟩ := arr_range_index_mut_ok (b0 _) 8#usize 40#usize (by decide) (by decide)
    have hc1 := copy_from_slice_ok_pb s1 (Array.to_slice p.pool) (by rw [hs1, Array.val_to_slice, p.pool.property]; decide)
    obtain ⟨s2, b2, hm2, hs2⟩ := arr_range_index_mut_ok (b1 _) 40#usize 72#usize (by decide) (by decide)
    have hc2 := copy_from_slice_ok_pb s2 (Array.to_slice p.deployment_domain) (by rw [hs2, Array.val_to_slice, p.deployment_domain.property]; decide)
    obtain ⟨s3, b3, hm3, hs3⟩ := arr_range_index_mut_ok (b2 _) 72#usize 80#usize (by decide) (by decide)
    have hc3 := copy_from_slice_ok_pb s3 (Array.to_slice (core.num.U64.to_le_bytes p.anchor_sequence)) (by rw [hs3, Array.val_to_slice, (core.num.U64.to_le_bytes p.anchor_sequence).property]; decide)
    obtain ⟨s4, b4, hm4, hs4⟩ := arr_range_index_mut_ok (b3 _) 80#usize 84#usize (by decide) (by decide)
    have hc4 := copy_from_slice_ok_pb s4 (Array.to_slice (core.num.U32.to_le_bytes p.asset_id)) (by rw [hs4, Array.val_to_slice, (core.num.U32.to_le_bytes p.asset_id).property]; decide)
    obtain ⟨a2, ha2⟩ := encode_digest24_canonical_ok p.anchor_root
    obtain ⟨s5, b5, hm5, hs5⟩ := arr_range_index_mut_ok (b4 _) 84#usize 124#usize (by decide) (by decide)
    have hc5 := copy_from_slice_ok_pb s5 (Array.to_slice a2) (by rw [hs5, Array.val_to_slice, a2.property]; decide)
    obtain ⟨a3, ha3⟩ := encode_digest24_canonical_ok p.nullifier
    obtain ⟨s6, b6, hm6, hs6⟩ := arr_range_index_mut_ok (b5 _) 124#usize 164#usize (by decide) (by decide)
    have hc6 := copy_from_slice_ok_pb s6 (Array.to_slice a3) (by rw [hs6, Array.val_to_slice, a3.property]; decide)
    obtain ⟨s7, b7, hm7, hs7⟩ := arr_range_index_mut_ok (b6 _) 164#usize 168#usize (by decide) (by decide)
    have hc7 := copy_from_slice_ok_pb s7 (Array.to_slice (core.num.U32.to_le_bytes p.amount)) (by rw [hs7, Array.val_to_slice, (core.num.U32.to_le_bytes p.amount).property]; decide)
    obtain ⟨s8, b8, hm8, hs8⟩ := arr_range_index_mut_ok (b7 _) 168#usize 200#usize (by decide) (by decide)
    have hc8 := copy_from_slice_ok_pb s8 (Array.to_slice p.destination_token_account) (by rw [hs8, Array.val_to_slice, p.destination_token_account.property]; decide)
    obtain ⟨a5, ha5⟩ := encode_digest24_canonical_ok p.change_commitment
    obtain ⟨s9, b9, hm9, hs9⟩ := arr_range_index_mut_ok (b8 _) 204#usize 244#usize (by decide) (by decide)
    have hc9 := copy_from_slice_ok_pb s9 (Array.to_slice a5) (by rw [hs9, Array.val_to_slice, a5.property]; decide)
    obtain ⟨s10, b10, hm10, hs10⟩ := arr_range_index_mut_ok (b9 _) 244#usize 248#usize (by decide) (by decide)
    have hc10 := copy_from_slice_ok_pb s10 (Array.to_slice (core.num.U32.to_le_bytes p.fee_amount)) (by rw [hs10, Array.val_to_slice, (core.num.U32.to_le_bytes p.fee_amount).property]; decide)
    obtain ⟨s11, b11, hm11, hs11⟩ := arr_range_index_mut_ok (b10 _) 248#usize 280#usize (by decide) (by decide)
    have hc11 := copy_from_slice_ok_pb s11 (Array.to_slice p.fee_payout_token_account) (by rw [hs11, Array.val_to_slice, p.fee_payout_token_account.property]; decide)
    obtain ⟨s12, b12, hm12, hs12⟩ := arr_range_index_mut_ok (b11 _) 280#usize 312#usize (by decide) (by decide)
    have hc12 := copy_from_slice_ok_pb s12 (Array.to_slice p.delivery_digest) (by rw [hs12, Array.val_to_slice, p.delivery_digest.property]; decide)
    refine ⟨b12 (Array.to_slice p.delivery_digest), ?_⟩
    dsimp only
    rw [hm0, prod_bind_ok, bind_lift, hc0, bind_ok,
        hm1, prod_bind_ok, bind_lift, hc1, bind_ok,
        hm2, prod_bind_ok, bind_lift, hc2, bind_ok,
        hm3, prod_bind_ok, bind_lift, bind_lift, hc3, bind_ok,
        hm4, prod_bind_ok, bind_lift, bind_lift, hc4, bind_ok,
        hm5, prod_bind_ok, ha2, bind_ok, bind_lift, hc5, bind_ok,
        hm6, prod_bind_ok, ha3, bind_ok, bind_lift, hc6, bind_ok,
        hm7, prod_bind_ok, bind_lift, bind_lift, hc7, bind_ok,
        hm8, prod_bind_ok, bind_lift, hc8, bind_ok,
        hm9, prod_bind_ok, ha5, bind_ok, bind_lift, hc9, bind_ok,
        hm10, prod_bind_ok, bind_lift, bind_lift, hc10, bind_ok,
        hm11, prod_bind_ok, bind_lift, hc11, bind_ok,
        hm12, prod_bind_ok, bind_lift, hc12, bind_ok]

/-- **Headline `encode_public_bytes` refinement** (discharges `hpub` in `AttemptRefine.lean`):
under `PaymentPublic24Valid pub.payment`, `PairForestTerminalStatement24.encode_public_bytes pub`
succeeds and returns a `2,037`-byte vector. -/
theorem encode_public_bytes_ok (pub : PairForestTerminalStatement24)
    (hv : PaymentPublic24Valid pub.payment) :
    ∃ out : alloc.vec.Vec U8,
      PairForestTerminalStatement24.encode_public_bytes pub =
        Result.ok (core.result.Result.Ok out) ∧
      out.val.length = 2037 := by
  obtain ⟨pay_enc, hpay⟩ := payment_public24_encode_ok pub.payment hv
  obtain ⟨live_enc, hlive⟩ := incremental_merkle_tree24_encode_ok
    { next_leaf_index := pub.transition.live_snapshot.next_pair_index,
      root := pub.transition.live_snapshot.current_root,
      frontier := pub.transition.live_snapshot.frontier }
  obtain ⟨after_enc, hafter⟩ := incremental_merkle_tree24_encode_ok
    { next_leaf_index := pub.transition.candidate_afterstate.next_pair_index,
      root := pub.transition.candidate_afterstate.next_root,
      frontier := pub.transition.candidate_afterstate.next_frontier }
  obtain ⟨o1, ho1, h1l⟩ := vec_extend_from_slice_ok (alloc.vec.Vec.with_capacity U8 _)
    (Array.to_slice (Array.make 8#usize [65#u8, 83#u8, 70#u8, 50#u8, 52#u8, 86#u8, 48#u8, 49#u8]))
    (by simp [alloc.vec.Vec.with_capacity, Array.val_to_slice])
  have h1l' : o1.val.length = 8 := by rw [h1l]; simp [alloc.vec.Vec.with_capacity, Array.val_to_slice]
  obtain ⟨o2, ho2, h2l⟩ := vec_extend_from_slice_ok o1 (Array.to_slice pay_enc)
    (by rw [h1l', Array.val_to_slice, pay_enc.property]; change 8 + 316 ≤ 2 ^ 30; decide)
  have h2l' : o2.val.length = 324 := by rw [h2l, List.length_append, h1l', Array.val_to_slice, pay_enc.property]; decide
  obtain ⟨o3, ho3, h3l⟩ := vec_push_ok_pb o2 pub.transition.output_lane (by rw [h2l']; decide)
  have h3l' : o3.val.length = 325 := by rw [h3l, List.length_append, List.length_singleton, h2l']
  obtain ⟨o4, ho4, h4l⟩ := vec_extend_from_slice_ok o3 (Array.to_slice (core.num.U64.to_le_bytes pub.transition.checkpoint_sequence))
    (by rw [h3l', Array.val_to_slice, (core.num.U64.to_le_bytes pub.transition.checkpoint_sequence).property]; change 325 + 8 ≤ 2 ^ 30; decide)
  have h4l' : o4.val.length = 333 := by rw [h4l, List.length_append, h3l', Array.val_to_slice, (core.num.U64.to_le_bytes pub.transition.checkpoint_sequence).property]; decide
  obtain ⟨o5, ho5, h5l⟩ := vec_extend_from_slice_ok o4 (Array.to_slice (core.num.U64.to_le_bytes pub.transition.live_snapshot.sequence))
    (by rw [h4l', Array.val_to_slice, (core.num.U64.to_le_bytes pub.transition.live_snapshot.sequence).property]; change 333 + 8 ≤ 2 ^ 30; decide)
  have h5l' : o5.val.length = 341 := by rw [h5l, List.length_append, h4l', Array.val_to_slice, (core.num.U64.to_le_bytes pub.transition.live_snapshot.sequence).property]; decide
  obtain ⟨o6, ho6, h6l⟩ := vec_extend_from_slice_ok o5 (Array.to_slice live_enc)
    (by rw [h5l', Array.val_to_slice, live_enc.property]; change 341 + 848 ≤ 2 ^ 30; decide)
  have h6l' : o6.val.length = 1189 := by rw [h6l, List.length_append, h5l', Array.val_to_slice, live_enc.property]; decide
  obtain ⟨o7, ho7, h7l⟩ := vec_extend_from_slice_ok o6 (Array.to_slice after_enc)
    (by rw [h6l', Array.val_to_slice, after_enc.property]; change 1189 + 848 ≤ 2 ^ 30; decide)
  have h7l' : o7.val.length = 2037 := by rw [h7l, List.length_append, h6l', Array.val_to_slice, after_enc.property]; decide
  refine ⟨o7, ?_, h7l'⟩
  unfold PairForestTerminalStatement24.encode_public_bytes PairVerifiedAfterstate24.encode
  rw [hpay, bind_ok]
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok pay_enc) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue pay_enc) from rfl, bind_ok]
  dsimp only
  rw [hlive, bind_ok, hafter, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift,
      tree_state_bytes_ok, bind_ok, bind_lift, bind_lift, bind_lift]
  have hcap : (((((Usize.wrapping_add 8#usize PAYMENT_STATEMENT_24_BYTES).wrapping_add 1#usize).wrapping_add
      8#usize).wrapping_add 8#usize).wrapping_add (Usize.wrapping_mul 2#usize 848#usize)) = 2037#usize := by
    apply UScalar.val_eq_imp
    simp only [Usize.wrapping_add_val_eq, Usize.wrapping_mul_val_eq, UScalar.size_def, payment_bytes_val,
      show (8#usize).val = 8 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl, show (848#usize).val = 848 from rfl]
    rcases System.Platform.numBits_eq with hb | hb <;>
      simp [UScalarTy.numBits, hb]
  rw [hcap, ho1, bind_ok, bind_lift, ho2, bind_ok, ho3, bind_ok, bind_lift, bind_lift,
      ho4, bind_ok, bind_lift, bind_lift, ho5, bind_ok, bind_lift, ho6, bind_ok,
      bind_lift, ho7, bind_ok]

#print axioms digest24_canonical_ok
#print axioms encode_digest24_canonical_ok
#print axioms incremental_merkle_tree24_encode_ok
#print axioms payment_public24_validate_ok
#print axioms payment_public24_encode_ok
#print axioms encode_public_bytes_ok

end
end V2.ProverRefine4
