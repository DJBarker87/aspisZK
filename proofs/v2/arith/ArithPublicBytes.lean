import PublicBytesRefine
import Selectors9
import B12P12Decoder
import ArithTerminal

noncomputable section

namespace V2.Coupling.Fifteen.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine4 V2.Prover8.Term
open V2.ZK3.Campaign.Seeded.Online
open aspis_core.field aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private theorem drop_append_right {α : Type} (l₁ l₂ : List α) (n : ℕ) (h : l₁.length ≤ n) :
    (l₁ ++ l₂).drop n = l₂.drop (n - l₁.length) := by
  rw [List.drop_append, List.drop_eq_nil_iff.mpr h, List.nil_append]

private theorem drop_append_left {α : Type} (l₁ l₂ : List α) (n : ℕ) (h : n ≤ l₁.length) :
    (l₁ ++ l₂).drop n = l₁.drop n ++ l₂ :=
  List.drop_append_of_le_length h

private theorem arr_idx_p {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < a.val.length) :
    Array.index_usize a i = Result.ok (a.val[i.val]'hi) := by
  simp [Array.index_usize, List.getElem?_eq_getElem hi]

private theorem arr_upd_p {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (hi : i.val < a.val.length) :
    ∃ a' : Array α n, Array.update a i x = Result.ok a' ∧ a'.val = a.val.set i.val x :=
  ⟨Aeneas.Std.Array.set a i x,
    by simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hi], by simp⟩

private theorem arr_range_index_mut_p {n : Usize} (out : Array U8 n) (a b : Usize)
    (hab : a.val ≤ b.val) (hbl : b.val ≤ n.val) :
    ∃ (sub : Slice U8) (back : Slice U8 → Array U8 n),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8)) out
        { start := a, «end» := b } = Result.ok (sub, back) ∧
      sub.val.length = b.val - a.val ∧
      ∀ s' : Slice U8, s'.val.length = b.val - a.val →
        (back s').val = out.val.take a.val ++ s'.val ++ out.val.drop b.val := by
  have hcond : a ≤ b ∧ b.val ≤ out.to_slice.length := by
    change a.val ≤ b.val ∧ b.val ≤ out.to_slice.val.length
    rw [Array.val_to_slice, out.property]; exact ⟨hab, hbl⟩
  unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
    core.slice.index.SliceIndexRangeUsizeSlice core.slice.index.Slice.index_mut
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut
  dsimp only
  simp only [ite_eq_left hcond]
  refine ⟨_, _, (bind_ok _ _), ?_, ?_⟩
  · simp [List.slice, List.length_take, List.length_drop, out.property]; omega
  · intro s' hs'
    simp only [Array.from_slice, Array.to_slice, List.setSlice!, Slice.from_val,
      out.property, hs']
    have hmin : min (b.val - a.val) (n.val - a.val) = b.val - a.val := Nat.min_eq_left (by omega)
    have hadd : a.val + (b.val - a.val) = b.val := by omega
    have hlen_eq : (out.val.take a.val ++ s'.val ++ out.val.drop b.val).length = n.val := by
      simp only [List.length_append, List.length_take, List.length_drop, out.property, hs']; omega
    simp only [hmin, hadd, List.take_of_length_le (by rw [hs']), List.append_assoc]
    have hlen_eq' : (out.val.take a.val ++ (s'.val ++ out.val.drop b.val)).length = n.val := by
      simpa only [List.append_assoc] using hlen_eq
    rw [dite_eq_left hlen_eq', Array.from_val]

private theorem copy_from_slice_p (s src : Slice U8) (hlen : s.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = Result.ok src := by
  unfold core.slice.Slice.copy_from_slice
  have h1 : s.len = src.len := UScalar.val_eq_imp _ _ hlen
  exact ite_eq_left h1

private theorem vec_extend_from_slice_p (v : alloc.vec.Vec U8) (s : Slice U8)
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

private theorem vec_push_p (v : alloc.vec.Vec U8) (x : U8) (h : v.val.length < 2 ^ 30) :
    ∃ v' : alloc.vec.Vec U8, alloc.vec.Vec.push v x = Result.ok v' ∧ v'.val = v.val ++ [x] := by
  have hlt : v.length < Usize.max := by
    have := usize_max_ge_big (2 ^ 30) le_rfl
    change v.val.length < Usize.max; omega
  refine ⟨alloc.vec.Vec.from (v.val ++ [x]) (by simp; omega), ?_, by simp⟩
  unfold alloc.vec.Vec.push
  simp [hlt]

private theorem partial_eq_array_u8_p (x y : Array U8 32#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 x y = Result.ok (decide (x = y)) := by
  have hall : ∀ (l1 l2 : List U8), l1.length = l2.length →
      List.allM (fun (p : U8 × U8) => do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne p.1 p.2; Result.ok (decide (¬ b)))
        (List.zip l1 l2) = Result.ok (decide (l1 = l2)) := by
    intro l1; induction l1 with
    | nil =>
      intro l2 hlen; cases l2 with | nil => exact rfl | cons _ _ => simp at hlen
    | cons a l1t ih =>
      intro l2 hlen; cases l2 with
      | nil => simp at hlen
      | cons b l2t =>
        have hlen' : l1t.length = l2t.length := by simpa using hlen
        have hne_ab : liftFun2 core.cmp.impls.PartialEqU8.ne a b = Result.ok (decide (a ≠ b)) := by
          simp [core.cmp.impls.PartialEqU8.ne, liftFun2]
        simp only [List.zip_cons_cons, List.allM]
        rw [show (do let b_1 ← liftFun2 core.cmp.impls.PartialEqU8.ne a b; Result.ok (decide (¬ b_1 = true))) =
            Result.ok (decide (a = b)) by
          rw [hne_ab, bind_ok]; by_cases hab : a = b <;> simp [hab]]
        refine (bind_ok (decide (a = b)) _).trans ?_
        by_cases hab : a = b
        · subst hab; simp only [decide_true]; rw [ih l2t hlen']; simp [List.cons.injEq]
        · simp [hab]; rfl
  unfold core.array.equality.PartialEqArray.eq
  have hlen : x.length = y.length := by change x.val.length = y.val.length; rw [x.property, y.property]
  rw [ite_eq_left hlen]
  have heq : (x = y) ↔ (x.val = y.val) :=
    ⟨congrArg (fun a : Array U8 32#usize => a.val), Aeneas.Std.Array.ext x y⟩
  rw [show decide (x = y) = decide (x.val = y.val) from decide_eq_decide.mpr heq]
  exact hall x.val y.val (by rw [x.property, y.property])

private theorem digest_elems_val_p : POSEIDON24_DIGEST_ELEMS.val = 10 := by
  simp only [POSEIDON24_DIGEST_ELEMS]; rfl

private theorem tree_depth_val_p : TREE_DEPTH_24.val = 20 := by
  simp only [TREE_DEPTH_24]; rfl

private theorem digest24_canonical_iff (d : Array M31 10#usize) :
    digest24_canonical d = Result.ok (decide (∀ i : Fin 10, (d.val[i.val]'(by rw [d.property]; exact i.isLt)).val < aspis_core.field.P.val)) := by
  have hloop : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = 10),
      digest24_canonical_loop d i =
        Result.ok (decide (∀ j : Fin 10, i.val ≤ j.val → (d.val[j.val]'(by rw [d.property]; exact j.isLt)).val < aspis_core.field.P.val)) := by
    intro rem; induction rem with
    | zero =>
      intro i hi
      have hge : ¬ (i < POSEIDON24_DIGEST_ELEMS) := by
        change ¬ i.val < POSEIDON24_DIGEST_ELEMS.val; rw [digest_elems_val_p]; omega
      unfold digest24_canonical_loop; rw [loop]; unfold digest24_canonical_loop.body
      rw [ite_eq_right hge, bind_ok]
      dsimp only
      congr 1; symm; exact decide_eq_true (fun j hj => by omega)
    | succ rem ih =>
      intro i hi
      have hilt : i.val < 10 := by omega
      have hlt : i < POSEIDON24_DIGEST_ELEMS := by
        change i.val < POSEIDON24_DIGEST_ELEMS.val; rw [digest_elems_val_p]; exact hilt
      have hidx := arr_idx_p d i (by rw [d.property]; exact hilt)
      unfold digest24_canonical_loop; rw [loop]; unfold digest24_canonical_loop.body
      rw [ite_eq_left hlt, hidx, bind_ok]
      by_cases hge : d.val[i.val]'(by rw [d.property]; exact hilt) ≥ aspis_core.field.P
      · rw [ite_eq_left hge, bind_ok]
        dsimp only
        congr 1; symm; apply decide_eq_false; intro hall
        have hlt_i := hall ⟨i.val, hilt⟩ le_rfl
        dsimp only at hlt_i
        change (d.val[i.val]'(by rw [d.property]; exact hilt)).val ≥ aspis_core.field.P.val at hge; omega
      · rw [ite_eq_right hge, bind_lift, bind_ok]
        dsimp only
        have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, show (1#usize).val = 1 from rfl]
          exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
        change digest24_canonical_loop d (Usize.wrapping_add i 1#usize) = _
        rw [ih (Usize.wrapping_add i 1#usize) (by omega)]
        congr 1; apply decide_eq_decide.mpr
        have hlt_i : (d.val[i.val]'(by rw [d.property]; exact hilt)).val < aspis_core.field.P.val := by
          change ¬ (d.val[i.val]'(by rw [d.property]; exact hilt)).val ≥ aspis_core.field.P.val at hge; omega
        constructor
        · intro h j hj
          by_cases heq : j.val = i.val
          · have : j = ⟨i.val, hilt⟩ := Fin.ext heq; rw [this]; exact hlt_i
          · exact h j (by omega)
        · intro h j hj; exact h j (by omega)
  unfold digest24_canonical
  rw [hloop 10 0#usize (by decide)]
  congr 1; apply decide_eq_decide.mpr; constructor
  · intro h j; exact h j (Nat.zero_le _)
  · intro h j _; exact h j

private theorem value_limit_p : aspis_statement.spend.VALUE_LIMIT = Result.ok 1073741824#u32 := by
  unfold aspis_statement.spend.VALUE_LIMIT
  change UScalar.shiftLeft_IScalar 1#u32 30#i32 = Result.ok 1073741824#u32
  unfold UScalar.shiftLeft_IScalar
  rw [ite_eq_left (by decide : (30#i32).val ≥ 0)]
  unfold UScalar.shiftLeft
  rw [ite_eq_left (by decide : (30#i32).val.toNat < UScalarTy.U32.numBits)]
  exact congrArg Result.ok (UScalar.val_eq_imp _ _ (by change ((1#u32).bv <<< 30).toNat = 1073741824; decide))

/-- Converse of `payment_public24_validate_ok`: if `PaymentPublic24.validate` returns `Ok ()`,
then `PaymentPublic24Valid` holds. -/
theorem payment_public24_valid_of_validate (p : PaymentPublic24)
    (h : p.validate = Result.ok (.Ok ())) : PaymentPublic24Valid p := by
  cases p with
  | PrivateTransfer p =>
    unfold PaymentPublic24.validate at h
    simp only [] at h
    rw [partial_eq_array_u8_p, bind_ok] at h
    by_cases h1 : p.pool = Array.repeat 32#usize 0#u8
    · rw [decide_eq_true h1] at h; simp at h
    simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte] at h
    rw [partial_eq_array_u8_p, bind_ok] at h
    by_cases h2 : p.deployment_domain = Array.repeat 32#usize 0#u8
    · rw [decide_eq_true h2] at h; simp at h
    simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h3 : p.asset_id ≥ aspis_core.field.P
    · rw [ite_eq_left h3] at h; simp at h
    rw [ite_eq_right h3] at h
    rw [digest24_canonical_iff, bind_ok] at h
    by_cases h4 : ∀ i : Fin 10, (p.anchor_root.val[i.val]'(by rw [p.anchor_root.property]; exact i.isLt)).val < aspis_core.field.P.val
    swap; · rw [decide_eq_false h4] at h; simp at h
    simp only [decide_eq_true h4, ↓reduceIte] at h
    rw [digest24_canonical_iff, bind_ok] at h
    by_cases h5 : ∀ i : Fin 10, (p.nullifier.val[i.val]'(by rw [p.nullifier.property]; exact i.isLt)).val < aspis_core.field.P.val
    swap; · rw [decide_eq_false h5] at h; simp at h
    simp only [decide_eq_true h5, ↓reduceIte] at h
    rw [digest24_canonical_iff, bind_ok] at h
    by_cases h6 : ∀ i : Fin 10, (p.recipient_commitment.val[i.val]'(by rw [p.recipient_commitment.property]; exact i.isLt)).val < aspis_core.field.P.val
    swap; · rw [decide_eq_false h6] at h; simp at h
    simp only [decide_eq_true h6, ↓reduceIte] at h
    rw [digest24_canonical_iff, bind_ok] at h
    by_cases h7 : ∀ i : Fin 10, (p.change_commitment.val[i.val]'(by rw [p.change_commitment.property]; exact i.isLt)).val < aspis_core.field.P.val
    swap; · rw [decide_eq_false h7] at h; simp at h
    simp only [decide_eq_true h7, ↓reduceIte] at h
    rw [value_limit_p, bind_ok] at h
    by_cases h8 : p.fee_amount ≥ 1073741824#u32
    · rw [ite_eq_left h8] at h; simp at h
    rw [ite_eq_right h8] at h
    rw [partial_eq_array_u8_p, bind_ok] at h
    have h9 : (p.fee_amount = 0#u32) ↔ (p.fee_payout_token_account = Array.repeat 32#usize 0#u8) := by
      by_cases hf : p.fee_amount = 0#u32 <;> by_cases hp : p.fee_payout_token_account = Array.repeat 32#usize 0#u8
      · exact ⟨fun _ => hp, fun _ => hf⟩
      · simp [hf, hp] at h
      · simp [hf, hp] at h
      · exact ⟨fun x => absurd x hf, fun x => absurd x hp⟩
    have h3' : p.asset_id.val < aspis_core.field.P.val := by
      change ¬ p.asset_id.val ≥ aspis_core.field.P.val at h3; omega
    have h8' : p.fee_amount.val < 2 ^ 30 := by
      change ¬ p.fee_amount.val ≥ 1073741824 at h8; omega
    exact ⟨h1, h2, h3', h4, h5, h6, h7, h8', h9⟩
  | Withdrawal p =>
    unfold PaymentPublic24.validate at h
    simp only [] at h
    rw [partial_eq_array_u8_p, bind_ok] at h
    by_cases h1 : p.pool = Array.repeat 32#usize 0#u8
    · rw [decide_eq_true h1] at h; simp at h
    simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte] at h
    rw [partial_eq_array_u8_p, bind_ok] at h
    by_cases h2 : p.deployment_domain = Array.repeat 32#usize 0#u8
    · rw [decide_eq_true h2] at h; simp at h
    simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h3 : p.asset_id ≥ aspis_core.field.P
    · rw [ite_eq_left h3] at h; simp at h
    rw [ite_eq_right h3] at h
    by_cases h4 : p.amount = 0#u32
    · rw [ite_eq_left h4] at h; simp at h
    rw [ite_eq_right h4] at h
    rw [value_limit_p, bind_ok] at h
    by_cases h5 : p.amount ≥ 1073741824#u32
    · rw [ite_eq_left h5] at h; simp at h
    rw [ite_eq_right h5] at h
    rw [partial_eq_array_u8_p, bind_ok] at h
    by_cases h6 : p.destination_token_account = Array.repeat 32#usize 0#u8
    · rw [decide_eq_true h6] at h; simp at h
    simp only [decide_eq_false h6, Bool.false_eq_true, ↓reduceIte] at h
    rw [digest24_canonical_iff, bind_ok] at h
    by_cases h7 : ∀ i : Fin 10, (p.anchor_root.val[i.val]'(by rw [p.anchor_root.property]; exact i.isLt)).val < aspis_core.field.P.val
    swap; · rw [decide_eq_false h7] at h; simp at h
    simp only [decide_eq_true h7, ↓reduceIte] at h
    rw [digest24_canonical_iff, bind_ok] at h
    by_cases h8 : ∀ i : Fin 10, (p.nullifier.val[i.val]'(by rw [p.nullifier.property]; exact i.isLt)).val < aspis_core.field.P.val
    swap; · rw [decide_eq_false h8] at h; simp at h
    simp only [decide_eq_true h8, ↓reduceIte] at h
    rw [digest24_canonical_iff, bind_ok] at h
    by_cases h9 : ∀ i : Fin 10, (p.change_commitment.val[i.val]'(by rw [p.change_commitment.property]; exact i.isLt)).val < aspis_core.field.P.val
    swap; · rw [decide_eq_false h9] at h; simp at h
    simp only [decide_eq_true h9, ↓reduceIte] at h
    by_cases h10 : p.fee_amount ≥ 1073741824#u32
    · rw [ite_eq_left h10] at h; simp at h
    rw [ite_eq_right h10] at h
    rw [partial_eq_array_u8_p, bind_ok] at h
    have h11 : (p.fee_amount = 0#u32) ↔ (p.fee_payout_token_account = Array.repeat 32#usize 0#u8) := by
      by_cases hf : p.fee_amount = 0#u32 <;> by_cases hp : p.fee_payout_token_account = Array.repeat 32#usize 0#u8
      · exact ⟨fun _ => hp, fun _ => hf⟩
      · simp [hf, hp] at h
      · simp [hf, hp] at h
      · exact ⟨fun x => absurd x hf, fun x => absurd x hp⟩
    have h3' : p.asset_id.val < aspis_core.field.P.val := by
      change ¬ p.asset_id.val ≥ aspis_core.field.P.val at h3; omega
    have h5' : p.amount.val < 2 ^ 30 := by
      change ¬ p.amount.val ≥ 1073741824 at h5; omega
    have h10' : p.fee_amount.val < 2 ^ 30 := by
      change ¬ p.fee_amount.val ≥ 1073741824 at h10; omega
    exact ⟨h1, h2, h3', h4, h5', h10', h6, h7, h8, h9, h11⟩

theorem payment_public24_valid_of_encode_public_bytes
    (pub : PairForestTerminalStatement24) (v : alloc.vec.Vec U8)
    (h : pub.encode_public_bytes = Result.ok (.Ok v)) :
    PaymentPublic24Valid pub.payment := by
  unfold PairForestTerminalStatement24.encode_public_bytes at h
  obtain ⟨r, hr, hrest⟩ := bind_result h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hrest
  | Ok _ =>
    unfold PaymentPublic24.encode at hr
    obtain ⟨rv, hrv, hrest2⟩ := bind_result hr
    cases rv with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hrest2
    | Ok u =>
      cases u
      exact payment_public24_valid_of_validate pub.payment hrv

/-! ### Exact byte content of `encode_digest24_canonical`, `IncrementalMerkleTree24.encode`,
`PaymentPublic24.encode`, and `PairForestTerminalStatement24.encode_public_bytes` -/

private theorem u64_to_le_bytes_p (x : U64) :
    ProverRefine2.bytes (core.num.U64.to_le_bytes x).val = Exchange.Strict.Run.u64 x.val :=
  u64_word_bytes x

private theorem le32_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : le32 a = le32 b) : a = b := by
  unfold le32 at h
  simp only [List.cons.injEq, and_true] at h
  have h0 : a % 256 = b % 256 := by simpa [UInt8.toNat_ofNat] using congrArg UInt8.toNat h.1
  have h1 : (a / 256) % 256 = (b / 256) % 256 := by simpa [UInt8.toNat_ofNat] using congrArg UInt8.toNat h.2.1
  have h2 : (a / 65536) % 256 = (b / 65536) % 256 := by simpa [UInt8.toNat_ofNat] using congrArg UInt8.toNat h.2.2.1
  have h3 : (a / 16777216) % 256 = (b / 16777216) % 256 := by simpa [UInt8.toNat_ofNat] using congrArg UInt8.toNat h.2.2.2
  omega

private theorem u64_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : Exchange.Strict.Run.u64 a = Exchange.Strict.Run.u64 b) : a = b := by
  unfold Exchange.Strict.Run.u64 at h
  have hlo : le32 a = le32 b := by
    have h1 := congrArg (List.take 4) h; simpa [le32] using h1
  have hhi : le32 (a / 2 ^ 32) = le32 (b / 2 ^ 32) := by
    have h1 := congrArg (List.drop 4) h; simpa [le32] using h1
  have hlo' : a % 2 ^ 32 = b % 2 ^ 32 := by
    apply le32_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    have hmod : ∀ n, le32 (n % 2 ^ 32) = le32 n := fun n => by
      unfold le32
      refine List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, rfl⟩⟩⟩⟩ <;>
        (apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp only [Nat.toUInt8, UInt8.ofNat, UInt8.toBitVec, BitVec.toNat_ofNat]; omega)
    rw [hmod, hmod]; exact hlo
  have hhi' : a / 2 ^ 32 = b / 2 ^ 32 := le32_inj (by omega) (by omega) hhi
  omega

private def encDigest (d : Array M31 10#usize) : Bytes :=
  (List.ofFn fun i : Fin 10 => le32 (d.val[i.val]'(by rw [d.property]; exact i.isLt)).val).flatten

private theorem encDigest_len (d : Array M31 10#usize) : (encDigest d).length = 40 := by
  unfold encDigest
  have h1 : ∀ {n : ℕ} (f : Fin n → Bytes), (∀ i, (f i).length = 4) → (List.ofFn f).flatten.length = 4 * n := by
    intro n; induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro f hf; rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf 0, ih _ (fun i => hf i.succ)]; omega
  exact (h1 _ (fun _ => by unfold le32; simp)).trans (by decide)

private theorem cut4_ofFn {m : ℕ} (g : Fin m → Bytes) (hg : ∀ j, (g j).length = 4) (j : Fin m) :
    (((List.ofFn g).flatten.drop (4 * j.val)).take 4) = g j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.mul_zero, List.drop_zero]
      rw [List.take_append_of_le_length (by rw [hg 0]), List.take_of_length_le (by rw [hg 0])]
    | succ j' =>
      simp only [Fin.val_succ, Nat.mul_add, Nat.mul_one]
      rw [show 4 * j'.val + 4 = 4 + 4 * j'.val by omega,
          drop_append_right _ _ _ (by rw [hg 0]; omega), hg 0, Nat.add_sub_cancel_left]
      exact ih (fun i => g i.succ) (fun i => hg i.succ) j'

private theorem digest_match_of_bytes (a : Array M31 10#usize) (d : Payment.Digest)
    (h : encDigest a = Exchange.Strict.Run.encodeWords d) :
    DigestM31Match a d := by
  intro k
  have hk_lt : k.val < a.val.length := by rw [a.property]; exact k.isLt
  have hslice := congrArg (fun l => (l.drop (4 * k.val)).take 4) h
  unfold encDigest Exchange.Strict.Run.encodeWords at hslice
  rw [cut4_ofFn _ (fun _ => by unfold le32; simp) k, cut4_ofFn _ (fun _ => by unfold le32; simp) k] at hslice
  have hval : (a.val[k.val]'hk_lt).val = (d k).val :=
    le32_inj (by have := (a.val[k.val]'hk_lt).hBounds; change _ < 2 ^ 32 at this; exact this)
      (by have hlt := (d k).val_lt; have hp : V2.Sound.p = 2147483647 := rfl; change _ < V2.Sound.p at hlt; omega) hslice
  have hcan : CanonM31 (a.val[k.val]'hk_lt) := by
    unfold CanonM31; rw [hval]; exact (d k).val_lt
  exact ⟨a.val[k.val]'hk_lt, List.getElem?_eq_getElem hk_lt, hcan, by
    unfold absM31; rw [hval]; exact ZMod.natCast_zmod_val (d k)⟩

private theorem encode_digest24_canonical_bytes (d : Array M31 10#usize) (out : Array U8 40#usize)
    (h : encode_digest24_canonical d = Result.ok out) :
    ProverRefine2.bytes out.val = encDigest d := by
  have hloop : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = 10) (acc : Array U8 40#usize)
      (_ : ∀ (j : Fin 10), j.val < i.val →
        ProverRefine2.bytes ((acc.val.drop (4 * j.val)).take 4) = le32 (d.val[j.val]'(by rw [d.property]; exact j.isLt)).val),
      ∃ out' : Array U8 40#usize,
        encode_digest24_canonical_loop d acc i = Result.ok out' ∧
        ∀ j : Fin 10, ProverRefine2.bytes ((out'.val.drop (4 * j.val)).take 4) =
          le32 (d.val[j.val]'(by rw [d.property]; exact j.isLt)).val := by
    intro rem; induction rem with
    | zero =>
      intro i hi acc hacc
      have hge : ¬ (i < POSEIDON24_DIGEST_ELEMS) := by
        change ¬ i.val < POSEIDON24_DIGEST_ELEMS.val; rw [digest_elems_val_p]; omega
      refine ⟨acc, ?_, fun j => hacc j (by omega)⟩
      unfold encode_digest24_canonical_loop; rw [loop]; unfold encode_digest24_canonical_loop.body
      dsimp only; rw [ite_eq_right hge, bind_ok]
    | succ rem ih =>
      intro i hi acc hacc
      have hilt : i.val < 10 := by omega
      have hlt : i < POSEIDON24_DIGEST_ELEMS := by
        change i.val < POSEIDON24_DIGEST_ELEMS.val; rw [digest_elems_val_p]; exact hilt
      have hidx := arr_idx_p d i (by rw [d.property]; exact hilt)
      let bs := core.num.U32.to_le_bytes (d.val[i.val]'(by rw [d.property]; exact hilt))
      have hbsl : bs.val.length = 4 := bs.property
      have h0 := arr_idx_p bs 0#usize (by rw [hbsl]; decide)
      have h1 := arr_idx_p bs 1#usize (by rw [hbsl]; decide)
      have h2 := arr_idx_p bs 2#usize (by rw [hbsl]; decide)
      have h3 := arr_idx_p bs 3#usize (by rw [hbsl]; decide)
      have h4i : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def, show (4#usize).val = 4 from rfl]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      have hu1 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize).val = 4 * i.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, h4i, show (1#usize).val = 1 from rfl]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      have hu2 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize).val = 4 * i.val + 2 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, h4i, show (2#usize).val = 2 from rfl]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      have hu3 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize).val = 4 * i.val + 3 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, h4i, show (3#usize).val = 3 from rfl]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      obtain ⟨o1, ho1, hv1⟩ := arr_upd_p acc _ _ (by rw [acc.property, h4i]; change 4 * i.val < 40; omega)
      obtain ⟨o2, ho2, hv2⟩ := arr_upd_p o1 _ _ (by rw [o1.property, hu1]; change 4 * i.val + 1 < 40; omega)
      obtain ⟨o3, ho3, hv3⟩ := arr_upd_p o2 _ _ (by rw [o2.property, hu2]; change 4 * i.val + 2 < 40; omega)
      obtain ⟨o4, ho4, hv4⟩ := arr_upd_p o3 _ _ (by rw [o3.property, hu3]; change 4 * i.val + 3 < 40; omega)
      have ho4_get : ∀ (k : ℕ) (hk : k < 40),
          o4.val[k]'(by rw [o4.property]; exact hk) =
            if k = 4 * i.val then bs.val[0]'(by rw [hbsl]; decide)
            else if k = 4 * i.val + 1 then bs.val[1]'(by rw [hbsl]; decide)
            else if k = 4 * i.val + 2 then bs.val[2]'(by rw [hbsl]; decide)
            else if k = 4 * i.val + 3 then bs.val[3]'(by rw [hbsl]; decide)
            else acc.val[k]'(by rw [acc.property]; exact hk) := by
        intro k hk
        simp only [hv4, hv3, hv2, hv1, h4i, hu1, hu2, hu3]
        by_cases c3 : 4 * i.val + 3 = k
        · subst c3
          rw [List.getElem_set_self]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
        · rw [List.getElem_set_ne c3]
          by_cases c2 : 4 * i.val + 2 = k
          · subst c2
            rw [List.getElem_set_self]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
          · rw [List.getElem_set_ne c2]
            by_cases c1 : 4 * i.val + 1 = k
            · subst c1
              rw [List.getElem_set_self]
              rw [ite_eq_right (by omega), ite_eq_left rfl]
            · rw [List.getElem_set_ne c1]
              by_cases c0 : 4 * i.val = k
              · subst c0
                rw [List.getElem_set_self, ite_eq_left rfl]
              · rw [List.getElem_set_ne c0]
                rw [ite_eq_right (Ne.symm c0), ite_eq_right (Ne.symm c1),
                    ite_eq_right (Ne.symm c2), ite_eq_right (Ne.symm c3)]
      let i12 := Usize.wrapping_add i 1#usize
      have hi12 : i12.val = i.val + 1 := by
        unfold i12; rw [Usize.wrapping_add_val_eq, UScalar.size_def, show (1#usize).val = 1 from rfl]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      have ho4_inv : ∀ j : Fin 10, j.val < i12.val →
          ProverRefine2.bytes ((o4.val.drop (4 * j.val)).take 4) =
            le32 (d.val[j.val]'(by rw [d.property]; exact j.isLt)).val := by
        intro j hj
        by_cases hji : j.val = i.val
        · have hsub : (o4.val.drop (4 * j.val)).take 4 = bs.val := by
            apply List.ext_getElem
            · rw [List.length_take, List.length_drop, o4.property, hbsl]; change min 4 (40 - 4 * j.val) = 4; omega
            · intro r hr1 hr2
              rw [List.getElem_take, List.getElem_drop]
              have hr4 : r < 4 := by rw [hbsl] at hr2; exact hr2
              have hget := ho4_get (4 * j.val + r) (by omega)
              rw [hget]; simp only [hji]
              interval_cases r <;> simp
          rw [hsub]
          have hwb := word_bytes (d.val[i.val]'(by rw [d.property]; exact hilt))
          simpa only [bs, hji] using hwb
        · have hsub : (o4.val.drop (4 * j.val)).take 4 = (acc.val.drop (4 * j.val)).take 4 := by
            apply List.ext_getElem
            · rw [List.length_take, List.length_drop, List.length_take, List.length_drop, o4.property, acc.property]
            · intro r hr1 _
              have hr4 : r < 4 := by
                rw [List.length_take, List.length_drop, o4.property] at hr1
                change r < min 4 (40 - 4 * j.val) at hr1; omega
              rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
              have hget := ho4_get (4 * j.val + r) (by omega)
              rw [hget]
              rw [ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [hsub]; exact hacc j (by omega)
      obtain ⟨out', hout', hinv'⟩ := ih i12 (by omega) o4 ho4_inv
      refine ⟨out', ?_, hinv'⟩
      unfold encode_digest24_canonical_loop; rw [loop]
      have hbd : encode_digest24_canonical_loop.body d acc i = Result.ok (ControlFlow.cont (o4, i12)) := by
        unfold encode_digest24_canonical_loop.body
        simp only [UScalar.ofNatCore_val_eq] at h0 h1 h2 h3
        rw [ite_eq_left hlt, hidx, bind_ok, bind_lift, h0, bind_ok, bind_lift, ho1, bind_ok,
            h1, bind_ok, bind_lift, bind_lift, ho2, bind_ok, h2, bind_ok, bind_lift, bind_lift, ho3, bind_ok,
            h3, bind_ok, bind_lift, bind_lift, ho4, bind_ok, bind_lift]
      dsimp only; rw [hbd, bind_ok]; exact hout'
  obtain ⟨out', hout', hinv⟩ := hloop 10 0#usize (by decide) (Array.repeat 40#usize 0#u8) (fun _ hj => absurd hj (by simp))
  unfold encode_digest24_canonical at h
  have heq : out = out' := Result.ok_injective (h.symm.trans hout')
  subst heq
  apply List.ext_getElem
  · rw [ProverRefine2.bytes, List.length_map, out.property, encDigest_len]; rfl
  · intro k hk1 hk2
    have hk40 : k < 40 := by rw [ProverRefine2.bytes, List.length_map, out.property] at hk1; exact hk1
    let j : Fin 10 := ⟨k / 4, by omega⟩
    let r : ℕ := k % 4
    have hinv_j := hinv j
    have hget1 : (ProverRefine2.bytes out.val)[k]'hk1 = (ProverRefine2.bytes ((out.val.drop (4 * j.val)).take 4))[r]'(by
        rw [ProverRefine2.bytes, List.length_map, List.length_take, List.length_drop, out.property]
        change r < min 4 (40 - 4 * j.val); dsimp [j, r]; omega) := by
      simp only [ProverRefine2.bytes, List.getElem_map, List.getElem_take, List.getElem_drop]
      congr 2; dsimp [j, r]; omega
    rw [hget1]
    have hcut : ((encDigest d).drop (4 * j.val)).take 4 = le32 (d.val[j.val]'(by rw [d.property]; exact j.isLt)).val :=
      cut4_ofFn _ (fun _ => by unfold le32; simp) j
    have hget2 : (encDigest d)[k]'hk2 = (((encDigest d).drop (4 * j.val)).take 4)[r]'(by
        rw [hcut]; unfold le32; simp; dsimp [r]; omega) := by
      rw [List.getElem_take, List.getElem_drop]; congr 1; dsimp [j, r]; omega
    rw [hget2]; simp only [hinv_j, hcut]

private theorem array_slice_write_bytes {n : Usize} (a b : Array U8 n) (lo hi : ℕ)
    (src : List U8) (hsrc : src.length = hi - lo) (hlo : lo ≤ hi) (hhi : hi ≤ n.val)
    (hb : b.val = a.val.take lo ++ src ++ a.val.drop hi) :
    (b.val.drop lo).take (hi - lo) = src ∧
    (∀ lo' hi', lo' ≤ hi' → hi' ≤ lo → (b.val.drop lo').take (hi' - lo') = (a.val.drop lo').take (hi' - lo')) := by
  have htl : (a.val.take lo).length = lo := by rw [List.length_take, a.property]; omega
  constructor
  · rw [hb, List.append_assoc, drop_append_right _ _ _ (by omega), htl, Nat.sub_self, List.drop_zero,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · intro lo' hi' hle1 hle2
    rw [hb, List.append_assoc, drop_append_left _ _ _ (by omega),
        List.take_append_of_le_length (by rw [List.length_drop, htl]; omega),
        List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem incremental_merkle_tree24_encode_bytes (tree : IncrementalMerkleTree24)
    (out : Array U8 848#usize) (h : IncrementalMerkleTree24.encode tree = Result.ok out) :
    ProverRefine2.bytes (out.val.take 8) = Exchange.Strict.Run.u64 tree.next_leaf_index.val ∧
    ProverRefine2.bytes ((out.val.drop 8).take 40) = encDigest tree.root ∧
    ∀ j : Fin 20, ProverRefine2.bytes ((out.val.drop (48 + 40 * j.val)).take 40) =
      encDigest (tree.frontier.val[j.val]'(by rw [tree.frontier.property]; exact j.isLt)) := by
  have hloop : ∀ (rem : ℕ) (l : Usize) (_ : l.val + rem = 20) (acc : Array U8 848#usize)
      (_ : ProverRefine2.bytes (acc.val.take 8) = Exchange.Strict.Run.u64 tree.next_leaf_index.val)
      (_ : ProverRefine2.bytes ((acc.val.drop 8).take 40) = encDigest tree.root)
      (_ : ∀ j : Fin 20, j.val < l.val →
        ProverRefine2.bytes ((acc.val.drop (48 + 40 * j.val)).take 40) =
          encDigest (tree.frontier.val[j.val]'(by rw [tree.frontier.property]; exact j.isLt))),
      ∃ out' : Array U8 848#usize,
        IncrementalMerkleTree24.encode_loop tree.frontier acc l = Result.ok out' ∧
        ProverRefine2.bytes (out'.val.take 8) = Exchange.Strict.Run.u64 tree.next_leaf_index.val ∧
        ProverRefine2.bytes ((out'.val.drop 8).take 40) = encDigest tree.root ∧
        ∀ j : Fin 20, ProverRefine2.bytes ((out'.val.drop (48 + 40 * j.val)).take 40) =
          encDigest (tree.frontier.val[j.val]'(by rw [tree.frontier.property]; exact j.isLt)) := by
    intro rem; induction rem with
    | zero =>
      intro l hl acc h1 h2 h3
      have hge : ¬ (l < TREE_DEPTH_24) := by
        change ¬ l.val < TREE_DEPTH_24.val; rw [tree_depth_val_p]; omega
      refine ⟨acc, ?_, h1, h2, fun j => h3 j (by omega)⟩
      unfold IncrementalMerkleTree24.encode_loop; rw [loop]; unfold IncrementalMerkleTree24.encode_loop.body
      dsimp only; rw [ite_eq_right hge, bind_ok]
    | succ rem ih =>
      intro l hl acc h1 h2 h3
      have hllt : l.val < 20 := by omega
      have hlt : l < TREE_DEPTH_24 := by
        change l.val < TREE_DEPTH_24.val; rw [tree_depth_val_p]; exact hllt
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
        rw [show 48 + 40 * l.val + 40 = 88 + 40 * l.val by omega]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      obtain ⟨sub, back, hmut, hsub_l, hback⟩ := arr_range_index_mut_p acc s i1 (by omega) (by change i1.val ≤ 848; omega)
      have hidx := arr_idx_p tree.frontier l (by rw [tree.frontier.property]; exact hllt)
      obtain ⟨enc, henc⟩ := encode_digest24_canonical_ok (tree.frontier.val[l.val]'(by rw [tree.frontier.property]; exact hllt))
      have henc_b := encode_digest24_canonical_bytes _ enc henc
      have hcopy := copy_from_slice_p sub (Array.to_slice enc) (by rw [hsub_l, Array.val_to_slice, enc.property]; change i1.val - s.val = 40; omega)
      let acc' := back (Array.to_slice enc)
      have hacc'_v : acc'.val = acc.val.take s.val ++ enc.val ++ acc.val.drop i1.val :=
        (hback (Array.to_slice enc) (by rw [Array.val_to_slice, enc.property]; change 40 = i1.val - s.val; omega)).trans
          (by simp [Array.val_to_slice])
      have hw := array_slice_write_bytes acc acc' s.val i1.val enc.val
        (by rw [enc.property]; change 40 = i1.val - s.val; omega) (by omega) (by change i1.val ≤ 848; omega) hacc'_v
      have hacc'_1 : ProverRefine2.bytes (acc'.val.take 8) = Exchange.Strict.Run.u64 tree.next_leaf_index.val := by
        have h0 := hw.2 0 8 (by decide) (by omega)
        simpa only [List.drop_zero, Nat.sub_zero] using (congrArg ProverRefine2.bytes h0).trans h1
      have hacc'_2 : ProverRefine2.bytes ((acc'.val.drop 8).take 40) = encDigest tree.root := by
        have h0 := hw.2 8 48 (by decide) (by omega)
        exact (congrArg ProverRefine2.bytes h0).trans h2
      let l1 := Usize.wrapping_add l 1#usize
      have hl1 : l1.val = l.val + 1 := by
        unfold l1; rw [Usize.wrapping_add_val_eq, UScalar.size_def, show (1#usize).val = 1 from rfl]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      have hacc'_3 : ∀ j : Fin 20, j.val < l1.val →
          ProverRefine2.bytes ((acc'.val.drop (48 + 40 * j.val)).take 40) =
            encDigest (tree.frontier.val[j.val]'(by rw [tree.frontier.property]; exact j.isLt)) := by
        intro j hj
        by_cases hjl : j.val = l.val
        · have hsub_eq : (acc'.val.drop (48 + 40 * j.val)).take 40 = enc.val := by
            have := hw.1
            rw [show i1.val - s.val = 40 by omega, hs, ← hjl] at this
            exact this
          rw [hsub_eq]; simpa only [hjl] using henc_b
        · have hsub_eq := hw.2 (48 + 40 * j.val) (88 + 40 * j.val) (by omega) (by omega)
          rw [show 88 + 40 * j.val - (48 + 40 * j.val) = 40 by omega] at hsub_eq
          rw [hsub_eq]; exact h3 j (by omega)
      obtain ⟨out', hout', ho1, ho2, ho3⟩ := ih l1 (by omega) acc' hacc'_1 hacc'_2 hacc'_3
      refine ⟨out', ?_, ho1, ho2, ho3⟩
      unfold IncrementalMerkleTree24.encode_loop; rw [loop]
      have hbd : IncrementalMerkleTree24.encode_loop.body tree.frontier acc l = Result.ok (ControlFlow.cont (acc', l1)) := by
        unfold IncrementalMerkleTree24.encode_loop.body
        rw [ite_eq_left hlt, bind_lift, bind_lift, bind_lift]
        dsimp only [i, s, i1, l1, acc'] at hmut hcopy ⊢
        rw [hmut, prod_bind_ok, hidx, bind_ok, henc, bind_ok, bind_lift, hcopy, bind_ok, bind_lift]
      dsimp only; rw [hbd, bind_ok]; exact hout'
  let out0 := Array.repeat 848#usize 0#u8
  obtain ⟨s0, back0, hm0, hl0, hb0⟩ := arr_range_index_mut_p out0 0#usize 8#usize (by decide) (by decide)
  have hc0 := copy_from_slice_p s0 (Array.to_slice (core.num.U64.to_le_bytes tree.next_leaf_index))
    (by rw [hl0, Array.val_to_slice, (core.num.U64.to_le_bytes _).property]; decide)
  let out1 := back0 (Array.to_slice (core.num.U64.to_le_bytes tree.next_leaf_index))
  have hb0' := hb0 (Array.to_slice (core.num.U64.to_le_bytes tree.next_leaf_index))
    (by rw [Array.val_to_slice, (core.num.U64.to_le_bytes _).property]; decide)
  have hw1 := array_slice_write_bytes out0 out1 0 8 (core.num.U64.to_le_bytes tree.next_leaf_index).val
    (by rw [(core.num.U64.to_le_bytes _).property]; decide) (by decide) (by decide)
    (by simpa [out1, Array.val_to_slice] using hb0')
  obtain ⟨s1, back1, hm1, hl1, hb1⟩ := arr_range_index_mut_p out1 8#usize 48#usize (by decide) (by decide)
  obtain ⟨er, her⟩ := encode_digest24_canonical_ok tree.root
  have hc1 := copy_from_slice_p s1 (Array.to_slice er) (by rw [hl1, Array.val_to_slice, er.property]; decide)
  let out2 := back1 (Array.to_slice er)
  have hw2 := array_slice_write_bytes out1 out2 8 48 er.val
    (by rw [er.property]; decide) (by decide) (by decide)
    (by simpa [out2, Array.val_to_slice] using hb1 (Array.to_slice er) (by rw [Array.val_to_slice, er.property]; decide))
  have h2_1 : ProverRefine2.bytes (out2.val.take 8) = Exchange.Strict.Run.u64 tree.next_leaf_index.val := by
    have h0 := (hw2.2 0 8 (by decide) (by decide)).trans hw1.1
    simpa only [List.drop_zero, Nat.sub_zero] using (congrArg ProverRefine2.bytes h0).trans (u64_to_le_bytes_p tree.next_leaf_index)
  have h2_2 : ProverRefine2.bytes ((out2.val.drop 8).take 40) = encDigest tree.root := by
    rw [hw2.1]; exact encode_digest24_canonical_bytes tree.root er her
  obtain ⟨out', hout', ho1, ho2, ho3⟩ := hloop 20 0#usize (by decide) out2 h2_1 h2_2 (fun _ hj => absurd hj (by simp))
  have hrun : IncrementalMerkleTree24.encode tree = Result.ok out' := by
    unfold IncrementalMerkleTree24.encode
    dsimp only [out0, out1, out2] at hm0 hc0 hm1 hc1 hout' ⊢
    rw [hm0, prod_bind_ok, bind_lift, bind_lift, hc0, bind_ok,
        hm1, prod_bind_ok, her, bind_ok, bind_lift, hc1, bind_ok]
    exact hout'
  have heq : out = out' := Result.ok_injective (h.symm.trans hrun)
  subst heq
  exact ⟨ho1, ho2, ho3⟩

private theorem payment_public24_encode_slices_pt (q : PrivateTransferPublic24) (out : Array U8 316#usize)
    (h : (PaymentPublic24.PrivateTransfer q).encode = Result.ok (.Ok out)) :
    ProverRefine2.bytes (out.val.take 8) = "ASP24PT1".toUTF8.data.toList ∧
    ProverRefine2.bytes ((out.val.drop 80).take 4) = le32 q.asset_id.val ∧
    ProverRefine2.bytes ((out.val.drop 84).take 40) = encDigest q.anchor_root ∧
    ProverRefine2.bytes ((out.val.drop 124).take 40) = encDigest q.nullifier ∧
    ProverRefine2.bytes ((out.val.drop 164).take 40) = encDigest q.recipient_commitment ∧
    ProverRefine2.bytes ((out.val.drop 204).take 40) = encDigest q.change_commitment ∧
    ProverRefine2.bytes ((out.val.drop 244).take 4) = le32 q.fee_amount.val ∧
    ProverRefine2.bytes ((out.val.drop 312).take 4) = le32 q.expiry_slot.val := by
  unfold PaymentPublic24.encode at h
  obtain ⟨rv, hrv, hrest⟩ := bind_result h
  cases rv with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hrest
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrest
    let o0 := Array.repeat 316#usize 0#u8
    obtain ⟨s0, b0, hm0, hl0, hb0⟩ := arr_range_index_mut_p o0 0#usize 8#usize (by decide) (by decide)
    have hc0 := copy_from_slice_p s0 (Array.to_slice MAGIC_TRANSFER_24) (by rw [hl0, Array.val_to_slice, MAGIC_TRANSFER_24.property]; decide)
    let o1 := b0 (Array.to_slice MAGIC_TRANSFER_24)
    have hv1 := array_slice_write_bytes o0 o1 0 8 MAGIC_TRANSFER_24.val (by rw [MAGIC_TRANSFER_24.property]; decide) (by decide) (by decide)
      (by simpa [o1, Array.val_to_slice] using hb0 (Array.to_slice MAGIC_TRANSFER_24) (by rw [Array.val_to_slice, MAGIC_TRANSFER_24.property]; decide))
    obtain ⟨s1, b1, hm1, hl1, hb1⟩ := arr_range_index_mut_p o1 8#usize 40#usize (by decide) (by decide)
    have hc1 := copy_from_slice_p s1 (Array.to_slice q.pool) (by rw [hl1, Array.val_to_slice, q.pool.property]; decide)
    let o2 := b1 (Array.to_slice q.pool)
    have hv2 := array_slice_write_bytes o1 o2 8 40 q.pool.val (by rw [q.pool.property]; decide) (by decide) (by decide)
      (by simpa [o2, Array.val_to_slice] using hb1 (Array.to_slice q.pool) (by rw [Array.val_to_slice, q.pool.property]; decide))
    obtain ⟨s2, b2, hm2, hl2, hb2⟩ := arr_range_index_mut_p o2 40#usize 72#usize (by decide) (by decide)
    have hc2 := copy_from_slice_p s2 (Array.to_slice q.deployment_domain) (by rw [hl2, Array.val_to_slice, q.deployment_domain.property]; decide)
    let o3 := b2 (Array.to_slice q.deployment_domain)
    have hv3 := array_slice_write_bytes o2 o3 40 72 q.deployment_domain.val (by rw [q.deployment_domain.property]; decide) (by decide) (by decide)
      (by simpa [o3, Array.val_to_slice] using hb2 (Array.to_slice q.deployment_domain) (by rw [Array.val_to_slice, q.deployment_domain.property]; decide))
    obtain ⟨s3, b3, hm3, hl3, hb3⟩ := arr_range_index_mut_p o3 72#usize 80#usize (by decide) (by decide)
    have hc3 := copy_from_slice_p s3 (Array.to_slice (core.num.U64.to_le_bytes q.anchor_sequence))
      (by rw [hl3, Array.val_to_slice, (core.num.U64.to_le_bytes _).property]; decide)
    let o4 := b3 (Array.to_slice (core.num.U64.to_le_bytes q.anchor_sequence))
    have hv4 := array_slice_write_bytes o3 o4 72 80 (core.num.U64.to_le_bytes q.anchor_sequence).val
      (by rw [(core.num.U64.to_le_bytes _).property]; decide) (by decide) (by decide)
      (by simpa [o4, Array.val_to_slice] using (hb3 (Array.to_slice (core.num.U64.to_le_bytes q.anchor_sequence)) (by rw [Array.val_to_slice, (core.num.U64.to_le_bytes _).property]; decide)))
    obtain ⟨s4, b4, hm4, hl4, hb4⟩ := arr_range_index_mut_p o4 80#usize 84#usize (by decide) (by decide)
    have hc4 := copy_from_slice_p s4 (Array.to_slice (core.num.U32.to_le_bytes q.asset_id))
      (by rw [hl4, Array.val_to_slice, (core.num.U32.to_le_bytes _).property]; decide)
    let o5 := b4 (Array.to_slice (core.num.U32.to_le_bytes q.asset_id))
    have hv5 := array_slice_write_bytes o4 o5 80 84 (core.num.U32.to_le_bytes q.asset_id).val
      (by rw [(core.num.U32.to_le_bytes _).property]; decide) (by decide) (by decide)
      (by simpa [o5, Array.val_to_slice] using (hb4 (Array.to_slice (core.num.U32.to_le_bytes q.asset_id)) (by rw [Array.val_to_slice, (core.num.U32.to_le_bytes _).property]; decide)))
    obtain ⟨s5, b5, hm5, hl5, hb5⟩ := arr_range_index_mut_p o5 84#usize 124#usize (by decide) (by decide)
    obtain ⟨ea, hea⟩ := encode_digest24_canonical_ok q.anchor_root
    have hc5 := copy_from_slice_p s5 (Array.to_slice ea) (by rw [hl5, Array.val_to_slice, ea.property]; decide)
    let o6 := b5 (Array.to_slice ea)
    have hv6 := array_slice_write_bytes o5 o6 84 124 ea.val (by rw [ea.property]; decide) (by decide) (by decide)
      (by simpa [o6, Array.val_to_slice] using hb5 (Array.to_slice ea) (by rw [Array.val_to_slice, ea.property]; decide))
    obtain ⟨s6, b6, hm6, hl6, hb6⟩ := arr_range_index_mut_p o6 124#usize 164#usize (by decide) (by decide)
    obtain ⟨en, hen⟩ := encode_digest24_canonical_ok q.nullifier
    have hc6 := copy_from_slice_p s6 (Array.to_slice en) (by rw [hl6, Array.val_to_slice, en.property]; decide)
    let o7 := b6 (Array.to_slice en)
    have hv7 := array_slice_write_bytes o6 o7 124 164 en.val (by rw [en.property]; decide) (by decide) (by decide)
      (by simpa [o7, Array.val_to_slice] using hb6 (Array.to_slice en) (by rw [Array.val_to_slice, en.property]; decide))
    obtain ⟨s7, b7, hm7, hl7, hb7⟩ := arr_range_index_mut_p o7 164#usize 204#usize (by decide) (by decide)
    obtain ⟨er, her⟩ := encode_digest24_canonical_ok q.recipient_commitment
    have hc7 := copy_from_slice_p s7 (Array.to_slice er) (by rw [hl7, Array.val_to_slice, er.property]; decide)
    let o8 := b7 (Array.to_slice er)
    have hv8 := array_slice_write_bytes o7 o8 164 204 er.val (by rw [er.property]; decide) (by decide) (by decide)
      (by simpa [o8, Array.val_to_slice] using hb7 (Array.to_slice er) (by rw [Array.val_to_slice, er.property]; decide))
    obtain ⟨s8, b8, hm8, hl8, hb8⟩ := arr_range_index_mut_p o8 204#usize 244#usize (by decide) (by decide)
    obtain ⟨ec, hec⟩ := encode_digest24_canonical_ok q.change_commitment
    have hc8 := copy_from_slice_p s8 (Array.to_slice ec) (by rw [hl8, Array.val_to_slice, ec.property]; decide)
    let o9 := b8 (Array.to_slice ec)
    have hv9 := array_slice_write_bytes o8 o9 204 244 ec.val (by rw [ec.property]; decide) (by decide) (by decide)
      (by simpa [o9, Array.val_to_slice] using hb8 (Array.to_slice ec) (by rw [Array.val_to_slice, ec.property]; decide))
    obtain ⟨s9, b9, hm9, hl9, hb9⟩ := arr_range_index_mut_p o9 244#usize 248#usize (by decide) (by decide)
    have hc9 := copy_from_slice_p s9 (Array.to_slice (core.num.U32.to_le_bytes q.fee_amount))
      (by rw [hl9, Array.val_to_slice, (core.num.U32.to_le_bytes _).property]; decide)
    let o10 := b9 (Array.to_slice (core.num.U32.to_le_bytes q.fee_amount))
    have hv10 := array_slice_write_bytes o9 o10 244 248 (core.num.U32.to_le_bytes q.fee_amount).val
      (by rw [(core.num.U32.to_le_bytes _).property]; decide) (by decide) (by decide)
      (by simpa [o10, Array.val_to_slice] using (hb9 (Array.to_slice (core.num.U32.to_le_bytes q.fee_amount)) (by rw [Array.val_to_slice, (core.num.U32.to_le_bytes _).property]; decide)))
    obtain ⟨s10, b10, hm10, hl10, hb10⟩ := arr_range_index_mut_p o10 248#usize 280#usize (by decide) (by decide)
    have hc10 := copy_from_slice_p s10 (Array.to_slice q.fee_payout_token_account) (by rw [hl10, Array.val_to_slice, q.fee_payout_token_account.property]; decide)
    let o11 := b10 (Array.to_slice q.fee_payout_token_account)
    have hv11 := array_slice_write_bytes o10 o11 248 280 q.fee_payout_token_account.val (by rw [q.fee_payout_token_account.property]; decide) (by decide) (by decide)
      (by simpa [o11, Array.val_to_slice] using hb10 (Array.to_slice q.fee_payout_token_account) (by rw [Array.val_to_slice, q.fee_payout_token_account.property]; decide))
    obtain ⟨s11, b11, hm11, hl11, hb11⟩ := arr_range_index_mut_p o11 280#usize 312#usize (by decide) (by decide)
    have hc11 := copy_from_slice_p s11 (Array.to_slice q.delivery_digest) (by rw [hl11, Array.val_to_slice, q.delivery_digest.property]; decide)
    let o12 := b11 (Array.to_slice q.delivery_digest)
    have hv12 := array_slice_write_bytes o11 o12 280 312 q.delivery_digest.val (by rw [q.delivery_digest.property]; decide) (by decide) (by decide)
      (by simpa [o12, Array.val_to_slice] using hb11 (Array.to_slice q.delivery_digest) (by rw [Array.val_to_slice, q.delivery_digest.property]; decide))
    obtain ⟨s12, b12, hm12, hl12, hb12⟩ := arr_range_index_mut_p o12 312#usize 316#usize (by decide) (by decide)
    have hc12 := copy_from_slice_p s12 (Array.to_slice (core.num.U32.to_le_bytes q.expiry_slot))
      (by rw [hl12, Array.val_to_slice, (core.num.U32.to_le_bytes _).property]; decide)
    let o13 := b12 (Array.to_slice (core.num.U32.to_le_bytes q.expiry_slot))
    have hv13 := array_slice_write_bytes o12 o13 312 316 (core.num.U32.to_le_bytes q.expiry_slot).val
      (by rw [(core.num.U32.to_le_bytes _).property]; decide) (by decide) (by decide)
      (by simpa [o13, Array.val_to_slice] using (hb12 (Array.to_slice (core.num.U32.to_le_bytes q.expiry_slot)) (by rw [Array.val_to_slice, (core.num.U32.to_le_bytes _).property]; decide)))
    dsimp only [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13] at hm0 hc0 hm1 hc1 hm2 hc2 hm3 hc3 hm4 hc4 hm5 hc5 hm6 hc6 hm7 hc7 hm8 hc8 hm9 hc9 hm10 hc10 hm11 hc11 hm12 hc12 hrest
    rw [hm0, prod_bind_ok, bind_lift, hc0, bind_ok,
        hm1, prod_bind_ok, bind_lift, hc1, bind_ok,
        hm2, prod_bind_ok, bind_lift, hc2, bind_ok,
        hm3, prod_bind_ok, bind_lift, bind_lift, hc3, bind_ok,
        hm4, prod_bind_ok, bind_lift, bind_lift, hc4, bind_ok,
        hm5, prod_bind_ok, hea, bind_ok, bind_lift, hc5, bind_ok,
        hm6, prod_bind_ok, hen, bind_ok, bind_lift, hc6, bind_ok,
        hm7, prod_bind_ok, her, bind_ok, bind_lift, hc7, bind_ok,
        hm8, prod_bind_ok, hec, bind_ok, bind_lift, hc8, bind_ok,
        hm9, prod_bind_ok, bind_lift, bind_lift, hc9, bind_ok,
        hm10, prod_bind_ok, bind_lift, hc10, bind_ok,
        hm11, prod_bind_ok, bind_lift, hc11, bind_ok,
        hm12, prod_bind_ok, bind_lift, bind_lift, hc12, bind_ok] at hrest
    have heq : out = o13 := (core.result.Result.Ok.inj (Result.ok_injective hrest)).symm
    subst heq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 := (hv13.2 0 8 (by decide) (by decide)).trans <| (hv12.2 0 8 (by decide) (by decide)).trans ((hv11.2 0 8 (by decide) (by decide)).trans ((hv10.2 0 8 (by decide) (by decide)).trans
        ((hv9.2 0 8 (by decide) (by decide)).trans ((hv8.2 0 8 (by decide) (by decide)).trans ((hv7.2 0 8 (by decide) (by decide)).trans
        ((hv6.2 0 8 (by decide) (by decide)).trans ((hv5.2 0 8 (by decide) (by decide)).trans ((hv4.2 0 8 (by decide) (by decide)).trans
        ((hv3.2 0 8 (by decide) (by decide)).trans ((hv2.2 0 8 (by decide) (by decide)).trans hv1.1))))))))))
      simpa only [List.drop_zero, Nat.sub_zero] using (congrArg ProverRefine2.bytes h0).trans (by
        unfold MAGIC_TRANSFER_24 ProverRefine2.bytes ProverRefine2.byte; decide)
    · have h0 := (hv13.2 80 84 (by decide) (by decide)).trans <| (hv12.2 80 84 (by decide) (by decide)).trans ((hv11.2 80 84 (by decide) (by decide)).trans ((hv10.2 80 84 (by decide) (by decide)).trans
        ((hv9.2 80 84 (by decide) (by decide)).trans ((hv8.2 80 84 (by decide) (by decide)).trans ((hv7.2 80 84 (by decide) (by decide)).trans
        ((hv6.2 80 84 (by decide) (by decide)).trans hv5.1))))))
      rw [h0]; exact word_bytes q.asset_id
    · have h0 := (hv13.2 84 124 (by decide) (by decide)).trans <| (hv12.2 84 124 (by decide) (by decide)).trans ((hv11.2 84 124 (by decide) (by decide)).trans ((hv10.2 84 124 (by decide) (by decide)).trans
        ((hv9.2 84 124 (by decide) (by decide)).trans ((hv8.2 84 124 (by decide) (by decide)).trans ((hv7.2 84 124 (by decide) (by decide)).trans hv6.1)))))
      rw [h0]; exact encode_digest24_canonical_bytes q.anchor_root ea hea
    · have h0 := (hv13.2 124 164 (by decide) (by decide)).trans <| (hv12.2 124 164 (by decide) (by decide)).trans ((hv11.2 124 164 (by decide) (by decide)).trans ((hv10.2 124 164 (by decide) (by decide)).trans
        ((hv9.2 124 164 (by decide) (by decide)).trans ((hv8.2 124 164 (by decide) (by decide)).trans hv7.1))))
      rw [h0]; exact encode_digest24_canonical_bytes q.nullifier en hen
    · have h0 := (hv13.2 164 204 (by decide) (by decide)).trans <| (hv12.2 164 204 (by decide) (by decide)).trans ((hv11.2 164 204 (by decide) (by decide)).trans ((hv10.2 164 204 (by decide) (by decide)).trans
        ((hv9.2 164 204 (by decide) (by decide)).trans hv8.1)))
      rw [h0]; exact encode_digest24_canonical_bytes q.recipient_commitment er her
    · have h0 := (hv13.2 204 244 (by decide) (by decide)).trans <| (hv12.2 204 244 (by decide) (by decide)).trans ((hv11.2 204 244 (by decide) (by decide)).trans ((hv10.2 204 244 (by decide) (by decide)).trans hv9.1))
      rw [h0]; exact encode_digest24_canonical_bytes q.change_commitment ec hec
    · have h0 := (hv13.2 244 248 (by decide) (by decide)).trans <| (hv12.2 244 248 (by decide) (by decide)).trans ((hv11.2 244 248 (by decide) (by decide)).trans hv10.1)
      rw [h0]; exact word_bytes q.fee_amount
    · have h0 := hv13.1
      rw [h0]; exact word_bytes q.expiry_slot

private theorem payment_public24_encode_slices_wd (q : WithdrawalPublic24) (out : Array U8 316#usize)
    (h : (PaymentPublic24.Withdrawal q).encode = Result.ok (.Ok out)) :
    ProverRefine2.bytes (out.val.take 8) = "ASP24WD1".toUTF8.data.toList ∧
    ProverRefine2.bytes ((out.val.drop 80).take 4) = le32 q.asset_id.val ∧
    ProverRefine2.bytes ((out.val.drop 84).take 40) = encDigest q.anchor_root ∧
    ProverRefine2.bytes ((out.val.drop 124).take 40) = encDigest q.nullifier ∧
    ProverRefine2.bytes ((out.val.drop 164).take 4) = le32 q.amount.val ∧
    ProverRefine2.bytes ((out.val.drop 204).take 40) = encDigest q.change_commitment ∧
    ProverRefine2.bytes ((out.val.drop 244).take 4) = le32 q.fee_amount.val ∧
    ProverRefine2.bytes ((out.val.drop 312).take 4) = le32 q.expiry_slot.val := by
  unfold PaymentPublic24.encode at h
  obtain ⟨rv, hrv, hrest⟩ := bind_result h
  cases rv with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hrest
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrest
    let o0 := Array.repeat 316#usize 0#u8
    obtain ⟨s0, b0, hm0, hl0, hb0⟩ := arr_range_index_mut_p o0 0#usize 8#usize (by decide) (by decide)
    have hc0 := copy_from_slice_p s0 (Array.to_slice MAGIC_WITHDRAWAL_24) (by rw [hl0, Array.val_to_slice, MAGIC_WITHDRAWAL_24.property]; decide)
    let o1 := b0 (Array.to_slice MAGIC_WITHDRAWAL_24)
    have hv1 := array_slice_write_bytes o0 o1 0 8 MAGIC_WITHDRAWAL_24.val (by rw [MAGIC_WITHDRAWAL_24.property]; decide) (by decide) (by decide)
      (by simpa [o1, Array.val_to_slice] using hb0 (Array.to_slice MAGIC_WITHDRAWAL_24) (by rw [Array.val_to_slice, MAGIC_WITHDRAWAL_24.property]; decide))
    obtain ⟨s1, b1, hm1, hl1, hb1⟩ := arr_range_index_mut_p o1 8#usize 40#usize (by decide) (by decide)
    have hc1 := copy_from_slice_p s1 (Array.to_slice q.pool) (by rw [hl1, Array.val_to_slice, q.pool.property]; decide)
    let o2 := b1 (Array.to_slice q.pool)
    have hv2 := array_slice_write_bytes o1 o2 8 40 q.pool.val (by rw [q.pool.property]; decide) (by decide) (by decide)
      (by simpa [o2, Array.val_to_slice] using hb1 (Array.to_slice q.pool) (by rw [Array.val_to_slice, q.pool.property]; decide))
    obtain ⟨s2, b2, hm2, hl2, hb2⟩ := arr_range_index_mut_p o2 40#usize 72#usize (by decide) (by decide)
    have hc2 := copy_from_slice_p s2 (Array.to_slice q.deployment_domain) (by rw [hl2, Array.val_to_slice, q.deployment_domain.property]; decide)
    let o3 := b2 (Array.to_slice q.deployment_domain)
    have hv3 := array_slice_write_bytes o2 o3 40 72 q.deployment_domain.val (by rw [q.deployment_domain.property]; decide) (by decide) (by decide)
      (by simpa [o3, Array.val_to_slice] using hb2 (Array.to_slice q.deployment_domain) (by rw [Array.val_to_slice, q.deployment_domain.property]; decide))
    obtain ⟨s3, b3, hm3, hl3, hb3⟩ := arr_range_index_mut_p o3 72#usize 80#usize (by decide) (by decide)
    have hc3 := copy_from_slice_p s3 (Array.to_slice (core.num.U64.to_le_bytes q.anchor_sequence))
      (by rw [hl3, Array.val_to_slice, (core.num.U64.to_le_bytes _).property]; decide)
    let o4 := b3 (Array.to_slice (core.num.U64.to_le_bytes q.anchor_sequence))
    have hv4 := array_slice_write_bytes o3 o4 72 80 (core.num.U64.to_le_bytes q.anchor_sequence).val
      (by rw [(core.num.U64.to_le_bytes _).property]; decide) (by decide) (by decide)
      (by simpa [o4, Array.val_to_slice] using (hb3 (Array.to_slice (core.num.U64.to_le_bytes q.anchor_sequence)) (by rw [Array.val_to_slice, (core.num.U64.to_le_bytes _).property]; decide)))
    obtain ⟨s4, b4, hm4, hl4, hb4⟩ := arr_range_index_mut_p o4 80#usize 84#usize (by decide) (by decide)
    have hc4 := copy_from_slice_p s4 (Array.to_slice (core.num.U32.to_le_bytes q.asset_id))
      (by rw [hl4, Array.val_to_slice, (core.num.U32.to_le_bytes _).property]; decide)
    let o5 := b4 (Array.to_slice (core.num.U32.to_le_bytes q.asset_id))
    have hv5 := array_slice_write_bytes o4 o5 80 84 (core.num.U32.to_le_bytes q.asset_id).val
      (by rw [(core.num.U32.to_le_bytes _).property]; decide) (by decide) (by decide)
      (by simpa [o5, Array.val_to_slice] using (hb4 (Array.to_slice (core.num.U32.to_le_bytes q.asset_id)) (by rw [Array.val_to_slice, (core.num.U32.to_le_bytes _).property]; decide)))
    obtain ⟨s5, b5, hm5, hl5, hb5⟩ := arr_range_index_mut_p o5 84#usize 124#usize (by decide) (by decide)
    obtain ⟨ea, hea⟩ := encode_digest24_canonical_ok q.anchor_root
    have hc5 := copy_from_slice_p s5 (Array.to_slice ea) (by rw [hl5, Array.val_to_slice, ea.property]; decide)
    let o6 := b5 (Array.to_slice ea)
    have hv6 := array_slice_write_bytes o5 o6 84 124 ea.val (by rw [ea.property]; decide) (by decide) (by decide)
      (by simpa [o6, Array.val_to_slice] using hb5 (Array.to_slice ea) (by rw [Array.val_to_slice, ea.property]; decide))
    obtain ⟨s6, b6, hm6, hl6, hb6⟩ := arr_range_index_mut_p o6 124#usize 164#usize (by decide) (by decide)
    obtain ⟨en, hen⟩ := encode_digest24_canonical_ok q.nullifier
    have hc6 := copy_from_slice_p s6 (Array.to_slice en) (by rw [hl6, Array.val_to_slice, en.property]; decide)
    let o7 := b6 (Array.to_slice en)
    have hv7 := array_slice_write_bytes o6 o7 124 164 en.val (by rw [en.property]; decide) (by decide) (by decide)
      (by simpa [o7, Array.val_to_slice] using hb6 (Array.to_slice en) (by rw [Array.val_to_slice, en.property]; decide))
    obtain ⟨s7, b7, hm7, hl7, hb7⟩ := arr_range_index_mut_p o7 164#usize 168#usize (by decide) (by decide)
    have hc7 := copy_from_slice_p s7 (Array.to_slice (core.num.U32.to_le_bytes q.amount))
      (by rw [hl7, Array.val_to_slice, (core.num.U32.to_le_bytes _).property]; decide)
    let o8 := b7 (Array.to_slice (core.num.U32.to_le_bytes q.amount))
    have hv8 := array_slice_write_bytes o7 o8 164 168 (core.num.U32.to_le_bytes q.amount).val
      (by rw [(core.num.U32.to_le_bytes _).property]; decide) (by decide) (by decide)
      (by simpa [o8, Array.val_to_slice] using (hb7 (Array.to_slice (core.num.U32.to_le_bytes q.amount)) (by rw [Array.val_to_slice, (core.num.U32.to_le_bytes _).property]; decide)))
    obtain ⟨s8, b8, hm8, hl8, hb8⟩ := arr_range_index_mut_p o8 168#usize 200#usize (by decide) (by decide)
    have hc8 := copy_from_slice_p s8 (Array.to_slice q.destination_token_account) (by rw [hl8, Array.val_to_slice, q.destination_token_account.property]; decide)
    let o9 := b8 (Array.to_slice q.destination_token_account)
    have hv9 := array_slice_write_bytes o8 o9 168 200 q.destination_token_account.val (by rw [q.destination_token_account.property]; decide) (by decide) (by decide)
      (by simpa [o9, Array.val_to_slice] using hb8 (Array.to_slice q.destination_token_account) (by rw [Array.val_to_slice, q.destination_token_account.property]; decide))
    obtain ⟨s9, b9, hm9, hl9, hb9⟩ := arr_range_index_mut_p o9 204#usize 244#usize (by decide) (by decide)
    obtain ⟨ec, hec⟩ := encode_digest24_canonical_ok q.change_commitment
    have hc9 := copy_from_slice_p s9 (Array.to_slice ec) (by rw [hl9, Array.val_to_slice, ec.property]; decide)
    let o10 := b9 (Array.to_slice ec)
    have hv10 := array_slice_write_bytes o9 o10 204 244 ec.val (by rw [ec.property]; decide) (by decide) (by decide)
      (by simpa [o10, Array.val_to_slice] using hb9 (Array.to_slice ec) (by rw [Array.val_to_slice, ec.property]; decide))
    obtain ⟨s10, b10, hm10, hl10, hb10⟩ := arr_range_index_mut_p o10 244#usize 248#usize (by decide) (by decide)
    have hc10 := copy_from_slice_p s10 (Array.to_slice (core.num.U32.to_le_bytes q.fee_amount))
      (by rw [hl10, Array.val_to_slice, (core.num.U32.to_le_bytes _).property]; decide)
    let o11 := b10 (Array.to_slice (core.num.U32.to_le_bytes q.fee_amount))
    have hv11 := array_slice_write_bytes o10 o11 244 248 (core.num.U32.to_le_bytes q.fee_amount).val
      (by rw [(core.num.U32.to_le_bytes _).property]; decide) (by decide) (by decide)
      (by simpa [o11, Array.val_to_slice] using (hb10 (Array.to_slice (core.num.U32.to_le_bytes q.fee_amount)) (by rw [Array.val_to_slice, (core.num.U32.to_le_bytes _).property]; decide)))
    obtain ⟨s11, b11, hm11, hl11, hb11⟩ := arr_range_index_mut_p o11 248#usize 280#usize (by decide) (by decide)
    have hc11 := copy_from_slice_p s11 (Array.to_slice q.fee_payout_token_account) (by rw [hl11, Array.val_to_slice, q.fee_payout_token_account.property]; decide)
    let o12 := b11 (Array.to_slice q.fee_payout_token_account)
    have hv12 := array_slice_write_bytes o11 o12 248 280 q.fee_payout_token_account.val (by rw [q.fee_payout_token_account.property]; decide) (by decide) (by decide)
      (by simpa [o12, Array.val_to_slice] using hb11 (Array.to_slice q.fee_payout_token_account) (by rw [Array.val_to_slice, q.fee_payout_token_account.property]; decide))
    obtain ⟨s12, b12, hm12, hl12, hb12⟩ := arr_range_index_mut_p o12 280#usize 312#usize (by decide) (by decide)
    have hc12 := copy_from_slice_p s12 (Array.to_slice q.delivery_digest) (by rw [hl12, Array.val_to_slice, q.delivery_digest.property]; decide)
    let o13 := b12 (Array.to_slice q.delivery_digest)
    have hv13 := array_slice_write_bytes o12 o13 280 312 q.delivery_digest.val (by rw [q.delivery_digest.property]; decide) (by decide) (by decide)
      (by simpa [o13, Array.val_to_slice] using hb12 (Array.to_slice q.delivery_digest) (by rw [Array.val_to_slice, q.delivery_digest.property]; decide))
    obtain ⟨s13, b13, hm13, hl13, hb13⟩ := arr_range_index_mut_p o13 312#usize 316#usize (by decide) (by decide)
    have hc13 := copy_from_slice_p s13 (Array.to_slice (core.num.U32.to_le_bytes q.expiry_slot))
      (by rw [hl13, Array.val_to_slice, (core.num.U32.to_le_bytes _).property]; decide)
    let o14 := b13 (Array.to_slice (core.num.U32.to_le_bytes q.expiry_slot))
    have hv14 := array_slice_write_bytes o13 o14 312 316 (core.num.U32.to_le_bytes q.expiry_slot).val
      (by rw [(core.num.U32.to_le_bytes _).property]; decide) (by decide) (by decide)
      (by simpa [o14, Array.val_to_slice] using (hb13 (Array.to_slice (core.num.U32.to_le_bytes q.expiry_slot)) (by rw [Array.val_to_slice, (core.num.U32.to_le_bytes _).property]; decide)))
    dsimp only [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14] at hm0 hc0 hm1 hc1 hm2 hc2 hm3 hc3 hm4 hc4 hm5 hc5 hm6 hc6 hm7 hc7 hm8 hc8 hm9 hc9 hm10 hc10 hm11 hc11 hm12 hc12 hm13 hc13 hrest
    rw [hm0, prod_bind_ok, bind_lift, hc0, bind_ok,
        hm1, prod_bind_ok, bind_lift, hc1, bind_ok,
        hm2, prod_bind_ok, bind_lift, hc2, bind_ok,
        hm3, prod_bind_ok, bind_lift, bind_lift, hc3, bind_ok,
        hm4, prod_bind_ok, bind_lift, bind_lift, hc4, bind_ok,
        hm5, prod_bind_ok, hea, bind_ok, bind_lift, hc5, bind_ok,
        hm6, prod_bind_ok, hen, bind_ok, bind_lift, hc6, bind_ok,
        hm7, prod_bind_ok, bind_lift, bind_lift, hc7, bind_ok,
        hm8, prod_bind_ok, bind_lift, hc8, bind_ok,
        hm9, prod_bind_ok, hec, bind_ok, bind_lift, hc9, bind_ok,
        hm10, prod_bind_ok, bind_lift, bind_lift, hc10, bind_ok,
        hm11, prod_bind_ok, bind_lift, hc11, bind_ok,
        hm12, prod_bind_ok, bind_lift, hc12, bind_ok,
        hm13, prod_bind_ok, bind_lift, bind_lift, hc13, bind_ok] at hrest
    have heq : out = o14 := (core.result.Result.Ok.inj (Result.ok_injective hrest)).symm
    subst heq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 := (hv14.2 0 8 (by decide) (by decide)).trans <| (hv13.2 0 8 (by decide) (by decide)).trans ((hv12.2 0 8 (by decide) (by decide)).trans ((hv11.2 0 8 (by decide) (by decide)).trans
        ((hv10.2 0 8 (by decide) (by decide)).trans ((hv9.2 0 8 (by decide) (by decide)).trans ((hv8.2 0 8 (by decide) (by decide)).trans
        ((hv7.2 0 8 (by decide) (by decide)).trans ((hv6.2 0 8 (by decide) (by decide)).trans ((hv5.2 0 8 (by decide) (by decide)).trans
        ((hv4.2 0 8 (by decide) (by decide)).trans ((hv3.2 0 8 (by decide) (by decide)).trans ((hv2.2 0 8 (by decide) (by decide)).trans hv1.1)))))))))))
      simpa only [List.drop_zero, Nat.sub_zero] using (congrArg ProverRefine2.bytes h0).trans (by
        unfold MAGIC_WITHDRAWAL_24 ProverRefine2.bytes ProverRefine2.byte; decide)
    · have h0 := (hv14.2 80 84 (by decide) (by decide)).trans <| (hv13.2 80 84 (by decide) (by decide)).trans ((hv12.2 80 84 (by decide) (by decide)).trans ((hv11.2 80 84 (by decide) (by decide)).trans
        ((hv10.2 80 84 (by decide) (by decide)).trans ((hv9.2 80 84 (by decide) (by decide)).trans ((hv8.2 80 84 (by decide) (by decide)).trans
        ((hv7.2 80 84 (by decide) (by decide)).trans ((hv6.2 80 84 (by decide) (by decide)).trans hv5.1)))))))
      rw [h0]; exact word_bytes q.asset_id
    · have h0 := (hv14.2 84 124 (by decide) (by decide)).trans <| (hv13.2 84 124 (by decide) (by decide)).trans ((hv12.2 84 124 (by decide) (by decide)).trans ((hv11.2 84 124 (by decide) (by decide)).trans
        ((hv10.2 84 124 (by decide) (by decide)).trans ((hv9.2 84 124 (by decide) (by decide)).trans ((hv8.2 84 124 (by decide) (by decide)).trans
        ((hv7.2 84 124 (by decide) (by decide)).trans hv6.1))))))
      rw [h0]; exact encode_digest24_canonical_bytes q.anchor_root ea hea
    · have h0 := (hv14.2 124 164 (by decide) (by decide)).trans <| (hv13.2 124 164 (by decide) (by decide)).trans ((hv12.2 124 164 (by decide) (by decide)).trans ((hv11.2 124 164 (by decide) (by decide)).trans
        ((hv10.2 124 164 (by decide) (by decide)).trans ((hv9.2 124 164 (by decide) (by decide)).trans ((hv8.2 124 164 (by decide) (by decide)).trans hv7.1)))))
      rw [h0]; exact encode_digest24_canonical_bytes q.nullifier en hen
    · have h0 := (hv14.2 164 168 (by decide) (by decide)).trans <| (hv13.2 164 168 (by decide) (by decide)).trans ((hv12.2 164 168 (by decide) (by decide)).trans ((hv11.2 164 168 (by decide) (by decide)).trans
        ((hv10.2 164 168 (by decide) (by decide)).trans ((hv9.2 164 168 (by decide) (by decide)).trans hv8.1))))
      rw [h0]; exact word_bytes q.amount
    · have h0 := (hv14.2 204 244 (by decide) (by decide)).trans <| (hv13.2 204 244 (by decide) (by decide)).trans ((hv12.2 204 244 (by decide) (by decide)).trans ((hv11.2 204 244 (by decide) (by decide)).trans hv10.1))
      rw [h0]; exact encode_digest24_canonical_bytes q.change_commitment ec hec
    · have h0 := (hv14.2 244 248 (by decide) (by decide)).trans <| (hv13.2 244 248 (by decide) (by decide)).trans ((hv12.2 244 248 (by decide) (by decide)).trans hv11.1)
      rw [h0]; exact word_bytes q.fee_amount
    · have h0 := hv14.1
      rw [h0]; exact word_bytes q.expiry_slot

private theorem encode_public_bytes_decomp (pub : PairForestTerminalStatement24) (v : alloc.vec.Vec U8)
    (h : pub.encode_public_bytes = Result.ok (.Ok v)) :
    ∃ (pay_enc : Array U8 316#usize) (live_enc after_enc : Array U8 848#usize),
      pub.payment.encode = Result.ok (.Ok pay_enc) ∧
      IncrementalMerkleTree24.encode
        { next_leaf_index := pub.transition.live_snapshot.next_pair_index,
          root := pub.transition.live_snapshot.current_root,
          frontier := pub.transition.live_snapshot.frontier } = Result.ok live_enc ∧
      IncrementalMerkleTree24.encode
        { next_leaf_index := pub.transition.candidate_afterstate.next_pair_index,
          root := pub.transition.candidate_afterstate.next_root,
          frontier := pub.transition.candidate_afterstate.next_frontier } = Result.ok after_enc ∧
      (v.val.drop 8).take 316 = pay_enc.val ∧
      (v.val.drop 341).take 848 = live_enc.val ∧
      (v.val.drop 1189).take 848 = after_enc.val := by
  have hv := payment_public24_valid_of_encode_public_bytes pub v h
  obtain ⟨pay_enc, hpay⟩ := payment_public24_encode_ok pub.payment hv
  obtain ⟨live_enc, hlive⟩ := incremental_merkle_tree24_encode_ok
    { next_leaf_index := pub.transition.live_snapshot.next_pair_index,
      root := pub.transition.live_snapshot.current_root,
      frontier := pub.transition.live_snapshot.frontier }
  obtain ⟨after_enc, hafter⟩ := incremental_merkle_tree24_encode_ok
    { next_leaf_index := pub.transition.candidate_afterstate.next_pair_index,
      root := pub.transition.candidate_afterstate.next_root,
      frontier := pub.transition.candidate_afterstate.next_frontier }
  obtain ⟨o1, ho1, h1l⟩ := vec_extend_from_slice_p (alloc.vec.Vec.with_capacity U8 _)
    (Array.to_slice (Array.make 8#usize [65#u8, 83#u8, 70#u8, 50#u8, 52#u8, 86#u8, 48#u8, 49#u8]))
    (by simp [alloc.vec.Vec.with_capacity, Array.val_to_slice])
  have h1l' : o1.val.length = 8 := by rw [h1l]; simp [alloc.vec.Vec.with_capacity, Array.val_to_slice]
  obtain ⟨o2, ho2, h2l⟩ := vec_extend_from_slice_p o1 (Array.to_slice pay_enc)
    (by rw [h1l', Array.val_to_slice, pay_enc.property]; change 8 + 316 ≤ 2 ^ 30; decide)
  have h2l' : o2.val.length = 324 := by rw [h2l, List.length_append, h1l', Array.val_to_slice, pay_enc.property]; decide
  obtain ⟨o3, ho3, h3l⟩ := vec_push_p o2 pub.transition.output_lane (by rw [h2l']; decide)
  have h3l' : o3.val.length = 325 := by rw [h3l, List.length_append, List.length_singleton, h2l']
  obtain ⟨o4, ho4, h4l⟩ := vec_extend_from_slice_p o3 (Array.to_slice (core.num.U64.to_le_bytes pub.transition.checkpoint_sequence))
    (by rw [h3l', Array.val_to_slice, (core.num.U64.to_le_bytes _).property]; change 325 + 8 ≤ 2 ^ 30; decide)
  have h4l' : o4.val.length = 333 := by rw [h4l, List.length_append, h3l', Array.val_to_slice, (core.num.U64.to_le_bytes _).property]; decide
  obtain ⟨o5, ho5, h5l⟩ := vec_extend_from_slice_p o4 (Array.to_slice (core.num.U64.to_le_bytes pub.transition.live_snapshot.sequence))
    (by rw [h4l', Array.val_to_slice, (core.num.U64.to_le_bytes _).property]; change 333 + 8 ≤ 2 ^ 30; decide)
  have h5l' : o5.val.length = 341 := by rw [h5l, List.length_append, h4l', Array.val_to_slice, (core.num.U64.to_le_bytes _).property]; decide
  obtain ⟨o6, ho6, h6l⟩ := vec_extend_from_slice_p o5 (Array.to_slice live_enc)
    (by rw [h5l', Array.val_to_slice, live_enc.property]; change 341 + 848 ≤ 2 ^ 30; decide)
  have h6l' : o6.val.length = 1189 := by rw [h6l, List.length_append, h5l', Array.val_to_slice, live_enc.property]; decide
  obtain ⟨o7, ho7, h7l⟩ := vec_extend_from_slice_p o6 (Array.to_slice after_enc)
    (by rw [h6l', Array.val_to_slice, after_enc.property]; change 1189 + 848 ≤ 2 ^ 30; decide)
  unfold PairForestTerminalStatement24.encode_public_bytes PairVerifiedAfterstate24.encode at h
  rw [hpay, bind_ok] at h
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok pay_enc) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue pay_enc) from rfl, bind_ok] at h
  dsimp only at h
  have htree_b : TREE_STATE_24_BYTES = Result.ok 848#usize := by
    unfold TREE_STATE_24_BYTES
    have htd : TREE_DEPTH_24 = 20#usize := UScalar.val_eq_imp _ _ tree_depth_val_p
    have hdb : POSEIDON24_DIGEST_BYTES = 40#usize := UScalar.val_eq_imp _ _ (by simp only [POSEIDON24_DIGEST_BYTES])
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
  have hpay_bytes_val : PAYMENT_STATEMENT_24_BYTES.val = 316 := by simp only [PAYMENT_STATEMENT_24_BYTES]; rfl
  have hcap : (((((Usize.wrapping_add 8#usize PAYMENT_STATEMENT_24_BYTES).wrapping_add 1#usize).wrapping_add
      8#usize).wrapping_add 8#usize).wrapping_add (Usize.wrapping_mul 2#usize 848#usize)) = 2037#usize := by
    apply UScalar.val_eq_imp
    simp only [Usize.wrapping_add_val_eq, Usize.wrapping_mul_val_eq, UScalar.size_def, hpay_bytes_val,
      show (8#usize).val = 8 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl, show (848#usize).val = 848 from rfl]
    rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.numBits, hb]
  rw [hlive, bind_ok, hafter, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift,
      htree_b, bind_ok, bind_lift, bind_lift, bind_lift, hcap,
      ho1, bind_ok, bind_lift, ho2, bind_ok, ho3, bind_ok, bind_lift, bind_lift,
      ho4, bind_ok, bind_lift, bind_lift, ho5, bind_ok, bind_lift, ho6, bind_ok,
      bind_lift, ho7, bind_ok] at h
  have hv_eq : v = o7 := (core.result.Result.Ok.inj (Result.ok_injective h)).symm
  subst hv_eq
  refine ⟨pay_enc, live_enc, after_enc, hpay, hlive, hafter, ?_, ?_, ?_⟩
  · rw [h7l, h6l, h5l, h4l, h3l, h2l]
    simp only [List.append_assoc, Array.val_to_slice]
    rw [drop_append_right _ _ _ (by omega), h1l', Nat.sub_self, List.drop_zero,
        List.take_append_of_le_length (by rw [pay_enc.property]; decide),
        List.take_of_length_le (by rw [pay_enc.property]; decide)]
  · rw [h7l, h6l]
    simp only [List.append_assoc, Array.val_to_slice]
    rw [drop_append_right _ _ _ (by omega), h5l', Nat.sub_self, List.drop_zero,
        List.take_append_of_le_length (by rw [live_enc.property]; decide),
        List.take_of_length_le (by rw [live_enc.property]; decide)]
  · rw [h7l]
    simp only [Array.val_to_slice]
    rw [drop_append_right _ _ _ (by omega), h6l', Nat.sub_self, List.drop_zero,
        List.take_of_length_le (by rw [after_enc.property]; decide)]

private theorem model_state_slices (n : ℕ) (root : Payment.Digest) (f : ℕ → Payment.Digest) :
    let st := Exchange.Strict.Run.state n root f
    st.take 8 = Exchange.Strict.Run.u64 n ∧
    (st.drop 8).take 40 = Exchange.Strict.Run.encodeWords root ∧
    ∀ j : Fin 20, (st.drop (48 + 40 * j.val)).take 40 = Exchange.Strict.Run.encodeWords (f j.val) := by
  intro st
  have hu8 : (Exchange.Strict.Run.u64 n).length = 8 := by unfold Exchange.Strict.Run.u64 le32; simp
  have hr40 : (Exchange.Strict.Run.encodeWords root).length = 40 :=
    (Exchange.Strict.Run.encodedLength root).trans (by decide)
  refine ⟨?_, ?_, ?_⟩
  · unfold st Exchange.Strict.Run.state
    rw [List.append_assoc, List.take_append_of_le_length (by rw [hu8]), List.take_of_length_le (by rw [hu8])]
  · unfold st Exchange.Strict.Run.state
    rw [List.append_assoc, drop_append_right _ _ _ (by rw [hu8]), hu8, Nat.sub_self, List.drop_zero,
        List.take_append_of_le_length (by rw [hr40]), List.take_of_length_le (by rw [hr40])]
  · intro j
    unfold st Exchange.Strict.Run.state
    have h48 : (Exchange.Strict.Run.u64 n ++ Exchange.Strict.Run.encodeWords root).length = 48 := by
      rw [List.length_append, hu8, hr40]
    rw [drop_append_right _ _ _ (by omega), h48, Nat.add_sub_cancel_left]
    have hdrop4 : ∀ (m : ℕ) (g : Fin m → Bytes), (∀ q, (g q).length = 4) →
        ∀ (a b : ℕ) (hab : a + b ≤ m),
          (((List.ofFn g).flatten.drop (4 * a)).take (4 * b)) =
            (List.ofFn fun k : Fin b => g ⟨a + k.val, by omega⟩).flatten := by
      intro m g hg a b hab
      have hlen_fn : ∀ {r : ℕ} (h : Fin r → Bytes), (∀ q, (h q).length = 4) → (List.ofFn h).flatten.length = 4 * r := by
        intro r; induction r with
        | zero => intro _ _; simp
        | succ r ih => intro h hh; rw [List.ofFn_succ, List.flatten_cons, List.length_append, hh 0, ih _ (fun q => hh q.succ)]; omega
      apply List.ext_getElem
      · rw [List.length_take, List.length_drop, hlen_fn g hg, hlen_fn _ (fun _ => hg _)]; omega
      · intro r hr1 hr2
        have hr4b : r < 4 * b := by rw [hlen_fn _ (fun _ => hg _)] at hr2; exact hr2
        have hget : ∀ {s : ℕ} (h : Fin s → Bytes) (hh : ∀ q, (h q).length = 4) (idx : ℕ) (hidx : idx < 4 * s),
            ((List.ofFn h).flatten)[idx]'(by rw [hlen_fn h hh]; exact hidx) =
              (h ⟨idx / 4, by omega⟩)[idx % 4]'(by rw [hh]; omega) := by
          intro s; induction s with
          | zero => intro _ _ _ hidx; omega
          | succ s ih =>
            intro h hh idx hidx
            simp only [List.ofFn_succ, List.flatten_cons]
            by_cases h4 : idx < 4
            · rw [List.getElem_append_left (by rw [hh 0]; exact h4)]
              have hdiv : idx / 4 = 0 := Nat.div_eq_of_lt h4
              have hmod : idx % 4 = idx := Nat.mod_eq_of_lt h4
              simp [hdiv, hmod]
            · rw [List.getElem_append_right (by rw [hh 0]; omega)]
              have := ih (fun q => h q.succ) (fun q => hh q.succ) (idx - 4) (by omega)
              simp only [hh 0]
              rw [this]
              have hdiv : (idx - 4) / 4 + 1 = idx / 4 := by omega
              have hmod : (idx - 4) % 4 = idx % 4 := by omega
              simp only [Fin.succ_mk, hdiv, hmod]
        rw [List.getElem_take, List.getElem_drop, hget g hg (4 * a + r) (by omega), hget _ (fun _ => hg _) r hr4b]
        congr 1
        · congr 1; apply Fin.ext; dsimp only; omega
        · omega
    unfold Exchange.Strict.Run.encodeWords
    have h1 := hdrop4 (20 * 10) (fun i : Fin (20 * 10) =>
        le32 (let p := (finProdFinEquiv (m := 20) (n := 10)).symm i; f p.1.val p.2).val)
      (fun _ => by unfold le32; simp) (10 * j.val) 10 (by omega)
    rw [show 4 * (10 * j.val) = 40 * j.val by omega, show 4 * 10 = 40 by decide] at h1
    rw [h1]
    apply congrArg List.flatten; apply congrArg List.ofFn; funext k
    have heq : (finProdFinEquiv (m := 20) (n := 10)).symm ⟨10 * j.val + k.val, by have := j.isLt; have := k.isLt; omega⟩ = (j, k) := by
      apply (finProdFinEquiv (m := 20) (n := 10)).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      change 10 * j.val + k.val = (finProdFinEquiv (m := 20) (n := 10) (j, k)).val
      simp [finProdFinEquiv]; omega
    rw [heq]

private theorem model_publicBytes_slices (u : Payment.Public) (e : Exchange.Strict.Run.Envelope) :
    let bs := Exchange.Strict.Run.publicBytes u e
    (bs.drop 8).take 316 = Exchange.Strict.Run.payment u e ∧
    (bs.drop 341).take 848 = Exchange.Strict.Run.state u.appendIndex u.current u.frontier ∧
    (bs.drop 1189).take 848 = Exchange.Strict.Run.state u.next u.nextRoot u.after := by
  intro bs
  have h8 : ("ASF24V01".toUTF8.data.toList).length = 8 := by decide
  have hp : (Exchange.Strict.Run.payment u e).length = 316 := (Exchange.Strict.Run.sizes u e).1
  have hu8 : ∀ n, (Exchange.Strict.Run.u64 n).length = 8 := fun _ => by unfold Exchange.Strict.Run.u64 le32; simp
  have hs848 : ∀ n r f, (Exchange.Strict.Run.state n r f).length = 848 := fun _ _ _ => by
    unfold Exchange.Strict.Run.state
    rw [List.length_append, List.length_append, hu8, Exchange.Strict.Run.encodedLength, Exchange.Strict.Run.encodedLength]
  refine ⟨?_, ?_, ?_⟩
  · unfold bs Exchange.Strict.Run.publicBytes
    simp only [List.append_assoc]
    rw [drop_append_right _ _ _ (by rw [h8]), h8, Nat.sub_self, List.drop_zero,
        List.take_append_of_le_length (by rw [hp]), List.take_of_length_le (by rw [hp])]
  · unfold bs Exchange.Strict.Run.publicBytes
    have hpre : ("ASF24V01".toUTF8.data.toList ++ Exchange.Strict.Run.payment u e ++
        [(u.nullifier 0).val.toUInt8 &&& 7] ++ Exchange.Strict.Run.u64 e.anchorSequence.val ++
        Exchange.Strict.Run.u64 u.sequenceNumber).length = 341 := by
      simp only [List.length_append, List.length_singleton, h8, hp, hu8]
    rw [List.append_assoc _ (Exchange.Strict.Run.state u.appendIndex u.current u.frontier) _,
        drop_append_right _ _ _ (by rw [hpre]), hpre, Nat.sub_self, List.drop_zero,
        List.take_append_of_le_length (by rw [hs848]), List.take_of_length_le (by rw [hs848])]
  · unfold bs Exchange.Strict.Run.publicBytes
    have hpre : ("ASF24V01".toUTF8.data.toList ++ Exchange.Strict.Run.payment u e ++
        [(u.nullifier 0).val.toUInt8 &&& 7] ++ Exchange.Strict.Run.u64 e.anchorSequence.val ++
        Exchange.Strict.Run.u64 u.sequenceNumber ++
        Exchange.Strict.Run.state u.appendIndex u.current u.frontier).length = 1189 := by
      simp only [List.length_append, List.length_singleton, h8, hp, hu8, hs848]
    rw [drop_append_right _ _ _ (by rw [hpre]), hpre, Nat.sub_self, List.drop_zero,
        List.take_of_length_le (by rw [hs848])]

private theorem slice_append_mid (p q r : Bytes) (n m : ℕ) (hp : p.length = n) (hq : q.length = m) :
    (((p ++ q ++ r).drop n).take m) = q := by
  rw [List.append_assoc, drop_append_right _ _ _ (by omega), hp, Nat.sub_self, List.drop_zero,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem model_payment_slices (u : Payment.Public) (e : Exchange.Strict.Run.Envelope) :
    let pm := Exchange.Strict.Run.payment u e
    pm.take 8 = (if u.transfer then "ASP24PT1" else "ASP24WD1").toUTF8.data.toList ∧
    (pm.drop 80).take 4 = le32 u.asset.val ∧
    (pm.drop 84).take 40 = Exchange.Strict.Run.encodeWords u.anchor ∧
    (pm.drop 124).take 40 = Exchange.Strict.Run.encodeWords u.nullifier ∧
    (u.transfer = true → (pm.drop 164).take 40 = Exchange.Strict.Run.encodeWords u.recipient) ∧
    (u.transfer = false → (pm.drop 164).take 4 = le32 u.amount.val) ∧
    (pm.drop 204).take 40 = Exchange.Strict.Run.encodeWords u.change ∧
    (pm.drop 244).take 4 = le32 u.fee.val := by
  intro pm
  have hm8 : ((if u.transfer then "ASP24PT1" else "ASP24WD1").toUTF8.data.toList).length = 8 := by
    cases u.transfer <;> decide
  have ha32 : ∀ a, (Exchange.Strict.Run.addr a).length = 32 := fun _ => by simp [Exchange.Strict.Run.addr]
  have hu8 : ∀ n, (Exchange.Strict.Run.u64 n).length = 8 := fun _ => by unfold Exchange.Strict.Run.u64 le32; simp
  have hl4 : ∀ n, (le32 n).length = 4 := fun _ => by unfold le32; simp
  have he40 : ∀ d : Payment.Digest, (Exchange.Strict.Run.encodeWords d).length = 40 := fun d =>
    (Exchange.Strict.Run.encodedLength d).trans (by decide)
  have hmid40 : (if u.transfer then Exchange.Strict.Run.encodeWords u.recipient
      else le32 u.amount.val ++ Exchange.Strict.Run.addr u.destination ++ le32 0).length = 40 := by
    cases u.transfer
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, hl4, ha32]
    · simp only [↓reduceIte, he40]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pm Exchange.Strict.Run.payment
    simp only [List.append_assoc]
    rw [List.take_append_of_le_length (by rw [hm8]), List.take_of_length_le (by rw [hm8])]
  · unfold pm Exchange.Strict.Run.payment
    have h1 := slice_append_mid
      ((if u.transfer then "ASP24PT1" else "ASP24WD1").toUTF8.data.toList ++
        Exchange.Strict.Run.addr u.pool ++ Exchange.Strict.Run.addr u.domain ++
        Exchange.Strict.Run.u64 e.anchorSequence.val)
      (le32 u.asset.val)
      (Exchange.Strict.Run.encodeWords u.anchor ++ Exchange.Strict.Run.encodeWords u.nullifier ++
        (if u.transfer then Exchange.Strict.Run.encodeWords u.recipient
          else le32 u.amount.val ++ Exchange.Strict.Run.addr u.destination ++ le32 0) ++
        Exchange.Strict.Run.encodeWords u.change ++ le32 u.fee.val ++
        Exchange.Strict.Run.addr u.payout ++ Exchange.Strict.Run.addr e.delivery ++ le32 e.expiry.val)
      80 4 (by simp only [List.length_append, hm8, ha32, hu8]) (hl4 _)
    simpa only [List.append_assoc] using h1
  · unfold pm Exchange.Strict.Run.payment
    have h1 := slice_append_mid
      ((if u.transfer then "ASP24PT1" else "ASP24WD1").toUTF8.data.toList ++
        Exchange.Strict.Run.addr u.pool ++ Exchange.Strict.Run.addr u.domain ++
        Exchange.Strict.Run.u64 e.anchorSequence.val ++ le32 u.asset.val)
      (Exchange.Strict.Run.encodeWords u.anchor)
      (Exchange.Strict.Run.encodeWords u.nullifier ++
        (if u.transfer then Exchange.Strict.Run.encodeWords u.recipient
          else le32 u.amount.val ++ Exchange.Strict.Run.addr u.destination ++ le32 0) ++
        Exchange.Strict.Run.encodeWords u.change ++ le32 u.fee.val ++
        Exchange.Strict.Run.addr u.payout ++ Exchange.Strict.Run.addr e.delivery ++ le32 e.expiry.val)
      84 40 (by simp only [List.length_append, hm8, ha32, hu8, hl4]) (he40 _)
    simpa only [List.append_assoc] using h1
  · unfold pm Exchange.Strict.Run.payment
    have h1 := slice_append_mid
      ((if u.transfer then "ASP24PT1" else "ASP24WD1").toUTF8.data.toList ++
        Exchange.Strict.Run.addr u.pool ++ Exchange.Strict.Run.addr u.domain ++
        Exchange.Strict.Run.u64 e.anchorSequence.val ++ le32 u.asset.val ++
        Exchange.Strict.Run.encodeWords u.anchor)
      (Exchange.Strict.Run.encodeWords u.nullifier)
      ((if u.transfer then Exchange.Strict.Run.encodeWords u.recipient
          else le32 u.amount.val ++ Exchange.Strict.Run.addr u.destination ++ le32 0) ++
        Exchange.Strict.Run.encodeWords u.change ++ le32 u.fee.val ++
        Exchange.Strict.Run.addr u.payout ++ Exchange.Strict.Run.addr e.delivery ++ le32 e.expiry.val)
      124 40 (by simp only [List.length_append, hm8, ha32, hu8, hl4, he40]) (he40 _)
    simpa only [List.append_assoc] using h1
  · intro ht; unfold pm Exchange.Strict.Run.payment
    simp only [ht, ↓reduceIte]
    have h1 := slice_append_mid
      ("ASP24PT1".toUTF8.data.toList ++ Exchange.Strict.Run.addr u.pool ++
        Exchange.Strict.Run.addr u.domain ++ Exchange.Strict.Run.u64 e.anchorSequence.val ++
        le32 u.asset.val ++ Exchange.Strict.Run.encodeWords u.anchor ++
        Exchange.Strict.Run.encodeWords u.nullifier)
      (Exchange.Strict.Run.encodeWords u.recipient)
      (Exchange.Strict.Run.encodeWords u.change ++ le32 u.fee.val ++
        Exchange.Strict.Run.addr u.payout ++ Exchange.Strict.Run.addr e.delivery ++ le32 e.expiry.val)
      164 40 (by simp only [List.length_append, show ("ASP24PT1".toUTF8.data.toList).length = 8 by decide, ha32, hu8, hl4, he40]) (he40 _)
    simpa only [List.append_assoc] using h1
  · intro hf; unfold pm Exchange.Strict.Run.payment
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have h1 := slice_append_mid
      ("ASP24WD1".toUTF8.data.toList ++ Exchange.Strict.Run.addr u.pool ++
        Exchange.Strict.Run.addr u.domain ++ Exchange.Strict.Run.u64 e.anchorSequence.val ++
        le32 u.asset.val ++ Exchange.Strict.Run.encodeWords u.anchor ++
        Exchange.Strict.Run.encodeWords u.nullifier)
      (le32 u.amount.val)
      (Exchange.Strict.Run.addr u.destination ++ le32 0 ++
        Exchange.Strict.Run.encodeWords u.change ++ le32 u.fee.val ++
        Exchange.Strict.Run.addr u.payout ++ Exchange.Strict.Run.addr e.delivery ++ le32 e.expiry.val)
      164 4 (by simp only [List.length_append, show ("ASP24WD1".toUTF8.data.toList).length = 8 by decide, ha32, hu8, hl4, he40]) (hl4 _)
    simpa only [List.append_assoc] using h1
  · unfold pm Exchange.Strict.Run.payment
    have h1 := slice_append_mid
      ((if u.transfer then "ASP24PT1" else "ASP24WD1").toUTF8.data.toList ++
        Exchange.Strict.Run.addr u.pool ++ Exchange.Strict.Run.addr u.domain ++
        Exchange.Strict.Run.u64 e.anchorSequence.val ++ le32 u.asset.val ++
        Exchange.Strict.Run.encodeWords u.anchor ++ Exchange.Strict.Run.encodeWords u.nullifier ++
        (if u.transfer then Exchange.Strict.Run.encodeWords u.recipient
          else le32 u.amount.val ++ Exchange.Strict.Run.addr u.destination ++ le32 0))
      (Exchange.Strict.Run.encodeWords u.change)
      (le32 u.fee.val ++ Exchange.Strict.Run.addr u.payout ++ Exchange.Strict.Run.addr e.delivery ++ le32 e.expiry.val)
      204 40 (by simp only [List.length_append, hm8, ha32, hu8, hl4, he40, hmid40]) (he40 _)
    simpa only [List.append_assoc] using h1
  · unfold pm Exchange.Strict.Run.payment
    have h1 := slice_append_mid
      ((if u.transfer then "ASP24PT1" else "ASP24WD1").toUTF8.data.toList ++
        Exchange.Strict.Run.addr u.pool ++ Exchange.Strict.Run.addr u.domain ++
        Exchange.Strict.Run.u64 e.anchorSequence.val ++ le32 u.asset.val ++
        Exchange.Strict.Run.encodeWords u.anchor ++ Exchange.Strict.Run.encodeWords u.nullifier ++
        (if u.transfer then Exchange.Strict.Run.encodeWords u.recipient
          else le32 u.amount.val ++ Exchange.Strict.Run.addr u.destination ++ le32 0) ++
        Exchange.Strict.Run.encodeWords u.change)
      (le32 u.fee.val)
      (Exchange.Strict.Run.addr u.payout ++ Exchange.Strict.Run.addr e.delivery ++ le32 e.expiry.val)
      244 4 (by simp only [List.length_append, hm8, ha32, hu8, hl4, he40, hmid40]) (hl4 _)
    simpa only [List.append_assoc] using h1

/-- From `pub.encode_public_bytes = .ok (.Ok v)` and exact byte agreement with `Wire.statement pay`,
deduce both `PaymentPublic24Valid pub.payment` and `StatementMatch pub (Wire.statement pay).statement`. -/
theorem public_bytes_decode
    (pub : PairForestTerminalStatement24) (pay : Wire.PublicPayment) (v : alloc.vec.Vec U8)
    (hpub : pub.encode_public_bytes = Result.ok (.Ok v))
    (hbytes : ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes) :
    PaymentPublic24Valid pub.payment ∧
    V2.Prover8.Term.StatementMatch pub (Wire.statement pay).statement := by
  have hv := payment_public24_valid_of_encode_public_bytes pub v hpub
  rw [Wire.statementBytes pay] at hbytes
  obtain ⟨pay_enc, live_enc, after_enc, hpay_ok, hlive_ok, hafter_ok, hv_pay, hv_live, hv_after⟩ :=
    encode_public_bytes_decomp pub v hpub
  have hmb := model_publicBytes_slices pay.data pay.envelope
  have hbytes_take : ∀ a b, ProverRefine2.bytes ((v.val.drop a).take b) =
      ((Exchange.Strict.Run.publicBytes pay.data pay.envelope).drop a).take b := fun a b => by
    rw [← hbytes]; unfold ProverRefine2.bytes; rw [List.map_take, List.map_drop]
  have hpay_eq : ProverRefine2.bytes pay_enc.val = Exchange.Strict.Run.payment pay.data pay.envelope := by
    rw [← hv_pay, hbytes_take 8 316, hmb.1]
  have hlive_eq : ProverRefine2.bytes live_enc.val =
      Exchange.Strict.Run.state pay.data.appendIndex pay.data.current pay.data.frontier := by
    rw [← hv_live, hbytes_take 341 848, hmb.2.1]
  have hafter_eq : ProverRefine2.bytes after_enc.val =
      Exchange.Strict.Run.state pay.data.next pay.data.nextRoot pay.data.after := by
    rw [← hv_after, hbytes_take 1189 848, hmb.2.2]
  have hlive_sl := incremental_merkle_tree24_encode_bytes _ live_enc hlive_ok
  have hafter_sl := incremental_merkle_tree24_encode_bytes _ after_enc hafter_ok
  have hmlive := model_state_slices pay.data.appendIndex pay.data.current pay.data.frontier
  have hmafter := model_state_slices pay.data.next pay.data.nextRoot pay.data.after
  have hmpay := model_payment_slices pay.data pay.envelope
  have hslice_eq : ∀ {l1 : List U8} {l2 : Bytes}, ProverRefine2.bytes l1 = l2 →
      ∀ a b, ProverRefine2.bytes ((l1.drop a).take b) = (l2.drop a).take b := fun h a b => by
    rw [← h]; unfold ProverRefine2.bytes; rw [List.map_take, List.map_drop]
  have hm31_of_le32 : ∀ (x : M31) (m : M), le32 x.val = le32 m.val → CanonM31 x ∧ absM31 x = m := fun x m h => by
    have hve : x.val = m.val := le32_inj (by have := x.hBounds; change _ < 2 ^ 32 at this; exact this)
      (by have hlt := m.val_lt; have hp : V2.Sound.p = 2147483647 := rfl; change _ < V2.Sound.p at hlt; omega) h
    exact ⟨by unfold CanonM31; rw [hve]; exact m.val_lt, by unfold absM31; rw [hve]; exact ZMod.natCast_zmod_val m⟩
  have hstmt_eq : (Wire.statement pay).statement = pay.data.toStatement := rfl
  have happ : pub.transition.live_snapshot.next_pair_index.val = (Wire.statement pay).statement.appendIndex := by
    have h1 : Exchange.Strict.Run.u64 pub.transition.live_snapshot.next_pair_index.val =
        Exchange.Strict.Run.u64 pay.data.appendIndex := by
      rw [← hlive_sl.1, ← hmlive.1]
      simpa only [List.drop_zero] using hslice_eq hlive_eq 0 8
    have hlt1 := pub.transition.live_snapshot.next_pair_index.hBounds
    change pub.transition.live_snapshot.next_pair_index.val < 2 ^ 64 at hlt1
    have hlt2 : pay.data.appendIndex < 2 ^ 64 := by
      have := pay.valid.2.1.2.2.2.1; omega
    exact u64_inj hlt1 hlt2 h1
  have hnr : DigestM31Match pub.transition.candidate_afterstate.next_root (Wire.statement pay).statement.nextRoot := by
    rw [hstmt_eq]; apply digest_match_of_bytes
    rw [← hafter_sl.2.1, ← hmafter.2.1]
    exact hslice_eq hafter_eq 8 40
  have hfr : ∀ j : Fin 20, ∃ a, pub.transition.live_snapshot.frontier.val[j.val]? = some a ∧
      DigestM31Match a ((Wire.statement pay).statement.frontier j.val) := fun j => by
    rw [hstmt_eq]
    have hlt : j.val < pub.transition.live_snapshot.frontier.val.length := by
      rw [pub.transition.live_snapshot.frontier.property]; exact j.isLt
    refine ⟨_, List.getElem?_eq_getElem hlt, digest_match_of_bytes _ _ ?_⟩
    rw [← hlive_sl.2.2 j, ← hmlive.2.2 j]
    exact hslice_eq hlive_eq (48 + 40 * j.val) 40
  have haft : ∀ j : Fin 20, ∃ a, pub.transition.candidate_afterstate.next_frontier.val[j.val]? = some a ∧
      DigestM31Match a ((Wire.statement pay).statement.after j.val) := fun j => by
    rw [hstmt_eq]
    have hlt : j.val < pub.transition.candidate_afterstate.next_frontier.val.length := by
      rw [pub.transition.candidate_afterstate.next_frontier.property]; exact j.isLt
    refine ⟨_, List.getElem?_eq_getElem hlt, digest_match_of_bytes _ _ ?_⟩
    rw [← hafter_sl.2.2 j, ← hmafter.2.2 j]
    exact hslice_eq hafter_eq (48 + 40 * j.val) 40
  refine ⟨hv, ⟨?_, happ, hnr, hfr, haft⟩⟩
  rw [hstmt_eq]
  cases hp : pub.payment with
  | PrivateTransfer q =>
    rw [hp] at hpay_ok
    have hpay_sl := payment_public24_encode_slices_pt q pay_enc hpay_ok
    have htag : "ASP24PT1".toUTF8.data.toList = (if pay.data.transfer then "ASP24PT1" else "ASP24WD1").toUTF8.data.toList := by
      rw [← hpay_sl.1, ← hmpay.1]
      simpa only [List.drop_zero] using hslice_eq hpay_eq 0 8
    have htr : pay.data.transfer = true := by
      cases htf : pay.data.transfer
      · rw [htf] at htag; simp at htag; exact absurd htag (by decide)
      · rfl
    have hass := hm31_of_le32 q.asset_id pay.data.asset (by rw [← hpay_sl.2.1, ← hmpay.2.1]; exact hslice_eq hpay_eq 80 4)
    have hfee := hm31_of_le32 q.fee_amount pay.data.fee (by rw [← hpay_sl.2.2.2.2.2.2.1, ← hmpay.2.2.2.2.2.2.2]; exact hslice_eq hpay_eq 244 4)
    have hanc := digest_match_of_bytes q.anchor_root pay.data.anchor (by rw [← hpay_sl.2.2.1, ← hmpay.2.2.1]; exact hslice_eq hpay_eq 84 40)
    have hnul := digest_match_of_bytes q.nullifier pay.data.nullifier (by rw [← hpay_sl.2.2.2.1, ← hmpay.2.2.2.1]; exact hslice_eq hpay_eq 124 40)
    have hrec := digest_match_of_bytes q.recipient_commitment pay.data.recipient (by rw [← hpay_sl.2.2.2.2.1, ← hmpay.2.2.2.2.1 htr]; exact hslice_eq hpay_eq 164 40)
    have hchg := digest_match_of_bytes q.change_commitment pay.data.change (by rw [← hpay_sl.2.2.2.2.2.1, ← hmpay.2.2.2.2.2.2.1]; exact hslice_eq hpay_eq 204 40)
    exact ⟨htr, hass.1, hass.2, hfee.1, hfee.2, hanc, hnul, hrec, hchg⟩
  | Withdrawal q =>
    rw [hp] at hpay_ok
    have hpay_sl := payment_public24_encode_slices_wd q pay_enc hpay_ok
    have htag : "ASP24WD1".toUTF8.data.toList = (if pay.data.transfer then "ASP24PT1" else "ASP24WD1").toUTF8.data.toList := by
      rw [← hpay_sl.1, ← hmpay.1]
      simpa only [List.drop_zero] using hslice_eq hpay_eq 0 8
    have htr : pay.data.transfer = false := by
      cases htf : pay.data.transfer
      · rfl
      · rw [htf] at htag; simp at htag; exact absurd htag (by decide)
    have hass := hm31_of_le32 q.asset_id pay.data.asset (by rw [← hpay_sl.2.1, ← hmpay.2.1]; exact hslice_eq hpay_eq 80 4)
    have hfee := hm31_of_le32 q.fee_amount pay.data.fee (by rw [← hpay_sl.2.2.2.2.2.2.1, ← hmpay.2.2.2.2.2.2.2]; exact hslice_eq hpay_eq 244 4)
    have hamt := hm31_of_le32 q.amount pay.data.amount (by rw [← hpay_sl.2.2.2.2.1, ← hmpay.2.2.2.2.2.1 htr]; exact hslice_eq hpay_eq 164 4)
    have hanc := digest_match_of_bytes q.anchor_root pay.data.anchor (by rw [← hpay_sl.2.2.1, ← hmpay.2.2.1]; exact hslice_eq hpay_eq 84 40)
    have hnul := digest_match_of_bytes q.nullifier pay.data.nullifier (by rw [← hpay_sl.2.2.2.1, ← hmpay.2.2.2.1]; exact hslice_eq hpay_eq 124 40)
    have hchg := digest_match_of_bytes q.change_commitment pay.data.change (by rw [← hpay_sl.2.2.2.2.2.1, ← hmpay.2.2.2.2.2.2.1]; exact hslice_eq hpay_eq 204 40)
    exact ⟨htr, hass.1, hass.2, hfee.1, hfee.2, hamt.1, hamt.2, hanc, hnul, hchg⟩

#print axioms payment_public24_valid_of_validate
#print axioms payment_public24_valid_of_encode_public_bytes
#print axioms public_bytes_decode

end V2.Coupling.Fifteen.Arith
