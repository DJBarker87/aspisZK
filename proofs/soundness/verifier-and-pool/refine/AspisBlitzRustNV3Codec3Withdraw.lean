import AspisBlitzRustNV3Codec2Reg
import Mathlib.Tactic.IntervalCases

/-! Codec 4 + digest inverse (JOB nonvac2):
- `nv_decode_digest_canonical`: inverse of `nv_encode_digest_canonical` on canonical digests.
- `nv_payment_digest_is_canonical`: `payment_relation.digest_is_canonical` on canonical digests.
- `nv_encode_withdrawal_ok`: `∃ wOut, encode_pool_v1_withdrawal_public_v1 (nvWithdrawalPub d) = .ok (.Ok wOut)`
  for abstract `d : HonestSpend.Data`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std AspisX1
open AspisRefine AspisRefine.Semantic
open aspis_statement.atomic_statement
open aspis_statement.pool_v1.payment_relation
attribute [local instance] Classical.propDecidable

/-! ### Digest inverse (`decode_digest_canonical`) and `payment_relation.digest_is_canonical` -/

theorem nv_m31_lt_P (x : U32) (hx : CanonM31 x) : x < aspis_core.field.P := by
  unfold aspis_core.field.P
  rw [UScalar.lt_equiv]
  exact hx

theorem nv_m31_bytes_canonical (x : U32) (hx : CanonM31 x) :
    aspis_core.field.M31.from_le_bytes (core.num.U32.to_le_bytes x) = .ok (some x) := by
  have hlt := nv_m31_lt_P x hx
  simp [aspis_core.field.M31.from_le_bytes, Aeneas.Std.lift, nv_u32_bytes_roundtrip]
  simpa only [UScalar.lt_equiv] using hlt

theorem nv_digest_eight (a : Array U32 8#usize) :
    a = Array.make 8#usize [nvDigestAt a 0, nvDigestAt a 1, nvDigestAt a 2, nvDigestAt a 3,
      nvDigestAt a 4, nvDigestAt a 5, nvDigestAt a 6, nvDigestAt a 7] := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · have := a.property; scalar_tac
  · intro i hi hi'
    have hb : i < 8 := by have := a.property; scalar_tac
    interval_cases i <;> rfl

private theorem nv_word_len4 (w : U32) : (core.num.U32.to_le_bytes w).val.length = 4 := by
  have := (core.num.U32.to_le_bytes w).property; scalar_tac

private def nvDigestBytes8 (a0 a1 a2 a3 a4 a5 a6 a7 : U32) : Array U8 32#usize :=
  Array.from (([a0,a1,a2,a3,a4,a5,a6,a7].map (fun x => (core.num.U32.to_le_bytes x).val)).flatten)
    (by simp [core.num.U32.to_le_bytes])

private theorem nv_decode_digest_eight (a0 a1 a2 a3 a4 a5 a6 a7 : U32)
    (h0 : CanonM31 a0) (h1 : CanonM31 a1) (h2 : CanonM31 a2) (h3 : CanonM31 a3)
    (h4 : CanonM31 a4) (h5 : CanonM31 a5) (h6 : CanonM31 a6) (h7 : CanonM31 a7) :
    decode_digest_canonical (nvDigestBytes8 a0 a1 a2 a3 a4 a5 a6 a7) =
      .ok (.Ok (Array.make 8#usize [a0,a1,a2,a3,a4,a5,a6,a7])) := by
  have mk_w : ∀ (x : U32) (c0 c1 c2 c3 : U8),
      (core.num.U32.to_le_bytes x).val = [c0,c1,c2,c3] → CanonM31 x →
      aspis_core.field.M31.from_le_bytes (Array.make 4#usize [c0,c1,c2,c3]) = .ok (some x) := by
    intro x c0 c1 c2 c3 hs hcx
    have he : Array.make 4#usize [c0,c1,c2,c3] = core.num.U32.to_le_bytes x := by
      apply Aeneas.Std.Array.ext; simpa using hs.symm
    rw [he]; exact nv_m31_bytes_canonical x hcx
  obtain ⟨b0,b1,b2,b3, hs0⟩ := List.length_eq_four.mp (nv_word_len4 a0)
  obtain ⟨b4,b5,b6,b7, hs1⟩ := List.length_eq_four.mp (nv_word_len4 a1)
  obtain ⟨b8,b9,b10,b11, hs2⟩ := List.length_eq_four.mp (nv_word_len4 a2)
  obtain ⟨b12,b13,b14,b15, hs3⟩ := List.length_eq_four.mp (nv_word_len4 a3)
  obtain ⟨b16,b17,b18,b19, hs4⟩ := List.length_eq_four.mp (nv_word_len4 a4)
  obtain ⟨b20,b21,b22,b23, hs5⟩ := List.length_eq_four.mp (nv_word_len4 a5)
  obtain ⟨b24,b25,b26,b27, hs6⟩ := List.length_eq_four.mp (nv_word_len4 a6)
  obtain ⟨b28,b29,b30,b31, hs7⟩ := List.length_eq_four.mp (nv_word_len4 a7)
  have hw0 := mk_w _ _ _ _ _ hs0 h0
  have hw1 := mk_w _ _ _ _ _ hs1 h1
  have hw2 := mk_w _ _ _ _ _ hs2 h2
  have hw3 := mk_w _ _ _ _ _ hs3 h3
  have hw4 := mk_w _ _ _ _ _ hs4 h4
  have hw5 := mk_w _ _ _ _ _ hs5 h5
  have hw6 := mk_w _ _ _ _ _ hs6 h6
  have hw7 := mk_w _ _ _ _ _ hs7 h7
  simp [decode_digest_canonical, nvDigestBytes8, Array.index_usize, bind_ok,
    hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7,
    hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]

theorem nv_decode_digest_canonical (a : Array U32 8#usize)
    (hc : ∀ x ∈ a.val, CanonM31 x) :
    decode_digest_canonical (nvDigestBytes a) = .ok (.Ok a) := by
  have hmem : ∀ i : Fin 8, CanonM31 (nvDigestAt a i) := by
    intro i; exact hc _ (List.getElem_mem _)
  change decode_digest_canonical (nvDigestBytes8 (nvDigestAt a 0) (nvDigestAt a 1)
    (nvDigestAt a 2) (nvDigestAt a 3) (nvDigestAt a 4) (nvDigestAt a 5)
    (nvDigestAt a 6) (nvDigestAt a 7)) = .ok (.Ok a)
  rw [nv_decode_digest_eight _ _ _ _ _ _ _ _ (hmem 0) (hmem 1) (hmem 2) (hmem 3)
    (hmem 4) (hmem 5) (hmem 6) (hmem 7), ← nv_digest_eight a]

theorem nv_payment_digest_is_canonical (a : Array U32 8#usize)
    (hc : ∀ x ∈ a.val, CanonM31 x) :
    aspis_statement.pool_v1.payment_relation.digest_is_canonical a = .ok true := by
  have hlt : ∀ i : Fin 8, (nvDigestAt a i).val < aspis_core.field.P.val := by
    intro i; exact (UScalar.lt_equiv _ _).mp (nv_m31_lt_P _ (hc _ (List.getElem_mem _)))
  rw [nv_digest_eight a]
  simp [aspis_statement.pool_v1.payment_relation.digest_is_canonical,
    Array.index_usize, bind_ok,
    hlt 0, hlt 1, hlt 2, hlt 3, hlt 4, hlt 5, hlt 6, hlt 7]

/-! ### Codec 4: `encode_pool_v1_withdrawal_public_v1` -/

theorem list_length_setSlice_nv {α : Type} (l s : List α) (i : Nat)
    (h : i + s.length ≤ l.length) : (l.setSlice! i s).length = l.length := by
  simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]; omega

theorem nv_validate_withdrawal_ok (d : HonestSpend.Data)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (hdom : (bytes32Of d.domain).val ≠ List.replicate 32 0#u8)
    (hdest : (bytes32Of d.destination).val ≠ List.replicate 32 0#u8) :
    validate_pool_v1_withdrawal_public_v1 (nvWithdrawalPub d) = .ok (.Ok ()) := by
  have hasset_not_ge : ¬ (m31Of d.asset ≥ aspis_core.field.P) := by
    have hlt := nv_m31_lt_P (m31Of d.asset) (m31Of_canon d.asset)
    simp only [ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv] at hlt ⊢
    omega
  have hcap_val : aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY = .ok 1048576#u64 := by
    unfold aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY
      aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
    rfl
  have hvl : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
    unfold aspis_statement.spend.VALUE_LIMIT; rfl
  have hcap : ¬ (0#u64 > 1048576#u64) := by decide
  have hamt0 : ¬ (1#u32 = 0#u32) := by decide
  have hamt_lim : ¬ (1#u32 ≥ 1073741824#u32) := by decide
  have hfee : aspis_statement.pool_v1.payment_relation.validate_fee
      0#u32 (Array.repeat 32#usize 0#u8) = .ok (.Ok ()) :=
    AspisRefine.Semantic.validate_fee_of_canonical 0#u32 (Array.repeat 32#usize 0#u8)
      (by simp [AspisRefine.Semantic.CanonicalFee]) (by decide)
  unfold validate_pool_v1_withdrawal_public_v1 validate_common withdrawal_common nvWithdrawalPub
  simp only [byte_array_eq_zero_false_nv _ hpool, byte_array_eq_zero_false_nv _ hdom,
    byte_array_eq_zero_false_nv _ hdest, byte_array_eq_self_nv,
    nv_payment_digest_is_canonical _ (digestOf_mem_canon _),
    hasset_not_ge, hcap_val, hvl, hcap, hamt0, hamt_lim, hfee,
    bind_ok, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem nv_encode_withdrawal_ok (d : HonestSpend.Data)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (hdom : (bytes32Of d.domain).val ≠ List.replicate 32 0#u8)
    (hdest : (bytes32Of d.destination).val ≠ List.replicate 32 0#u8) :
    ∃ wOut, encode_pool_v1_withdrawal_public_v1 (nvWithdrawalPub d) = .ok (.Ok wOut) := by
  have hv := nv_validate_withdrawal_ok d hpool hdom hdest
  have ha := nv_encode_digest_canonical (digestOf (HonestSpend.statement d).anchor)
  have hn := nv_encode_digest_canonical (digestOf (HonestSpend.statement d).nullifier)
  have hc := nv_encode_digest_canonical (digestOf (HonestSpend.change d))
  unfold encode_pool_v1_withdrawal_public_v1
  rw [hv]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, encode_common, withdrawal_common,
    nvWithdrawalPub, POOL_V1_PAYMENT_STATEMENT_BYTES]
  generalize hbuf : Array.repeat 284#usize 0#u8 = buf0
  have hlen : buf0.val.length = 284 := by have := buf0.property; scalar_tac
  clear hbuf
  simp [-List.reduceReplicate, bind_ok, Aeneas.Std.uncurry, Aeneas.Std.lift, ha, hn, hc,
    core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
    core.slice.Slice.copy_from_slice, Array.to_slice, Array.from_slice,
    Array.update, Slice.len, Slice.length, Slice.drop, List.slice,
    UScalar.cast, UScalar.tryMk, UScalar.tryMkOpt, Result.ofOption,
    aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant,
    aspis_core.field.M31.to_le_bytes,
    POOL_V1_PAYMENT_STATEMENT_BYTES, POOL_V1_PAYMENT_STATEMENT_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    POOL_OFFSET, DEPLOYMENT_DOMAIN_OFFSET, ANCHOR_SEQUENCE_OFFSET, ANCHOR_ROOT_OFFSET,
    NULLIFIER_OFFSET, ASSET_ID_OFFSET, AMOUNT_OR_RESERVED_OFFSET,
    FIRST_OUTPUT_OR_DESTINATION_OFFSET, SECOND_OUTPUT_OFFSET,
    FEE_AMOUNT_OFFSET, FEE_PAYOUT_OFFSET, DELIVERY_DIGEST_OFFSET,
    list_length_setSlice_nv, hlen]

#check @nv_decode_digest_canonical
#check @nv_encode_withdrawal_ok
#print axioms nv_decode_digest_canonical
#print axioms nv_encode_withdrawal_ok
end AspisBlitzRustNV
end
