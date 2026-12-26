import funds5.Spl
import funds3.SplVaultCustody24
import funds3.Poseidon24Match
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace V2.Funds5
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open V2.Funds2.RuntimeRows24
open AspisV2Pool.pair_forest_w24
variable {p : PK} {a : Slice AI} {ix : Slice U8} {rent : solana_rent.Rent}

open V2.Funds.BoundedCollision V2.Funds2.CheckpointProvenance24
open V2.Funds3.Poseidon24Match
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds3.SplVaultCustody24
abbrev Copy := account_write.AccountCopyV1

-- Port of AspisVaultConservationStatement1 and the symbolic endian lemma
-- used by E2ESplRows.lean:239-261 on archive/e2e-spl2.
def littleEndian1 : List U8 → Nat
  | [] => 0
  | b :: bs => b.val + 256 * littleEndian1 bs

def balance (c : Copy) : Nat :=
  if c.copied_data.deref.val.length = 165 then
    littleEndian1 ((c.copied_data.deref.val.drop 64).take 8) else 0

/-- A symbolic byte-list lemma; no concrete lane or hash is evaluated. -/
theorem little_endian_from_bytes24 (bytes : List U8) :
    (BitVec.fromLEBytes (bytes.map U8.bv)).toNat = littleEndian1 bytes := by
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
    have low : b.val < 256 := by simpa [UScalar.size_def] using b.hSize
    have high := (BitVec.fromLEBytes (bs.map U8.bv)).isLt
    have bound : (BitVec.fromLEBytes (bs.map U8.bv)).toNat * 256 < 2^(8 * (bs.length + 1)) := by
      simp only [List.length_map] at high
      rw [Nat.mul_add,Nat.pow_add]
      norm_num only [Nat.mul_one,Nat.reducePow]
      omega
    change (b.bv.setWidth (8*((bs.map U8.bv).length+1)) |||
      ((BitVec.fromLEBytes (bs.map U8.bv)).setWidth (8*((bs.map U8.bv).length+1)) <<< 8)).toNat =
        b.val + 256 * littleEndian1 bs
    rw [BitVec.toNat_or,BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth]
    simp only [List.length_map,Nat.shiftLeft_eq]
    have highBound : (BitVec.fromLEBytes (bs.map U8.bv)).toNat < 2^(8*(bs.length+1)) := by
      have high' : (BitVec.fromLEBytes (bs.map U8.bv)).toNat < 2^(8*bs.length) := by
        simpa only [List.length_map] using high
      exact lt_of_lt_of_le high' (Nat.pow_le_pow_right (by decide) (by omega))
    have lowBound : b.bv.toNat < 2^(8*(bs.length+1)) := by
      have powers : 2^8 ≤ 2^(8*(bs.length+1)) := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le low powers
    rw [Nat.mod_eq_of_lt highBound,Nat.mod_eq_of_lt lowBound]
    norm_num only [Nat.reducePow]
    rw [Nat.mod_eq_of_lt bound]
    change b.val ||| ((BitVec.fromLEBytes (bs.map U8.bv)).toNat * 2^8) =
      b.val + 256 * littleEndian1 bs
    rw [Nat.or_comm,Nat.mul_comm _ (2^8),← Nat.two_pow_add_eq_or_of_lt low,ih]
    omega

theorem u64_from_bytes24 (bytes : Array U8 8#usize) :
    (core.num.U64.from_le_bytes bytes).val = littleEndian1 bytes.val := by
  simpa only [core.num.U64.from_le_bytes,UScalar.val,BitVec.toNat_cast] using little_endian_from_bytes24 bytes.val

theorem parsed_balance {c : Copy} {parsed}
    (h : vault.parse_legacy_token_account_v1 c.copied_data.deref = .ok (.Ok parsed)) :
    balance c = parsed.amount.val := by
  unfold vault.parse_legacy_token_account_v1 at h
  rcases passGuard h with ⟨_,h⟩ | ⟨size,h⟩
  · rejectValue h
  have len : c.copied_data.deref.val.length = 165 := by
    have eq : Slice.len c.copied_data.deref = vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES := by
      simpa only [bne_iff_ne,not_not] using size
    have e := congrArg UScalar.val eq
    rw [Slice.len_val] at e
    unfold vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES at e
    exact e
  takeCall h s hs
  tryValue h delegate hdelegate
  takeCall h state hstate
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  takeCall h s1 hs1
  tryValue h native hnative
  takeCall h s2 hs2
  tryValue h close hclose
  takeCall h s3 hs3
  tryValue h mint hmint
  takeCall h mintKey hmintKey
  takeCall h s4 hs4
  tryValue h authority hauthority
  takeCall h authKey hauthKey
  takeCall h s5 hs5
  tryValue h arr harr
  dsimp only at h
  rw [result_lift_eq_ok,bind_ok] at h
  takeCall h s6 hs6
  tryValue h delamt hdelamt
  takeCall h delegated hdelegated
  cases core.result.Result.Ok.inj (Result.ok_injective h)
  change balance c = (core.num.U64.from_le_bytes arr).val
  have bytes : s5.val = (c.copied_data.deref.val.drop 64).take 8 := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
      vault.TOKEN_ACCOUNT_AMOUNT_OFFSET,vault.TOKEN_ACCOUNT_DELEGATE_OFFSET] at hs5
    split at hs5
    · rw [← Result.ok_injective hs5]
      simp [Slice.from_val,List.slice]
    · simp at hs5
  have raw : arr.val = s5.val := by
    unfold vault.token_array at harr
    takeCall harr r hr
    rw [mapped_ok harr] at hr
    unfold core.array.TryFromArrayCopySlice.try_from at hr
    split at hr
    · rw [← core.result.Result.Ok.inj (Result.ok_injective hr)]
      exact Array.from_val _ _
    · cases Result.ok_injective hr
  rw [balance,ite_eq_left len,u64_from_bytes24,raw,bytes]

theorem signed_balance {m plan t mint key dst auth amount before dstBefore decimals bump}
    (clones : PoolAccountInfoCloneRow24) (readback : SignedReadback m a plan t)
    (source : ∀ ai, Slice.index_usize a 1#usize = .ok ai → ai.key = key)
    (planned : vault.withdrawal_plan_from_checked_values_v1 mint key dst auth amount before
      dstBefore decimals bump = .ok (.Ok plan))
    (h : settle_spl_plan_w24 m a plan = .ok (.Ok ())) :
    balance (t key) + amount.val * splUnitScale decimals = before.val := by
  obtain ⟨_,parse,delta⟩ := spl_debit clones readback source planned h
  rw [parsed_balance parse,delta]

#print axioms parsed_balance
#print axioms signed_balance
end V2.Funds5
