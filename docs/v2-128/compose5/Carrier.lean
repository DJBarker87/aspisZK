import compose5.Delivery
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample V2.Compose.Step3.Pool

open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
open V2.Refine.Iff.Fixture
open AspisV2Pool.pair_forest AspisV2Pool.aspis_statement.pool_v1.delivery_digest
open core.slice.index

def suffix : Array U8 192#usize :=
  Array.from (body.val.drop 208) (by rw [List.length_drop,Array.property]; rfl)

theorem payload : rest body.to_slice POOL_V2_DELIVERY_RANGE_START = .ok suffix.to_slice := by
  unfold POOL_V2_DELIVERY_RANGE_START rest core.slice.index.Slice.index SliceIndexRangeFromUsizeSlice
    SliceIndexRangeFromUsizeSlice.index
  have le : (208#usize).val ≤ body.to_slice.length := by
    change (208#usize).val ≤ body.to_slice.val.length
    rw [Array.val_to_slice,Array.property]; decide
  simp only [le,↓reduceIte]
  apply congrArg Result.ok
  apply (Slice.eq_iff _ _).mpr
  unfold Slice.drop
  rw [Slice.from_val,Array.val_to_slice,Array.val_to_slice,suffix,Array.from_val]
  rfl


def CarrierHash : Prop := ∃ d, AspisV2Pool.solana_sha256_hasher.hashv
    (Array.make 2#usize [POOL_V1_DELIVERY_DIGEST_DOMAIN,suffix.to_slice]).to_slice = .ok d ∧
    AspisV2Pool.solana_hash.Hash.to_bytes d = .ok payment.delivery_digest

theorem carrierBytes (sha : CarrierHash) :
    check_delivery_carrier_bytes_v1 (contents 18) program true payment.delivery_digest =
      .ok (.Ok ()) := by
  obtain ⟨d,hash,bytes⟩ := sha
  have cur := currentID
  have prior := priorID
  have c := fullBody
  have p := payload
  unfold part at cur prior c
  unfold rest at p
  have header : ∀ (i : Usize) (v : U8), body.val[i.val]? = some v →
      body.to_slice.index_usize i = .ok v := by
    intro i v e
    unfold Slice.index_usize
    have h : body.to_slice[i]? = some v := by
      change body.to_slice.val[i.val]? = _
      rw [Array.val_to_slice,e]
    rw [h]
  have ver : body.to_slice.index_usize 4#usize = .ok 2#u8 := by
    apply header; unfold body data18; simp only [Array.from_val,List.append_assoc]; rfl
  have kind : body.to_slice.index_usize POOL_V1_DELIVERY_CARRIER_KIND_OFFSET = .ok 2#u8 := by
    apply header; unfold body data18 POOL_V1_DELIVERY_CARRIER_KIND_OFFSET
    simp only [Array.from_val,List.append_assoc]; rfl
  have scheme : body.to_slice.index_usize POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET = .ok 1#u8 := by
    apply header; unfold body data18 POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET
    simp only [Array.from_val,List.append_assoc]; rfl
  have eq : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 payment.delivery_digest
      payment.delivery_digest = .ok false := by
    unfold core.array.equality.PartialEqArray.ne
    simp [partialEqArray_u8_eq,Bind.bind]
  unfold check_delivery_carrier_bytes_v1
  simp only [show contents 18 = data18.to_slice from rfl, sizeOfArray,bind_ok,lift,Aeneas.Std.uncurry,show ¬ (1#u8 = 0#u8) by decide,
    show ¬ (1573#usize < 2#usize) by decide,↓reduceIte,sub 1573#usize 2#usize 1571#usize rfl,
    sys1571,show ¬ (1#usize = 0#usize) by decide,ix1,plus 1104#usize 32#usize 1136#usize rfl,
    cur,allBytes,notDifferent,Bool.false_eq_true,sub 1#usize 1#usize 0#usize rfl,ix0,
    plus 41#usize 32#usize 73#usize rfl,prior,POOL_V2_DELIVERY_CARRIER_MIN_BYTES,
    POOL_V2_DELIVERY_CARRIER_MAX_BYTES,show ¬ (400#usize < 320#usize) by decide,
    show ¬ (400#usize > 2700#usize) by decide,plus 75#usize 400#usize 475#usize rfl,
    c,magic,ver,kind,scheme,POOL_V2_DELIVERY_CARRIER_VERSION,bne_self_eq_false,p,hash,bytes,eq]
#print axioms carrierBytes
end V2.Compose.Step3.Capture
