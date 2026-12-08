import AspisFeeCoherentGoal32
import AspisFeeL1Statement30
import AspisFeeObsConsistent32
import AspisWithdrawCoherentWitness22
import AspisPoolHashWithdrawBundle4
import AspisPoolHashRegistryCorrected4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix25 AspisRefine.FeeL1 AspisRefine.Fee27 AspisRefine.Fee28
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.Payment

/-- Account key bytes from the view table, with payout inserted at 16. -/
def AccountBytes32 (bytes : Fin 19 → Array U8 32#usize) (payout : Array U8 32#usize) : Fin 19 → Array U8 32#usize :=
  Lift32 (fun i : Fin 18 => bytes i.castSucc) payout

theorem account_bytes_return32 (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize) (payout : Array U8 32#usize)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool (V19 a) i) = .ok (bytes i))
    (payoutReturned : solana_pubkey.Pubkey.to_bytes (a 16).key = .ok payout) :
    ∀ i, solana_pubkey.Pubkey.to_bytes (a i).key = .ok (AccountBytes32 bytes payout i) := by
  intro i
  fin_cases i
  all_goals first
  | exact returned 0
  | exact returned 1
  | exact returned 2
  | exact returned 3
  | exact returned 4
  | exact returned 5
  | exact returned 6
  | exact returned 7
  | exact returned 8
  | exact returned 9
  | exact returned 10
  | exact returned 11
  | exact returned 12
  | exact returned 13
  | exact returned 14
  | exact returned 15
  | exact returned 16
  | exact returned 17
  | exact payoutReturned

/-- A bounded slice of the v2 relayer image (1,476 bytes: 344-byte v2 carrier, 136-byte change ciphertext).
The fallback is unreachable when the named meta row and the 392-byte wire shape hold. -/
def CarrierSlice32 (authority carrierPool proof requestHash change program : Array U8 32#usize)
    (f0 : U8) (cipher : Array U8 136#usize) (metas : List U8) (wire : Slice U8) : Slice U8 :=
  if h : metas.length = 627 ∧ wire.val.length = 392 then
    Slice.from (AspisRefine.Carrier31.image31 authority f0 carrierPool proof requestHash change program cipher.val metas wire.val) (by
      have hc : cipher.val.length = 136 := by simpa using cipher.length_eq
      have len : (AspisRefine.Carrier31.image31 authority f0 carrierPool proof requestHash change program cipher.val metas wire.val).length = 1476 := by
        simp only [AspisRefine.Carrier31.image31,List.length_append,AspisRefine.Carrier26.header_len26,
          AspisRefine.Carrier31.ix0_len31,AspisRefine.Carrier26.carrier_len26 _ _ _ _ _ hc,
          AspisRefine.Carrier31.ix1_len31 _ _ h.1,h.2,List.length_cons,List.length_nil]
      rw [len]
      scalar_tac)
  else Slice.from [] (by simp)

def CarrierBackground32 (background : Fin 19 → Slice U8)
    (authority carrierPool proof requestHash change : Array U8 32#usize) (f0 : U8)
    (cipher : Array U8 136#usize) (ser : Bool → Bool → Array U8 32#usize → List U8) : Background32 :=
  fun a bytes payout wire i =>
    if i = 18 then CarrierSlice32 authority carrierPool proof requestHash change (bytes 18) f0 cipher
      (AspisRefine.Carrier31.metasOf31 ser a (AccountBytes32 bytes payout)) wire
    else background i

theorem carrier_background_image32 (background : Fin 19 → Slice U8)
    (authority carrierPool proof requestHash change : Array U8 32#usize) (f0 : U8)
    (cipher : Array U8 136#usize) (ser : Bool → Bool → Array U8 32#usize → List U8)
    (a : Fin 19 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (payout : Array U8 32#usize) (wire : Slice U8) (msgSigner msgWritable : Fin 19 → Bool)
    (row : AspisContracts.SOLANA_INSTRUCTIONS_SYSVAR31.metaSerialisation31 ser a msgSigner msgWritable)
    (hw : wire.val.length = 392) :
    (CarrierBackground32 background authority carrierPool proof requestHash change f0 cipher ser a bytes payout wire 18).val =
      AspisRefine.Carrier31.image31 authority f0 carrierPool proof requestHash change (bytes 18) cipher.val
        (AspisRefine.Carrier31.metasOf31 ser a (AccountBytes32 bytes payout)) wire.val := by
  have hm := AspisRefine.Carrier31.metas_len31 ser a (AccountBytes32 bytes payout) msgSigner msgWritable row
  simp only [CarrierBackground32,ite_true,CarrierSlice32,hm,hw,and_self,_root_.dite_true,Slice.from_val]

#print axioms account_bytes_return32
#print axioms carrier_background_image32
end AspisRefine.Fee32
end
