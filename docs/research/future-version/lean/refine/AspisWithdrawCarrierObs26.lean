import AspisDeliveryCarrierRequire26
import AspisWithdrawObsConsistent21

/-! Carrier observations for the withdrawal satisfiers (round 6).

`ObsCarrier26` is the finite observation set that `require_delivery_carrier_v1` reaches on
account 17: the instructions-sysvar id, the borrow and deref of the account's data, the Pool
program bytes, and the emitted hash of (delivery domain, ciphertext tail of the relayer carrier).
The borrowed data is the two-instruction sysvar image `image26` [ASC8 carrier, Pool terminal],
whose Pool instruction data is the terminal wire. The statement's delivery digest is the bytes of
that hash.

`carrier_of_obs26` derives the carrier check's success from these observations through
`require_carrier26`. `CarrierConsistent26` extends the round-21 finite tables by the new sites:
account 17 joins the borrow/deref/cell tables, the carrier hash input joins the hash table
(it has two slices, the marker input has three, so the inputs differ), and the carrier hash
joins the `Hash.to_bytes` table. The last table is functional exactly when the two hash
values are distinct or the two digests agree; the satisfiers take that as a condition on the
chosen witness values. -/

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Carrier26
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.BorrowFix21 AspisRefine.PoolHash2 AspisRefine.PoolHash3

/-- Observations at the carrier check on the instructions-sysvar account. -/
def ObsCarrier26 (pool : solana_pubkey.Pubkey) (sysvar : solana_account_info.AccountInfo)
    (g : Guard14) (r : Release14) (s : Slice U8) (program : Array U8 32#usize) (wire : List U8)
    (H : solana_hash.Hash) (delivery : Array U8 32#usize) : Prop :=
  solana_sdk_ids.sysvar.instructions.ID = .ok sysvar.key ∧
  solana_account_info.AccountInfo.try_borrow_data sysvar = .ok (.Ok g, r) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok s ∧
  solana_pubkey.Pubkey.to_bytes pool = .ok program ∧
  ∃ (authority carrierPool proof requestHash change : Array U8 32#usize) (cipher metas : List U8)
    (hc : cipher.length = 144),
    metas.length = 594 ∧ wire.length = 392 ∧
    s.val = image26 authority carrierPool proof requestHash change program cipher metas wire ∧
    solana_sha256_hasher.hashv (hashInput26 cipher (by rw [hc]; scalar_tac)) = .ok H ∧
    solana_hash.Hash.to_bytes H = .ok delivery

theorem carrier_of_obs26 (row : OptionTry26) (keyRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (sysvar : solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (w : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (hreq : request.public = .Withdrawal w)
    (nw : sysvar.is_writable = false) (ns : sysvar.is_signer = false)
    (g : Guard14) (r : Release14) (s : Slice U8) (program : Array U8 32#usize) (wire : List U8)
    (H : solana_hash.Hash)
    (obs : ObsCarrier26 pool sysvar g r s program wire H w.delivery_digest) :
    pair_forest.require_delivery_carrier_v1 pool sysvar request = .ok (.Ok ()) := by
  obtain ⟨hid,borrow,deref,programOk,authority,carrierPool,proof,requestHash,change,cipher,metas,hc,
    hm,hw,hs,hh,ht⟩ := obs
  exact require_carrier26 row keyRow pool sysvar request w hreq hid nw ns g r s borrow deref
    authority carrierPool proof requestHash change program cipher metas wire hc hm hw programOk hs H hh ht

/-- The carrier's hash input is never the marker's: two slices against three. -/
theorem carrier_input_ne_marker26 (master nullifierBytes : Array U8 32#usize) (cipher : List U8)
    (h : cipher.length ≤ Usize.max) :
    hashInput26 cipher h ≠ MarkerHashInput21 master nullifierBytes := by
  intro equal
  have lengths := congrArg (fun t : Slice (Slice U8) => t.val.length) equal
  simp [hashInput26,MarkerHashInput21,Array.to_slice,Array.make] at lengths

def CarrierSites26 : List (Fin 18) := PrefixReadSites21 ++ [17]

/-- Round-21 tables extended by the carrier sites. -/
def CarrierConsistent26 (a : Fin 18 → solana_account_info.AccountInfo) (master : Array U8 32#usize)
    (images : Fin 18 → Slice U8) (g : Fin 18 → Guard14) (r : Fin 18 → Release14)
    (digest : Array U8 32#usize) (hash H : solana_hash.Hash) (delivery : Array U8 32#usize) : Prop :=
  Functional13 (Assignments14 CarrierSites26 a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 CarrierSites26 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 CarrierSites26 (fun i => (a i).data) images) ∧
  (∀ (cipher : List U8) (h : cipher.length ≤ Usize.max),
    Functional13 [(MarkerHashInput21 master (digestEncoderBytes ZeroDigest11),Result.ok hash),
      (hashInput26 cipher h,Result.ok H)]) ∧
  Functional13 [(hash,Result.ok digest),(H,Result.ok delivery)]

theorem carrier_consistent26 (a : Fin 18 → solana_account_info.AccountInfo) (master : Array U8 32#usize)
    (images : Fin 18 → Slice U8) (g : Fin 18 → Guard14) (r : Fin 18 → Release14)
    (digest : Array U8 32#usize) (hash H : solana_hash.Hash) (delivery : Array U8 32#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data))
    (hashes : H = hash → delivery = digest) :
    CarrierConsistent26 a master images g r digest hash H delivery := by
  have accounts : Function.Injective a := fun i j h => unique (congrArg solana_account_info.AccountInfo.key h)
  refine ⟨assignments_functional14 _ _ _ accounts,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ handles,?_,?_⟩
  · intro cipher h
    rw [functional_pair13]
    intro equal
    exact absurd equal.symm (carrier_input_ne_marker26 master _ cipher h)
  · rw [functional_pair13]
    intro equal
    rw [hashes equal.symm]

#print axioms carrier_of_obs26
#print axioms carrier_input_ne_marker26
#print axioms carrier_consistent26
end AspisRefine.Carrier26
end
