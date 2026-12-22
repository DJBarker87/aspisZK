import compose5.Accounts
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample Pool

variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h

theorem payer (eq : PoolPubkeyEqRow)
    (system : solana_sdk_ids.system_program.id = .ok (keyAt s 6))
    (loader : solana_sdk_ids.native_loader.id = .ok (pk s (owner 6))) :
    processor.require_payer_and_system_program (a 5) (a 6) = .ok (.Ok ()) := by
  have e : pk s (owner 5) = keyAt s 6 := rfl
  have shared (x : PK) : core.cmp.impls.PartialEqShared.ne
      AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey x x = .ok false :=
    same eq x
  unfold processor.require_payer_and_system_program
  simp only [info, show signer 5 = true from rfl,show writable 5 = true from rfl,
    show executable 5 = false from rfl, show executable 6 = true from rfl,
    show signer 6 = false from rfl, show writable 6 = false from rfl,
    system,loader,bind_ok,e,shared, Bool.false_eq_true,↓reduceIte]

/-- Witness only. One immutable borrow and dereference of the specified
entry account. AccountInfo::try_borrow_data and Ref::deref are opaque in
the emission. The byte equality follows from the two adopted SDK rows. -/
def readable (x : AI) :=
  ∃ ref back bytes, AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data x = .ok (.Ok ref, back) ∧
    AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok bytes

theorem lengthAt {rb : PoolRefBytes24} (borrow : PoolBorrowCarried24 cb rb)
    (i : Slot) (live : readable (a i)) :
    account_data_len_24 (a i) = .ok (.Ok (contents i).len) := by
  obtain ⟨r,back,b,hr,hb⟩ := live
  have sameBytes := (borrow.2.1 r _ hb).trans (borrow.1 _ _ _ hr)
  change b = cb (h.data i) at sameBytes
  rw [h.bytesAt] at sameBytes
  unfold account_data_len_24
  simp only [hr,hb,Aeneas.Std.uncurry,bind_ok,sameBytes]
#print axioms payer
#print axioms lengthAt
end V2.Compose.Step3.Capture
