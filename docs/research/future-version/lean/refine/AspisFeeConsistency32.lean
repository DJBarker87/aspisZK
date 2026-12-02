import AspisFeeObservations32
import AspisWithdrawObsConsistent21
import AspisWithdrawCarrierObs31
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.FeeL1 AspisRefine.Fee27 AspisRefine.Fee28
attribute [local instance] Classical.propDecidable

def ExtendedKey32 (pool registryKey : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (i : Fin 21) : solana_pubkey.Pubkey :=
  if h : i.val < 20 then ExtendedKey21 pool registryKey (V19 a) ⟨i.val,h⟩ else (a 16).key

def ExtendedBytes32 (bytes : Fin 19 → Array U8 32#usize) (registryBytes : Array U8 32#usize)
    (payout : Array U8 32#usize) (i : Fin 21) : Array U8 32#usize :=
  if h : i.val < 20 then ExtendedBytes21 bytes registryBytes ⟨i.val,h⟩ else payout

/-- All 21 key sites, including registry and fee payout, share one forward/inverse/as_ref table. -/
def KeysConsistent32 (keys : Fin 21 → solana_pubkey.Pubkey) (bytes : Fin 21 → Array U8 32#usize)
    (zero : solana_pubkey.Pubkey) : Prop :=
  Functional13 (Assignments14 (List.finRange 21) keys (fun i => Result.ok (bytes i))) ∧
  Functional13 (Assignments14 (List.finRange 21) bytes (fun i => Result.ok (keys i)) ++ [(ZeroKeyBytes20,Result.ok zero)]) ∧
  Functional13 (Assignments14 (List.finRange 21) keys (fun i => Result.ok (Array.to_slice (bytes i)))) ∧
  (∀ i, bytes i = ZeroKeyBytes20 → keys i = zero)

theorem keys_consistent32 (fixed : Fixed10) (pool registryKey zero : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (registryBytes payout : Array U8 32#usize)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool (V19 a) i) = .ok (bytes i))
    (registryReturned : solana_pubkey.Pubkey.to_bytes registryKey = .ok registryBytes)
    (payoutReturned : solana_pubkey.Pubkey.to_bytes (a 16).key = .ok payout)
    (zeroCtor : solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero) :
    KeysConsistent32 (ExtendedKey32 pool registryKey a) (ExtendedBytes32 bytes registryBytes payout) zero := by
  have allView : ∀ i, solana_pubkey.Pubkey.to_bytes (ExtendedKey21 pool registryKey (V19 a) i) =
      .ok (ExtendedBytes21 bytes registryBytes i) := by
    intro i
    unfold ExtendedKey21 ExtendedBytes21
    split
    · exact returned _
    · exact registryReturned
  have allReturned : ∀ i, solana_pubkey.Pubkey.to_bytes (ExtendedKey32 pool registryKey a i) =
      .ok (ExtendedBytes32 bytes registryBytes payout i) := by
    intro i
    unfold ExtendedKey32 ExtendedBytes32
    split
    · exact allView _
    · exact payoutReturned
  obtain ⟨zero',ctor,zeroReturned⟩ := fixed.2.1.2 ZeroKeyBytes20
  have same : zero' = zero := Result.ok_injective (ctor.symm.trans zeroCtor)
  subst zero'
  have byteSame : ∀ i j, ExtendedKey32 pool registryKey a i = ExtendedKey32 pool registryKey a j →
      ExtendedBytes32 bytes registryBytes payout i = ExtendedBytes32 bytes registryBytes payout j := by
    intro i j equal
    exact Result.ok_injective ((allReturned i).symm.trans (equal ▸ allReturned j))
  have keySame : ∀ i j, ExtendedBytes32 bytes registryBytes payout i = ExtendedBytes32 bytes registryBytes payout j →
      ExtendedKey32 pool registryKey a i = ExtendedKey32 pool registryKey a j := by
    intro i j equal
    exact key_bytes_injective14 fixed.2.1 _ _ _ (allReturned i) (by rw [equal]; exact allReturned j)
  have zeroSame : ∀ i, ExtendedBytes32 bytes registryBytes payout i = ZeroKeyBytes20 →
      ExtendedKey32 pool registryKey a i = zero := by
    intro i equal
    exact key_bytes_injective14 fixed.2.1 _ _ _ (allReturned i) (by rw [equal]; exact zeroReturned)
  refine ⟨assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (byteSame i j h)),?_,
    assignments_of_implication14 _ _ _ (fun i j h => congrArg (fun b => Result.ok (Array.to_slice b)) (byteSame i j h)),zeroSame⟩
  intro x y hx hy equal
  simp only [List.mem_append,List.mem_singleton] at hx hy
  rcases hx with hx | rfl <;> rcases hy with hy | rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact congrArg Result.ok (keySame i j equal)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact congrArg Result.ok (zeroSame i equal)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact congrArg Result.ok (zeroSame j equal.symm).symm
  · rfl

/-- The two signed-copy observations have different account-info slices (destination versus payout). -/
def SignedConsistent32 (token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (master : Array U8 32#usize) (bump : U8) (v1 d1 v2 p2 : account_write.AccountCopyV1) : Prop :=
  Functional13 [(((WPlan32 token a bump).instruction,Settlement18 (V19 a),SignedSeeds18 master bump,0#usize,2#usize),
      Result.ok (core.result.Result.Ok (v1,d1) : core.result.Result
        (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)),
    (((FPlan32 token a bump).instruction,FeeSettlement19 a,SignedSeeds18 master bump,0#usize,2#usize),
      Result.ok (core.result.Result.Ok (v2,p2) : core.result.Result
        (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError))]

theorem signed_consistent32 (token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (master : Array U8 32#usize) (bump : U8) (v1 d1 v2 p2 : account_write.AccountCopyV1)
    (unique : Function.Injective (fun i => (a i).key)) :
    SignedConsistent32 token a master bump v1 d1 v2 p2 := by
  rw [SignedConsistent32,functional_pair13]
  intro h
  have slices := congrArg (fun x => x.2.1) h
  have dest := congrArg (fun s : Slice solana_account_info.AccountInfo => s.val[2]?.map solana_account_info.AccountInfo.key) slices
  have e : (a 13).key = (a 16).key := by
    simpa [Settlement18,FeeSettlement19,V19,Array.to_slice,Array.make_val] using dest
  have bad := congrArg Fin.val (unique e)
  norm_num at bad

/-- Extensions covering every fee borrow/clone, all metadata, and carried cells.
All tables use the same selected images and callbacks. -/
def ExtraConsistent32 (a : Fin 19 → solana_account_info.AccountInfo) (images : Fin 19 → Slice U8)
    (g : Fin 19 → Guard14) (r : Fin 19 → Release14)
    (back : Fin 19 → solana_account_info.AccountInfo → Unit) (lamports : PoolCellLamports) : Prop :=
  Functional13 (Assignments14 (List.finRange 19) a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 (List.finRange 19) g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 (List.finRange 19) (fun i => (a i).data) images) ∧
  (∀ i, Cells19 a images (a i).data = images i) ∧
  Functional13 (Assignments14 (List.finRange 19) a (fun i => Result.ok (a i,back i))) ∧
  Functional13 (Assignments14 (List.finRange 19) a (fun i => Result.ok (Slice.len (images i)))) ∧
  Functional13 (Assignments14 (List.finRange 19) a (fun i => Result.ok (decide ((images i).val = [])))) ∧
  Functional13 (Assignments14 (List.finRange 19) a (fun i => Result.ok (lamports (a i).lamports)))

theorem extra_consistent32 (a : Fin 19 → solana_account_info.AccountInfo) (images : Fin 19 → Slice U8)
    (g : Fin 19 → Guard14) (r : Fin 19 → Release14)
    (back : Fin 19 → solana_account_info.AccountInfo → Unit) (lamports : PoolCellLamports)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data)) :
    ExtraConsistent32 a images g r back lamports := by
  have infos : Function.Injective a := fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  exact ⟨assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ handles,cells_at19 a images handles,
    assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ infos,
    assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ infos⟩

def CarrierSites32 : List (Fin 19) := [0,1,2,2,3,4,11,12,13,16,4,7,8,2,3,4,18]

/-- Round-21 tables extended by the carrier sites. -/
def CarrierConsistent32 (a : Fin 19 → solana_account_info.AccountInfo) (master : Array U8 32#usize)
    (images : Fin 19 → Slice U8) (g : Fin 19 → Guard14) (r : Fin 19 → Release14)
    (digest : Array U8 32#usize) (hash H : solana_hash.Hash) (delivery : Array U8 32#usize) : Prop :=
  Functional13 (Assignments14 CarrierSites32 a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 CarrierSites32 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 CarrierSites32 (fun i => (a i).data) images) ∧
  (∀ (cipher : List U8) (h : cipher.length ≤ Usize.max),
    Functional13 [(MarkerHashInput21 master (digestEncoderBytes ZeroDigest11),Result.ok hash),
      (AspisRefine.Carrier26.hashInput26 cipher h,Result.ok H)]) ∧
  Functional13 [(hash,Result.ok digest),(H,Result.ok delivery)]

theorem carrier_consistent32 (a : Fin 19 → solana_account_info.AccountInfo) (master : Array U8 32#usize)
    (images : Fin 19 → Slice U8) (g : Fin 19 → Guard14) (r : Fin 19 → Release14)
    (digest : Array U8 32#usize) (hash H : solana_hash.Hash) (delivery : Array U8 32#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data))
    (hashes : H = hash → delivery = digest) :
    CarrierConsistent32 a master images g r digest hash H delivery := by
  have accounts : Function.Injective a := fun i j h => unique (congrArg solana_account_info.AccountInfo.key h)
  refine ⟨assignments_functional14 _ _ _ accounts,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ handles,?_,?_⟩
  · intro cipher h
    rw [functional_pair13]
    intro equal
    exact absurd equal.symm (AspisRefine.Carrier26.carrier_input_ne_marker26 master _ cipher h)
  · rw [functional_pair13]
    intro equal
    rw [hashes equal.symm]

#print axioms keys_consistent32
#print axioms signed_consistent32
#print axioms extra_consistent32
#print axioms carrier_consistent32
end AspisRefine.Fee32
end
