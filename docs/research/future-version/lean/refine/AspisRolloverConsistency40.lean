import AspisRolloverSatisfier40
import AspisRolloverWhole33

/-! Round 40. The finite consistency check of the eleven-account rollover observation list for
any System-leg branch: `ObsCommon40R` is the round 30 check without the four System-leg
externals (the Rent read, the minimum balance, the `create_account` builder and the signed copy
invocation); `ObsConsistent40R create` adds the branch's own check `create`. As in round 30 no
observation equation about an opaque external occurs in it. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40R
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix14 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30 AspisRefine.BorrowFix31
open AspisRefine.BorrowFix39 AspisRefine.BorrowFix40
attribute [local instance] Classical.propDecidable

def OtherCommon40R (token loader system nativeLoader : solana_pubkey.Pubkey)
    (rent : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo) (images : Fin 11 → Slice U8)
    (lamports : PoolCellLamports) (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1) (lam : U64) : Prop :=
  Functional13 (Assignments14 ([5,4,7,6,8,9,3,10] : List (Fin 11)) (fun i => a i.val)
    (fun i => Result.ok (a i.val,back i))) ∧
  Functional13 [(((Plan14 token V).instruction,SettlementSlice10 V,0#usize,2#usize),
    Result.ok (core.result.Result.Ok (sourceCopy,vaultCopy) :
      core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError))] ∧
  Functional13 (Assignments14 ([0,1] : List (Fin 2))
    (fun i => if i = 0 then (a 1,0#usize,768#usize,Array.to_slice inputs.next_lane_image)
      else (a 3,0#usize,96#usize,Array.to_slice prefixBytes))
    (fun _ => Result.ok (core.result.Result.Ok () : core.result.Result Unit solana_program_error.ProgramError))) ∧
  Functional13 (Assignments14 ([0,1,2,3,4,5,6,7,8,9,10] : List (Fin 11)) (fun i => a i.val)
    (fun i => Result.ok (Slice.len (images i)))) ∧
  Functional13 (Assignments14 ([0,1,2,3,4,5,6,7,8,9,10] : List (Fin 11)) (fun i => a i.val)
    (fun i => Result.ok (decide ((images i).val = [])))) ∧
  Functional13 (Assignments14 ([0,1,2,3,4,5,6,7,8,9,10] : List (Fin 11)) (fun i => a i.val)
    (fun i => Result.ok (lamports (a i.val).lamports))) ∧
  Functional13 [((),Result.ok token)] ∧
  Functional13 [((),Result.ok loader)] ∧
  Functional13 [((),Result.ok system)] ∧
  Functional13 [((),Result.ok nativeLoader)] ∧
  Functional13 [((),Result.ok (1#usize))] ∧
  Functional13 [((),Result.ok (1#usize))] ∧
  Functional13 [((rent,lam,8256#usize),Result.ok true)] ∧
  (∀ i ∈ ([5,4,7,6,8,9,3,10] : List (Fin 11)), (a i.val,back i).1 = a i.val)

/-- The common part of the finite check of the eleven-account rollover observation list. -/
def ObsCommon40R (pool token loader system nativeLoader authority zero : solana_pubkey.Pubkey)
    (rent : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo) (bytes : Fin 7 → Array U8 32#usize)
    (images : Fin 11 → Slice U8) (g : Fin 11 → Guard14) (r : Fin 11 → Release14)
    (lamports : PoolCellLamports) (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1) (p v ab q : U8) (lam : U64) : Prop :=
  BorrowAssignments30 a images g r ∧
  KeyAssignments14 (KeyRoles14 token authority zero V) bytes ∧
  PdaAssignments30 pool authority V a inputs.master.identity.asset_mint inputs.lane.master (bytes 0) (bytes 1)
    inputs.lane.lane_id inputs.master.bump inputs.lane.bump p v ab q ∧
  OtherCommon40R token loader system nativeLoader rent a V images lamports back inputs prefixBytes
    sourceCopy vaultCopy lam

/-- The whole check: the common part and the branch's own check of its System-leg externals. -/
def ObsConsistent40R (create : Prop)
    (pool token loader system nativeLoader authority zero : solana_pubkey.Pubkey)
    (rent : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo) (bytes : Fin 7 → Array U8 32#usize)
    (images : Fin 11 → Slice U8) (g : Fin 11 → Guard14) (r : Fin 11 → Release14)
    (lamports : PoolCellLamports) (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1) (p v ab q : U8) (lam : U64) : Prop :=
  ObsCommon40R pool token loader system nativeLoader authority zero rent a V bytes images g r lamports back
    inputs prefixBytes sourceCopy vaultCopy p v ab q lam ∧ create

theorem obs_common40r (pool token loader system nativeLoader authority : solana_pubkey.Pubkey)
    (V : Fin 8 → solana_account_info.AccountInfo) (a : Nat → solana_account_info.AccountInfo)
    (fixed : Fixed10) (total : PubkeyBytesTotality14) :
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize),
      solana_pubkey.Pubkey.new_from_array (Array.repeat 32#usize (0#u8)) = .ok zero ∧
      bytes 6 = Array.repeat 32#usize (0#u8) ∧
      (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token authority zero V i) = .ok (bytes i)) ∧
      ∀ (rent : solana_rent.Rent) (images : Fin 11 → Slice U8) (g : Fin 11 → Guard14)
        (r : Fin 11 → Release14)
        (lamports : PoolCellLamports) (back : Fin 11 → solana_account_info.AccountInfo → Unit)
        (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize)
        (sourceCopy vaultCopy : account_write.AccountCopyV1) (p v ab q : U8) (lam : U64),
      Function.Injective (fun i : Fin 11 => (a i.val).key) → Function.Injective g →
      Function.Injective (fun i : Fin 11 => (a i.val).data) →
      ObsCommon40R pool token loader system nativeLoader authority zero rent a V bytes images g r lamports
        back inputs prefixBytes sourceCopy vaultCopy p v ab q lam := by
  obtain ⟨zero,zeroCtor,zeroBytes⟩ := fixed.2.1.2 (Array.repeat 32#usize (0#u8))
  obtain ⟨bytes,returned,checked⟩ := key_assignments_from_totality14 fixed.2.1 total
    (KeyRoles14 token authority zero V)
  have last : bytes 6 = Array.repeat 32#usize (0#u8) := by
    have h := returned 6
    simp only [KeyRoles14] at h
    exact Result.ok_injective (h.symm.trans zeroBytes)
  refine ⟨zero,bytes,zeroCtor,last,returned,?_⟩
  intro rent images g r lamports back inputs prefixBytes sourceCopy vaultCopy p v ab q lam unique guards cells
  have infos : Function.Injective (fun i : Fin 11 => a i.val) :=
    fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  exact ⟨borrow_assignments30 a images g r unique guards cells,checked,
    pda_assignments30 pool authority V a inputs.master.identity.asset_mint inputs.lane.master (bytes 0) (bytes 1)
      inputs.lane.lane_id inputs.master.bump inputs.lane.bump p v ab q,
    assignments_functional14 _ _ _ infos,functional_singleton14 _ _,
    assignments_of_implication14 _ _ _ (fun _ _ _ => rfl),
    assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ infos,
    assignments_functional14 _ _ _ infos,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,functional_singleton14 _ _,fun _ _ => rfl⟩

#print axioms obs_common40r
end AspisRefine.BorrowFix40R
end
