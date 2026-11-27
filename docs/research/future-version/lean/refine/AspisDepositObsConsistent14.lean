import AspisDepositPdaConsistency14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
attribute [local instance] Classical.propDecidable

theorem functional_singleton14 {A B : Type} (x : A) (v : B) : Functional13 [(x,v)] := by
  intro p q hp hq _
  simp only [List.mem_singleton] at hp hq
  subst p; subst q; rfl

/-- The remaining externals, with complete argument tuples. Each SDK
constant is its own singleton list. All three write observations return the
same Unit result; aliasing their arguments cannot require different results. -/
def OtherAssignments14 (token loader : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (images : Fin 8 → Slice U8)
    (lamports : PoolCellLamports) (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1) : Prop :=
  Functional13 (Assignments14 [4,3,6,5,7] a (fun i => Result.ok (a i,back i))) ∧
  Functional13 [(((Plan14 token a).instruction,SettlementSlice10 a,0#usize,2#usize),
    Result.ok (core.result.Result.Ok (sourceCopy,vaultCopy) :
      core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError))] ∧
  Functional13 (Assignments14 ([0,1,2] : List (Fin 3))
    (fun i => if i = 0 then (a 1,0#usize,768#usize,Array.to_slice inputs.next_lane_image)
      else if i = 1 then (a 2,128#usize,160#usize,Array.to_slice rootBytes)
      else (a 2,56#usize,58#usize,Array.to_slice (core.num.U16.to_le_bytes (U16.wrapping_add (2#u16) (1#u16)))))
    (fun _ => Result.ok (core.result.Result.Ok () : core.result.Result Unit solana_program_error.ProgramError))) ∧
  Functional13 (Assignments14 [0,1,2,3,4,5,6,7] a (fun i => Result.ok (Slice.len (images i)))) ∧
  Functional13 (Assignments14 [0,1,2,3,4,5,6,7] a (fun i => Result.ok (decide ((images i).val = [])))) ∧
  Functional13 (Assignments14 [0,1,2,3,4,5,6,7] a (fun i => Result.ok (lamports (a i).lamports))) ∧
  Functional13 [((),Result.ok token)] ∧
  Functional13 [((),Result.ok loader)] ∧
  Functional13 [((),Result.ok (1#usize))] ∧
  Functional13 [((),Result.ok (1#usize))] ∧
  (∀ i ∈ ([4,3,6,5,7] : List (Fin 8)), (a i,back i).1 = a i)

theorem other_assignments14 (token loader : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (images : Fin 8 → Slice U8)
    (lamports : PoolCellLamports) (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1)
    (unique : Function.Injective (fun i => (a i).key)) :
    OtherAssignments14 token loader a images lamports back inputs rootBytes sourceCopy vaultCopy := by
  have infos : Function.Injective a := fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  exact ⟨assignments_functional14 _ _ _ infos,functional_singleton14 _ _,
    assignments_of_implication14 _ _ _ (fun _ _ _ => rfl),
    assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ infos,
    assignments_functional14 _ _ _ infos,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,functional_singleton14 _ _,fun _ _ => rfl⟩

/-- Key-role order: master, lane, Token, mint, source authority, vault
PDA authority, and the zero-key constructor used at out-of-count indices. -/
def KeyRoles14 (token authority zero : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (i : Fin 7) : solana_pubkey.Pubkey :=
  if i = 0 then (a 0).key else if i = 1 then (a 1).key else if i = 2 then token
  else if i = 3 then (a 3).key else if i = 4 then (a 5).key else if i = 5 then authority else zero

/-- Final finite check. It contains no observation equation about an opaque
external. The lists include the inverse byte and find/create implications of
adopted rows, as well as every external explicitly appearing in Obs14. -/
def ObsConsistent13 (pool token loader authority zero : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (bytes : Fin 7 → Array U8 32#usize)
    (images : Fin 8 → Slice U8) (g : Fin 8 → Guard14) (r : Fin 8 → Release14)
    (lamports : PoolCellLamports) (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1) (p v ab : U8) : Prop :=
  BorrowAssignments14 a images g r ∧
  KeyAssignments14 (KeyRoles14 token authority zero a) bytes ∧
  PdaAssignments14 pool authority a inputs.master.identity.asset_mint inputs.lane.master (bytes 0) (bytes 1)
    inputs.lane.lane_id inputs.master.bump inputs.lane.bump p v ab ∧
  OtherAssignments14 token loader a images lamports back inputs rootBytes sourceCopy vaultCopy

/-- Independently selects a compatible key table before Obs, then checks
all remaining tables for arbitrary closed-computation outputs. Data handles
and Ref guards have an explicitly named no-alias supplied domain. -/
theorem obs_consistent13 (pool token loader authority : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (fixed : Fixed10) (total : PubkeyBytesTotality14) :
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize),
      solana_pubkey.Pubkey.new_from_array (Array.repeat 32#usize (0#u8)) = .ok zero ∧
      bytes 6 = Array.repeat 32#usize (0#u8) ∧
      (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token authority zero a i) = .ok (bytes i)) ∧
      ∀ (images : Fin 8 → Slice U8) (g : Fin 8 → Guard14) (r : Fin 8 → Release14)
        (lamports : PoolCellLamports) (back : Fin 8 → solana_account_info.AccountInfo → Unit)
        (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize)
        (sourceCopy vaultCopy : account_write.AccountCopyV1) (p v ab : U8),
      Function.Injective (fun i => (a i).key) → Function.Injective g →
      Function.Injective (fun i => (a i).data) →
      ObsConsistent13 pool token loader authority zero a bytes images g r lamports back inputs rootBytes sourceCopy vaultCopy p v ab := by
  obtain ⟨zero,zeroCtor,zeroBytes⟩ := fixed.2.1.2 (Array.repeat 32#usize (0#u8))
  obtain ⟨bytes,returned,checked⟩ := key_assignments_from_totality14 fixed.2.1 total (KeyRoles14 token authority zero a)
  have last : bytes 6 = Array.repeat 32#usize (0#u8) := by
    have h := returned 6
    simp only [KeyRoles14] at h
    exact Result.ok_injective (h.symm.trans zeroBytes)
  refine ⟨zero,bytes,zeroCtor,last,returned,?_⟩
  intro images g r lamports back inputs rootBytes sourceCopy vaultCopy p v ab unique guards cells
  exact ⟨borrow_assignments14 a images g r unique guards cells,checked,
    pda_assignments14 pool authority a inputs.master.identity.asset_mint inputs.lane.master (bytes 0) (bytes 1)
      inputs.lane.lane_id inputs.master.bump inputs.lane.bump p v ab,
    other_assignments14 token loader a images lamports back inputs rootBytes sourceCopy vaultCopy unique⟩

#print axioms functional_singleton14
#print axioms other_assignments14
#print axioms obs_consistent13
end AspisRefine.BorrowFix14
end
