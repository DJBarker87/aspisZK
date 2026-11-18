import AspisDepositObsConsistent14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
attribute [local instance] Classical.propDecidable

/-- Key-domain form of the nonzero master/mint/Token identity bindings.
No key is assumed to have a successful SDK call in this domain condition. -/
def NonzeroKeyDomain14 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo) : Prop :=
  ∀ zero, solana_pubkey.Pubkey.new_from_array (Array.repeat 32#usize (0#u8)) = .ok zero →
    (a 0).key ≠ zero ∧ (a 3).key ≠ zero ∧ token ≠ zero

def EntryImages14 (token : solana_pubkey.Pubkey) (base : account_write.AccountCopyV1)
    (bytes : Fin 7 → Array U8 32#usize) (masterImage : Array U8 384#usize)
    (laneImage : Array U8 768#usize) (pageImage : Array U8 8256#usize) (i : Fin 8) : Slice U8 :=
  if i = 0 then Array.to_slice masterImage else if i = 1 then Array.to_slice laneImage
  else if i = 2 then Array.to_slice pageImage else if i = 3 then Array.to_slice MintImage14
  else if i = 4 then (TokenImage10 base token (Head14 (bytes 3) (bytes 4)) (1#u8)).copied_data.deref
  else if i = 6 then (TokenImage10 base token (Head14 (bytes 3) (bytes 5)) (0#u8)).copied_data.deref
  else Slice.from [] (by simp)

/-- ONE common relative witness and its independent final finite check.
The key representations are selected before the computation targets or Obs
are used. All hash-dependent bytes are obtained from Closed's existentials.
The new key-return premise is explicitly separate from the adopted rows.
The request instance is proved at amount one; the false universal request
codec target is not a member of Closed14. -/
theorem relative_whole_and_consistent14
    (pool token loader vaultAuthority : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (g : Fin 8 → Guard14) (r : Fin 8 → Release14)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality14 : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (unique : Function.Injective (fun i => (raw i).key))
    (tokenKey : (raw 7).key = token) (nonzeroKeys : NonzeroKeyDomain14 token raw)
    (dataHandlesDistinct14 : Function.Injective (fun i => (raw i).data))
    (refGuardsDistinct14 : Function.Injective g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) (closed : Closed14) :
    let a := Accounts13 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize) (pageImage : Array U8 8256#usize),
    inputs.master = MasterValue12 (bytes 0) (bytes 3) (bytes 2) deployment registry authority binding (1#u32) masterBump ∧
    let images := EntryImages14 token base bytes masterImage laneImage pageImage
    let cells := Cells14 a images
    let root := WitnessRoot10 pool token a cells lamports base rest (Head14 (bytes 3) (bytes 4))
      (Head14 (bytes 3) (bytes 5)) inputs.next_lane_image rootBytes
    ObsConsistent13 pool token loader vaultAuthority zero a bytes images g r lamports back inputs rootBytes
      (SourceCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump vaultBump authorityBump ∧
    (∀ i, cells (a i).data = images i) ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token vaultAuthority zero a i) = .ok (bytes i)) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs14 pool token loader vaultAuthority a (bytes 0) (bytes 1) (bytes 3) (bytes 2) (bytes 4) (bytes 5)
       pageBump vaultBump authorityBump masterImage laneImage pageImage rootBytes inputs cells lamports base g r back →
     HandlerSuccess10 pool a rent runtime runtime ∧ HypothesesExceptHandler10 pool token a cells lamports root) := by
  dsimp only
  let a := Accounts13 pool token loader raw
  have uniqueA : Function.Injective (fun i => (a i).key) := unique
  have handlesA : Function.Injective (fun i => (a i).data) := dataHandlesDistinct14
  obtain ⟨zero,bytes,zeroCtor,zeroBytes,returned,checked⟩ := obs_consistent13 pool token loader vaultAuthority a fixed keyReturnTotality14
  have nzkey := nonzeroKeys zero zeroCtor
  have nz : ∀ i : Fin 7, KeyRoles14 token vaultAuthority zero a i ≠ zero →
      (bytes i).val ≠ List.replicate 32 (0#u8) := by
    intro i different equal
    have arrayEqual : bytes i = Array.repeat 32#usize (0#u8) := by
      apply Aeneas.Std.Array.ext
      simpa [Array.repeat] using equal
    have ctor := fixed.2.1.1 _ _ (returned i)
    rw [arrayEqual] at ctor
    exact different (Result.ok_injective (ctor.symm.trans zeroCtor))
  have nzM := nz 0 (by simpa [KeyRoles14,a,Accounts13] using nzkey.1)
  have nzT := nz 2 (by simpa [KeyRoles14] using nzkey.2.2)
  have nzMint := nz 3 (by simpa [KeyRoles14,a,Accounts13] using nzkey.2.1)
  have nonzero : ∀ b ∈ [bytes 0,bytes 3,bytes 2,deployment,registry,authority,binding],
      b.val ≠ List.replicate 32 (0#u8) := by
    intro b member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | h | h | h | h
    · exact nzM
    · exact nzMint
    · exact nzT
    all_goals subst b; exact nonzeroBindings _ (by simp)
  obtain ⟨masterImage,laneImage,inputs,rootBytes,pageImage,masterValue,whole⟩ :=
    whole_relative14 pool token loader vaultAuthority raw (bytes 0) (bytes 1) (bytes 3) (bytes 2)
      deployment registry authority binding (bytes 4) (bytes 5) masterBump laneBump pageBump vaultBump authorityBump
      base rest rent runtime fixed programsDifferent unique tokenKey nonzero chunks closed
  let images := EntryImages14 token base bytes masterImage laneImage pageImage
  let cells := Cells14 a images
  refine ⟨zero,bytes,masterImage,laneImage,inputs,rootBytes,pageImage,masterValue,
    checked images g r lamports back inputs rootBytes _ _ pageBump vaultBump authorityBump uniqueA refGuardsDistinct14 handlesA,
    cells_at14 a images handlesA,returned,?_⟩
  intro carried cloneRow obs
  have result := whole cells lamports g r back carried cloneRow obs
  exact result.2.2.2.2.2

#print axioms relative_whole_and_consistent14
end AspisRefine.BorrowFix14
end
