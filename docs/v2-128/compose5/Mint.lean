import compose5.Instance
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
open vault V2.Funds5P.InitState
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h


def units := Array.make 8#usize [0#u8,232#u8,118#u8,72#u8,23#u8,0#u8,0#u8,0#u8]
theorem mint : parse_legacy_mint_v1 (contents 11) =
    .ok (.Ok ⟨core.num.U64.from_le_bytes units,6#u8⟩) := by
  have f : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      data11.to_slice {«end» := 36#usize} = .ok (zeroData 36#usize) := rfl
  have g : rest data11.to_slice 46#usize = .ok (zeroData 36#usize) := rfl
  have u : part data11.to_slice 36#usize 44#usize = .ok units.to_slice := rfl
  unfold rest at g
  unfold part at u
  unfold parse_legacy_mint_v1
  simp only [show contents 11 = data11.to_slice from rfl,sizeOfArray,LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES,
    TOKEN_MINT_FREEZE_AUTHORITY_OFFSET,TOKEN_MINT_INITIALIZED_OFFSET,TOKEN_MINT_SUPPLY_OFFSET,
    TOKEN_MINT_DECIMALS_OFFSET,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,f,g,u,no_pubkey,bind_ok,
    try_branch_ok,show data11.to_slice.index_usize 45#usize = .ok 1#u8 from rfl,exactArray,lift,
    show data11.to_slice.index_usize 44#usize = .ok 6#u8 from rfl]

def hints : Option VaultBumpHintsV1 := some ⟨254#u8,253#u8⟩
def vaultSeeds := (Array.make 3#usize [POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,pk_master.to_slice,bump 253#u8]).to_slice
def authSeeds := (Array.make 2#usize [POOL_V1_VAULT_AUTHORITY_SEED,pk_master.to_slice]).to_slice
structure TokenCalls : Prop where
  authority : solana_pubkey.Pubkey.find_program_address authSeeds (pk s program) =
    .ok ((a 14).key,254#u8)
  vault : derived s h 12 vaultSeeds
  empty : solana_account_info.AccountInfo.data_is_empty (a 14) = .ok true
  mintRead : readable (a 11)
  vaultRead : readable (a 12)
  recipientRead : readable (a 13)
  payoutRead : readable (a 16)

theorem authKey {rb} (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (o : Operations s h) (w : TokenCalls s h) :
    withdrawal_vault_authority_v1 (pk s program) (a 0).key (a 14).key (a 14).owner
      (a 14).executable (a 14).is_signer (a 14).is_writable true hints =
      .ok (.Ok ((a 14).key,254#u8)) := by
  have find := w.authority
  unfold authSeeds at find
  unfold withdrawal_vault_authority_v1 pool_v1_vault_authority_address
  simp only [o.spl.asRef,lift,bind_ok,find,Aeneas.Std.uncurry,hints,bne_self_eq_false,
    Bool.false_eq_true,↓reduceIte,same sdk.pubkeyEq,sdk.systemId,
    show (a 14).owner = keyAt s 6 from rfl,show (a 14).executable = false from rfl,
    show (a 14).is_signer = false from rfl,show (a 14).is_writable = false from rfl]

theorem vaultKey (eq : PoolPubkeyEqRow) (o : Operations s h) (w : TokenCalls s h) :
    withdrawal_vault_address_ok_v1 (pk s program) (a 0).key (a 12).key hints = .ok true := by
  have p := derivedKey s h eq 12 _ w.vault
  unfold vaultSeeds bump at p
  unfold withdrawal_vault_address_ok_v1
  simp only [hints,o.spl.asRef,lift,bind_ok,p]

theorem tokenOwner (eq : PoolPubkeyEqRow) (o : Operations s h)
    (i : Slot) (flag : Bool) (own : (a i).owner = pk s pk_token)
    (e : (a i).executable = false) (f : (a i).is_signer = false) (g : (a i).is_writable = flag) :
    require_token_owned_account (a i) flag = .ok (.Ok ()) := by
  unfold require_token_owned_account
  simp only [o.spl.token,own,same eq,bind_ok,e,f,g,Bool.false_eq_true,↓reduceIte,bne_self_eq_false]

theorem programToken (eq : PoolPubkeyEqRow) (env : Environment s h) :
    processor.require_token_program_account (a 15) = .ok (.Ok ()) := by
  have ok : core.cmp.impls.PartialEqShared.ne AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey
      (a 15).key (pk s pk_token) = .ok false := same eq _
  obtain ⟨_,other⟩ := env.other
  have loader : processor.supported_program_loader (a 15).owner = .ok true :=
    checksLoader s h eq env.loader other
  unfold processor.require_token_program_account
  simp only [env.ops.spl.token,loader,ok,bind_ok,show (a 15).executable = true from rfl,
    show (a 15).is_signer = false from rfl,show (a 15).is_writable = false from rfl,
    Bool.false_eq_true,↓reduceIte]

#print axioms mint
#print axioms authKey
end V2.Compose.Step3.Capture
