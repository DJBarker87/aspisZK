import compose5.Custody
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
open V2.Funds2.MarkerUniqueness24 V2.Compose.Step3.Linked.Withdrawal
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h


def markerSeed := Array.make 32#usize [82#u8,30#u8,117#u8,52#u8,127#u8,76#u8,94#u8,34#u8,34#u8,114#u8,61#u8,113#u8,63#u8,6#u8,44#u8,2#u8,18#u8,66#u8,37#u8,110#u8,59#u8,24#u8,3#u8,58#u8,67#u8,59#u8,14#u8,67#u8,103#u8,49#u8,25#u8,39#u8]
def createData := Array.make 124#usize [3#u8,0#u8,0#u8,0#u8,34#u8,8#u8,198#u8,55#u8,61#u8,211#u8,19#u8,178#u8,242#u8,118#u8,165#u8,45#u8,20#u8,254#u8,147#u8,25#u8,55#u8,157#u8,211#u8,124#u8,152#u8,170#u8,59#u8,88#u8,182#u8,77#u8,252#u8,152#u8,45#u8,26#u8,82#u8,63#u8,32#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,82#u8,30#u8,117#u8,52#u8,127#u8,76#u8,94#u8,34#u8,34#u8,114#u8,61#u8,113#u8,63#u8,6#u8,44#u8,2#u8,18#u8,66#u8,37#u8,110#u8,59#u8,24#u8,3#u8,58#u8,67#u8,59#u8,14#u8,67#u8,103#u8,49#u8,25#u8,39#u8,0#u8,177#u8,18#u8,0#u8,0#u8,0#u8,0#u8,0#u8,48#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8,65#u8]
def infos := (Array.make 4#usize [a 5,a 4,a 0,a 6]).to_slice
def signers := (Array.make 1#usize [seeds0]).to_slice
def createIx : solana_instruction.Instruction :=
  ⟨keyAt s 6,alloc.slice.Slice.into_vec (Array.make 3#usize
    [⟨keyAt s 5,true,true⟩,⟨keyAt s 4,false,true⟩,⟨keyAt s 0,true,false⟩]).to_slice,
    alloc.slice.Slice.into_vec createData.to_slice⟩

/-- External marker calls on the witness only. The 124-byte system
instruction creates a 48-byte account. The readback is at index one. -/
structure Creation (rent : solana_rent.Rent) (seed : Str) : Prop where
  text : AspisV2Pool.core.str.converts.from_utf8 markerSeed.to_slice = .ok (.Ok seed)
  key : AspisV2Pool.solana_pubkey.Pubkey.create_with_seed (a 0).key seed (pk s program) = .ok (.Ok (a 4).key)
  empty : solana_account_info.AccountInfo.data_is_empty (a 4) = .ok true
  lamports : solana_account_info.AccountInfo.impl.lamports (a 4) = .ok 0#u64
  minimum : solana_rent.Rent.minimum_balance rent 48#usize = .ok 1224960#u64
  exempt : solana_rent.Rent.is_exempt rent 1224960#u64 48#usize = .ok true
  payer : cloned (a 5)
  marker : cloned (a 4)
  system : cloned (a 6)
  ix : solana_system_interface.instruction.create_account_with_seed (a 5).key (a 4).key (a 0).key
    seed 1224960#u64 48#u64 (pk s program) = .ok (createIx s)
  call : account_write.invoke_signed_copy_v1 (createIx s) (infos s h) signers 1#usize =
    .ok (.Ok (prepared s 4))

theorem fresh {rb rent seed} (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (e : Environment s h) (c : Creation s h rent seed) :
    processor.fresh_account_creation_amounts_v1 (a 5) (a 5).owner (a 4) (a 6) 48#usize rent =
      .ok (.Ok (1224960#u64,0#u64)) := by
  have pay : processor.require_payer_owner_and_system_program_v1 (a 5) (a 5).owner (a 6) = .ok (.Ok ()) := by
    have shared (x : PK) : core.cmp.impls.PartialEqShared.ne
        AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey x x = .ok false := same sdk.pubkeyEq x
    unfold processor.require_payer_owner_and_system_program_v1
    simp only [info,show signer 5 = true from rfl,show writable 5 = true from rfl,
      show executable 5 = false from rfl,show executable 6 = true from rfl,
      show signer 6 = false from rfl,show writable 6 = false from rfl,
      sdk.systemId,e.native,bind_ok,show pk s (owner 5) = keyAt s 6 from rfl,shared,
      Bool.false_eq_true,↓reduceIte]
  unfold processor.fresh_account_creation_amounts_v1
  simp only [pay,bind_ok,try_branch_ok,sdk.systemId,show (a 4).owner = keyAt s 6 from rfl,
    same sdk.pubkeyEq,Bool.false_eq_true,↓reduceIte,c.empty,c.minimum,lift,c.lamports]
  rfl

theorem created {rb rent seed} (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (e : Environment s h) (c : Creation s h rent seed) :
    processor.create_or_allocate_with_seed_copy_with_rent_v1 rt () (a 5) (a 4) (a 0) seed (a 6)
      48#usize (pk s program) seeds0 rent = .ok (.Ok (prepared s 4),()) := by
  obtain ⟨_,m⟩ := e.ops.cpi.clone 0 (by decide)
  obtain ⟨_,x⟩ := c.payer
  obtain ⟨_,y⟩ := c.marker
  obtain ⟨_,z⟩ := c.system
  have call := c.call
  unfold infos signers at call
  unfold processor.create_or_allocate_with_seed_copy_with_rent_v1
  simp only [fresh s h sdk e c,bind_ok,try_branch_ok,Aeneas.Std.uncurry,m,x,y,z,↓reduceIte,lift,
    show UScalar.cast .U64 48#usize = 48#u64 by apply UScalar.val_eq_imp; simp,
    c.ix,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1,call]

#print axioms created
end V2.Compose.Step3.Capture
