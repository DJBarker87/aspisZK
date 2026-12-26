import funds5.Selection
import funds5.Forest
import funds4.NativePoolHandlers24
import funds5.Salt
import funds3.Poseidon24Match
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace V2.Funds5
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open V2.Funds2.RuntimeRows24
open AspisV2Pool.pair_forest_w24
variable {p : PK} {a : Slice AI} {ix : Slice U8} {rent : solana_rent.Rent}

open V2.Funds.BoundedCollision V2.Funds2.CheckpointProvenance24
open V2.Funds3.Poseidon24Match
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds.UtxoConservation24 V2.Funds.MerkleForest24
open V2.Funds3.WholeDispatch24 V2.Funds4.NativePoolHandlers24
open V2.Funds2.VaultCustody24 V2.Funds2.MarkerUniqueness24
open V2.Funds.DoubleSpend V2.Funds2.TheoremA5V2Pin2
variable {vs : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {enc : Digest24 → Array U8 40#usize} {cb : PoolCellBytes24} {rb : PoolRefBytes24}
    {cl : PoolCellLamports24} {pre post : State}

def DepositWrites (a : Slice AI) (mode : DepositPageMode24) (pageIdx : Usize)
    (inputs : DepositInputs24) (s t : State) : Prop :=
  ∀ l page j w,
    Slice.index_usize a 1#usize = .ok l →
    (∃ e, deposit_page_write_24 mode pageIdx l.key inputs.lane.tree.root inputs.next_root inputs.next_seq =
      .ok (.Ok (j,w,e))) → Slice.index_usize a j = .ok page →
    account_write.write_account_data_v1 l 0#usize 928#usize (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) →
    write_root_page_24 page w = .ok (.Ok ()) →
    ∃ u, WriteAt s u l 0#usize 928#usize (Array.to_slice inputs.next_lane_image) ∧ PageSteps u t page w

-- PROPOSED for the unsigned call in PIN-3 Funs.lean:41791-41816.
def NativeCopy (slice : Slice AI) (plan : vault.NativeDepositTransferPlanV1) (s : State) : Prop :=
  ∀ v back src dest, vault.exact_native_deposit_transfer_account_infos_v1 slice = .ok (.Ok v,back) →
    rt.invoke_copy_two_v1 () plan.instruction (Array.to_slice v) 0#usize 1#usize =
      .ok (.Ok (src,dest), ()) → dest = s plan.vault

theorem deposit_root (proc : processor.process_instruction p a ix = .ok (.Ok ()))
    (magic : classifyPoolMagic ix = .as2d) (ma : AccountsMatchState24 cb cl pre a)
    (native : ∀ i, load_deposit_inputs_24 p a ix = .ok (.Ok i) →
      vault.is_native_sol_identity_v1 i.master.identity = .ok true) :
    ∃ rent m inputs d start slice plan page len mode,
      Slice.index_usize a 0#usize = .ok m ∧
      load_deposit_inputs_24 p a ix = .ok (.Ok inputs) ∧
      decode_pair_forest_deposit_w24_instruction ix = .ok (.Ok d) ∧
      nativeRange a start = .ok slice ∧
      settle_deposit_transfer_24 rt p () a start (.Native plan) = .ok (.Ok (), ()) ∧
      write_deposit_accounts_24 a page len mode inputs = .ok (.Ok ()) ∧
      ∃ (small : d.lane_id.val < 8) (amt : inputs.amount.val < 2^30),
      ∀ prep settled, AtomPoolOwnerWriteRow24 p pre prep →
      (prep nv.vaultKey).copied_lamports = (pre nv.vaultKey).copied_lamports →
      (∀ v, Slice.index_usize slice 1#usize = .ok v → v.key = nv.vaultKey) →
      AtomPoolOwnerWriteRow24 p prep settled → NativeCopy slice plan settled →
      DepositWrites a mode page inputs settled post →
      Nonempty (RefinedRootWitness24 p m.key vs nv enc cb rb cl rent pre post
        (.as2d ⟨d.lane_id.val,small⟩ (digest24OfArray d.owner_key) ⟨inputs.amount.val,amt⟩
          (inputs.master.identity.asset_id.val : M24)
          (saltDigest d.lane_id.val inputs.lane.tree.next_leaf_index.val))) := by
  obtain ⟨_,length,run⟩ := process_instruction_complete_dispatch _ _ _ proc
  have dispatch := dispatch_pool_instruction_v1_exact _ _ _ length run
  rw [magic] at dispatch
  obtain ⟨rent,⟨⟩,_,h⟩ := dispatch
  obtain ⟨inputs,kind,start,expected,pl,upd,adj,page,len,mode,load,hn,plan,adjust,settle,write⟩ :=
    deposit_calls h
  rw [native _ load] at hn
  cases Result.ok_injective hn
  obtain ⟨m,slice,raw,hm,range,plan0,rfl⟩ := native_plan plan
  obtain ⟨final,rfl,_⟩ := adjust_deposit_transfer_plan_native_preserves_vault _ _ _ adjust
  obtain ⟨d,_,_,_,hd,small,_,_,amt,_⟩ := deposit_leaf load
  refine ⟨rent,m,inputs,d,start,slice,final,page,len,mode,hm,load,hd,range,settle,write,small,amt,?_⟩
  intro prep settled cpi same key sys copied writes
  refine ⟨.as2d _ _ _ _ _ a ix proc magic prep settled cpi same start inputs.amount rfl
    inputs.master.identity slice raw final upd plan0 ?_ adjust settle sys ?_ page len mode inputs write ?_⟩
  · rintro three v ⟨back,exact3⟩ idx
    have read := native_vault_index exact3 idx
    exact ⟨key _ read,indexed_match (native_match ma range) read⟩
  · rintro src dest ⟨s,v,hs,⟨back,hv⟩,invoke⟩
    change nativeRange a start = .ok s at hs
    rw [range] at hs
    cases Result.ok_injective hs
    exact copied v back src dest hv invoke
  · intro l pg j w hl pick hp wl wp
    obtain ⟨u,f,g⟩ := writes l pg j w hl pick hp wl wp
    exact ⟨u,f wl,page_effect wp g⟩

#print axioms deposit_root
end V2.Funds5
