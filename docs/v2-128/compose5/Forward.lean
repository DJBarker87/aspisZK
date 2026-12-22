import compose5.Cpi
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

def readonlyInfo (i : Slot) : AspisV2.solana_account_info.AccountInfo :=
  ⟨(a i).key,(a i).lamports,(a i).data,(a i).owner,(a i).rent_epoch,false,false,(a i).executable⟩
def forwarded := (Array.make 7#usize [
    readonlyInfo s h 10,readonlyInfo s h 0,readonlyInfo s h 1,readonlyInfo s h 2,readonlyInfo s h 7,readonlyInfo s h 8,readonlyInfo s h 17]).to_slice

theorem projection : Forwarded (inputs s h) (layout s) (forwarded s h) := by
  refine ⟨⟨a 10,readonlyInfo s h 10,position s h 10 _ rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨a 0,readonlyInfo s h 0,position s h 0 _ rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨a 1,readonlyInfo s h 1,position s h 1 _ rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨a 2,readonlyInfo s h 2,position s h 2 _ rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨a 7,readonlyInfo s h 7,position s h 7 _ rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨a 8,readonlyInfo s h 8,position s h 8 _ ?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨a 17,readonlyInfo s h 17,position s h 17 _ rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  change (Usize.wrapping_add 7#usize 1#usize).val = 8
  exact V2.Funds5P.InitState.usize_wrapping_add_val _ _ (by decide)

def adapter : Prop :=
  AspisV2.r1_pool_adapter_w24.process_w24 (keyAt s 9) (forwarded s h) request.to_slice =
    .ok (.Ok responseVec)
theorem dispatchLink (run : adapter s h)
    (publish : AspisV2.set_return_data_v1 response.to_slice = .ok ()) :
    DispatchLinkW24 (inputs s h) (layout s) request.to_slice response.to_slice := by
  intro _
  refine ⟨a 9,_,responseVec,position s h 9 _ rfl,projection s h,run,?_,deref _⟩
  rw [responseVec,deref]
  exact publish

def registry := (Array.make 2#usize [a 7,a 8]).to_slice
theorem reg :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) (inputs s h)
      { start := (layout s).registry_start, «end» := Usize.wrapping_add (layout s).registry_start 2#usize } =
        .ok (registry s h) := by
  have e : Usize.wrapping_add (layout s).registry_start 2#usize = 9#usize := by
    apply UScalar.val_eq_imp
    exact V2.Funds5P.InitState.usize_wrapping_add_val 7#usize 2#usize (by decide)
  rw [e]
  rfl
#print axioms projection
#print axioms dispatchLink
end V2.Compose.Step3.Capture
