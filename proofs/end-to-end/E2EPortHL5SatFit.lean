import E2EPortHL5SatCells
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.F16Audit
attribute [local instance] Classical.propDecidable
open AspisRefine.State.Log5 AspisRefine.State.Fold8 AspisRefine.State.Runtime6
open AspisRefine.PoolHash3 AspisRefine.BorrowFix12 AspisRefine.PoolHash2 AspisRefine.PoolHash1
open AspisSequenceInvariants.NativeBounds32
namespace Nine.Input
variable {n : Nine} (x : Input n)

structure Exempt : Prop where
  master : solana_rent.Rent.is_exempt x.rent n.masterRent 384#usize = .ok true
  lane : solana_rent.Rent.is_exempt x.rent n.laneRent 768#usize = .ok true

theorem zero_checks (p : x.Addresses) (r : x.Exempt) :
    pair_forest.require_initialize_accounts_zeroed_v1 n.pool x.accounts n.created x.rent =
      .ok (.Ok ()) := by
  have hm : pair_forest.require_initialize_account_zeroed_v1 n.pool x.accounts n.created 0#usize
      384#usize x.rent = .ok (.Ok ()) := by
    have h := x.masterInput.entry
    unfold pair_forest.FOREST_MASTER_ACCOUNT_INDEX at h
    simp only [pair_forest.require_initialize_account_zeroed_v1, index9 _ (show (0#usize).val < 9 by decide),
      bind_ok, h, first_index]
    exact x.zero_one (f := n.first) p.masterFlags (List.mem_cons_self ..) rfl r.master
  have hl (i : Fin 8) : pair_forest.require_initialize_account_zeroed_v1 n.pool x.accounts
      n.created (laneIndex i) 768#usize x.rent = .ok (.Ok ()) := by
    have hi : (laneIndex i).val < 9 := by rw [lane_val]; omega
    simp only [pair_forest.require_initialize_account_zeroed_v1, index9 _ hi,
      bind_ok, (x.laneInput i).entry, lane_index]
    exact x.zero_one (p.laneFlags i) (n.atLane_mem i) rfl r.lane
  have e0 : laneIndex 0 = 1#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h0 := hl 0
  rw [e0] at h0
  have e1 : laneIndex 1 = 2#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h1 := hl 1
  rw [e1] at h1
  have e2 : laneIndex 2 = 3#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h2 := hl 2
  rw [e2] at h2
  have e3 : laneIndex 3 = 4#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h3 := hl 3
  rw [e3] at h3
  have e4 : laneIndex 4 = 5#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h4 := hl 4
  rw [e4] at h4
  have e5 : laneIndex 5 = 6#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h5 := hl 5
  rw [e5] at h5
  have e6 : laneIndex 6 = 7#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h6 := hl 6
  rw [e6] at h6
  have e7 : laneIndex 7 = 8#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h7 := hl 7
  rw [e7] at h7
  simp only [pair_forest.require_initialize_accounts_zeroed_v1,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
    AspisE2E.LeafTreeCore.lane_bytes_const_768, hm, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok, h0,h1,h2,h3,h4,h5,h6,h7]

variable {data : Slice U8} (y : x.Images data)

theorem fits (im : Fin 8 → Array U8 768#usize)
    (imageAt : ∀ i, Slice.index_usize y.lanes.deref (laneId i) = .ok (im i)) :
    pair_forest.initialize_writes_fit_v1 x.accounts n.created y.master y.lanes.deref =
      .ok (.Ok true) := by
  have hm := x.data_len 0#usize n.first 384#usize rfl first_index
  have hl (i : Fin 8) := x.data_len (laneIndex i) (n.atLane i) 768#usize rfl (lane_index i)
  have e0 : laneIndex 0 = 1#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h0 := hl 0
  rw [e0] at h0
  have a0 : Slice.index_usize y.lanes.deref 0#usize = .ok (im 0) := imageAt 0
  have e1 : laneIndex 1 = 2#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h1 := hl 1
  rw [e1] at h1
  have a1 : Slice.index_usize y.lanes.deref 1#usize = .ok (im 1) := imageAt 1
  have e2 : laneIndex 2 = 3#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h2 := hl 2
  rw [e2] at h2
  have a2 : Slice.index_usize y.lanes.deref 2#usize = .ok (im 2) := imageAt 2
  have e3 : laneIndex 3 = 4#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h3 := hl 3
  rw [e3] at h3
  have a3 : Slice.index_usize y.lanes.deref 3#usize = .ok (im 3) := imageAt 3
  have e4 : laneIndex 4 = 5#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h4 := hl 4
  rw [e4] at h4
  have a4 : Slice.index_usize y.lanes.deref 4#usize = .ok (im 4) := imageAt 4
  have e5 : laneIndex 5 = 6#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h5 := hl 5
  rw [e5] at h5
  have a5 : Slice.index_usize y.lanes.deref 5#usize = .ok (im 5) := imageAt 5
  have e6 : laneIndex 6 = 7#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h6 := hl 6
  rw [e6] at h6
  have a6 : Slice.index_usize y.lanes.deref 6#usize = .ok (im 6) := imageAt 6
  have e7 : laneIndex 7 = 8#usize := by apply UScalar.eq_of_val_eq; rw [lane_val]; rfl
  have h7 := hl 7
  rw [e7] at h7
  have a7 : Slice.index_usize y.lanes.deref 7#usize = .ok (im 7) := imageAt 7
  simp only [pair_forest.initialize_writes_fit_v1,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
    AspisE2E.LeafTreeCore.lane_bytes_const_768, hm, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok, h0,h1,h2,h3,h4,h5,h6,h7,a0,a1,a2,a3,a4,a5,a6,a7,lift,array_len12,write_full,↓reduceIte]

def outputs (p : x.Addresses) (r : x.Exempt) (im : Fin 8 → Array U8 768#usize)
    (imageAt : ∀ i, Slice.index_usize y.lanes.deref (laneId i) = .ok (im i))
    (wm : account_write.write_account_data_v1 x.ma 0#usize 384#usize y.master.to_slice = .ok (.Ok ()))
    (wl : ∀ i, account_write.write_account_data_v1 (x.la i) 0#usize 768#usize
      (im i).to_slice = .ok (.Ok ())) : Outputs y :=
  ⟨im, imageAt, x.zero_checks p r, x.fits y im imageAt, wm, wl⟩

#print axioms outputs
end Nine.Input
end AspisE2E.PortH.L5.Sat
