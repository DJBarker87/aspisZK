import E2EPortHL5Sep

/-! Entry-state checks for the preallocated slots of the successful initialization. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert AspisRefine.PoolHash4
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots

attribute [local instance] Classical.propDecidable


open AspisE2E.LeafTreeCore AspisE2E.PortH.M1 AspisRefine AspisRefine.Adapter

theorem preallocated {ac : Slice solana_account_info.AccountInfo} {po : solana_pubkey.Pubkey}
    {cr : pair_forest.InitializeCreatedV1} {i nb : Usize} {rent : solana_rent.Rent}
    {cells : PoolCellBytes} {st : PhysicalAccountState}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (hb : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (howner : ∀ i a, Slice.index_usize ac i = .ok a → a.owner = (st a.key).copied_owner)
    (hdata : ∀ i a, Slice.index_usize ac i = .ok a → cells a.data = (st a.key).copied_data.deref)
    (h : pair_forest.require_initialize_account_zeroed_v1 po ac cr i nb rent = .ok (.Ok ()))
    (hi0 : pair_forest.initialize_created_account_index_v1 i = .ok i)
    (hsize : (UScalar.cast UScalarTy.U64 nb).val = nb.val)
    (hn : cr.created.val[i.val]? = some none)
    (a : solana_account_info.AccountInfo) (hi : Slice.index_usize ac i = .ok a) :
    Sized po st a.key (UScalar.cast UScalarTy.U64 nb).val := by
  have hz : Array.index_usize cr.created i = .ok none := by
    simp only [Array.index_usize, Array.getElem?_Usize_eq, hn]
  unfold pair_forest.require_initialize_account_zeroed_v1 at h
  rw [hi0, bind_ok, hi, bind_ok, hz, bind_ok] at h
  change pair_forest.require_program_owned_zeroed a po nb rent = .ok (.Ok ()) at h
  have ho := zeroed_owner eqRow a po nb rent h
  refine ⟨(howner i a hi).symm.trans ho, ?_⟩
  rw [← hdata i a hi, hsize]
  unfold pair_forest.require_program_owned_zeroed at h
  obtain ⟨r, _, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok x =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨⟨r, rel⟩, hr, h⟩ := bind_ok_inv _ _ _ h
    cases r with
    | Err _ => simp at h
    | Ok g =>
      obtain ⟨sl, hs, h⟩ := bind_ok_inv _ _ _ h
      rw [← hb a g rel sl hr hs]
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; simp at h
      · rename_i hne
        simpa using hne

abbrev slots9 : List (Usize × Usize) := [(8#usize, 768#usize), (7#usize, 768#usize), (6#usize, 768#usize), (5#usize, 768#usize), (4#usize, 768#usize), (3#usize, 768#usize), (2#usize, 768#usize), (1#usize, 768#usize), (0#usize, 384#usize)]

theorem index9 (i : Usize) (hi : i.val < 9) :
    pair_forest.initialize_created_account_index_v1 i = .ok i := by
  unfold pair_forest.initialize_created_account_index_v1
  split
  · subst i; unfold pair_forest.FOREST_MASTER_ACCOUNT_INDEX; rfl
  · unfold pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX
    simp only [lift, bind_ok]
    congr 1
    apply UScalar.eq_of_val_eq
    have hs : 20 < UScalar.size .Usize := by simpa [Usize.size] using (20#usize).hSize
    have h1 : (1#usize).val = 1 := rfl
    rw [Usize.wrapping_sub_val_eq, Usize.wrapping_add_val_eq, h1,
      Nat.mod_eq_of_lt (show 1 + i.val < UScalar.size .Usize by omega),
      show 1 + i.val + (UScalar.size .Usize - 1) = i.val + UScalar.size .Usize by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem skip9 {ac : Slice solana_account_info.AccountInfo} {po : solana_pubkey.Pubkey}
    {cr : pair_forest.InitializeCreatedV1} {rent : solana_rent.Rent}
    {cells : PoolCellBytes} {st : PhysicalAccountState}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (hb : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (howner : ∀ i a, Slice.index_usize ac i = .ok a → a.owner = (st a.key).copied_owner)
    (hdata : ∀ i a, Slice.index_usize ac i = .ok a → cells a.data = (st a.key).copied_data.deref)
    (h : pair_forest.require_initialize_accounts_zeroed_v1 po ac cr rent = .ok (.Ok ())) :
    SkipOK po ac st slots9 cr.created.val := by
  unfold pair_forest.require_initialize_accounts_zeroed_v1 at h
  obtain ⟨r0, h0, h⟩ := bind_ok_inv _ _ _ h
  cases r0 with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  rw [AspisE2E.LeafTreeCore.lane_bytes_const_768, bind_ok] at h
  obtain ⟨r1, h1, h⟩ := bind_ok_inv _ _ _ h
  cases r1 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [bind_ok] at h
  obtain ⟨r2, h2, h⟩ := bind_ok_inv _ _ _ h
  cases r2 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [bind_ok] at h
  obtain ⟨r3, h3, h⟩ := bind_ok_inv _ _ _ h
  cases r3 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [bind_ok] at h
  obtain ⟨r4, h4, h⟩ := bind_ok_inv _ _ _ h
  cases r4 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [bind_ok] at h
  obtain ⟨r5, h5, h⟩ := bind_ok_inv _ _ _ h
  cases r5 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [bind_ok] at h
  obtain ⟨r6, h6, h⟩ := bind_ok_inv _ _ _ h
  cases r6 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [bind_ok] at h
  obtain ⟨r7, h7, h⟩ := bind_ok_inv _ _ _ h
  cases r7 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  simp only [bind_ok] at h
  obtain ⟨r8, h8, h⟩ := bind_ok_inv _ _ _ h
  cases r8 with
  | Err _ => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
  clear h
  unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES at h0
  intro i nb hm hn a hi
  simp only [slots9, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hij | hij | hij | hij | hij | hij | hij | hij | hij <;> cases hij
  · exact preallocated eqRow hb howner hdata h8 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) hn a hi
  · exact preallocated eqRow hb howner hdata h7 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) hn a hi
  · exact preallocated eqRow hb howner hdata h6 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) hn a hi
  · exact preallocated eqRow hb howner hdata h5 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) hn a hi
  · exact preallocated eqRow hb howner hdata h4 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) hn a hi
  · exact preallocated eqRow hb howner hdata h3 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) hn a hi
  · exact preallocated eqRow hb howner hdata h2 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) hn a hi
  · exact preallocated eqRow hb howner hdata h1 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) hn a hi
  · exact preallocated eqRow hb howner hdata h0 (index9 _ (by decide)) (by rw [UScalar.cast_val_eq]; rfl) hn a hi
#print axioms skip9
end AspisE2E.PortH.L5
