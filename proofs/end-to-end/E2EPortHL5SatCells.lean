import E2EPortHL5SatEnd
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

theorem write_full (dim : Usize) :
    pair_forest.write_range_fits_v1 dim 0#usize dim dim = .ok true := by
  have h : Usize.wrapping_sub dim 0#usize = dim := by
    apply UScalar.eq_of_val_eq
    rw [small_sub12 _ _ (Nat.zero_le _)]
    rfl
  have hl : 0#usize ≤ dim := Nat.zero_le _
  simp only [pair_forest.write_range_fits_v1, hl, ↓reduceIte, h, lift, bind_ok, le_refl, decide_true]

theorem Fixture.copy_len (f : Fixture) (dim : Usize) (h : f.space.val = dim.val) :
    f.fresh.copied_data.len = dim := by
  apply UScalar.eq_of_val_eq
  change f.fresh.copied_data.val.length = _
  rw [← vec_deref_val, f.fresh_bytes, List.length_replicate, h]

theorem Fixture.zeros (f : Fixture) (dim : Usize) (h : f.space.val = dim.val) :
    history.page_bytes_are_zero f.fresh.copied_data.deref = .ok true := by
  have e : f.fresh.copied_data.deref = (zeroBytes3 dim).to_slice := by
    apply Slice.ext
    rw [f.fresh_bytes, h]
    simp [Array.to_slice, Array.repeat, zeroBytes3, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  rw [e, page_zero3]

namespace Nine.Input
variable {n : Nine} (x : Input n)

theorem zero_one {a : AI} (flags : PdaFlags a) {f : Fixture} (hf : f ∈ n.jobs)
    {dim : Usize} (h : f.space.val = dim.val)
    (hr : solana_rent.Rent.is_exempt x.rent f.funding dim = .ok true) :
    pair_forest.require_program_owned_zeroed_copy_v1 a f.fresh n.pool dim x.rent = .ok (.Ok ()) := by
  have he := x.paFlags.eqRow
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at he
  have ho : f.fresh.copied_owner = n.pool := (n.batch.same f hf).2.1
  have hlam : f.fresh.copied_lamports = f.funding := rfl
  simp [pair_forest.require_program_owned_zeroed_copy_v1, history.require_program_account_owner_v1,
    ho, core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default, he, flags.executable,
    flags.writable, core.result.Result.Insts.CoreOpsTry.branch, f.copy_len dim h,
    f.zeros dim h, hlam, hr, bind_ok]

theorem data_len (i : Usize) (f : Fixture) (dim : Usize) (h : f.space.val = dim.val)
    (hi : Array.index_usize n.created.created i = .ok (some f.fresh)) :
    pair_forest.initialize_data_len_v1 x.accounts n.created i = .ok (.Ok dim) := by
  simp only [pair_forest.initialize_data_len_v1, hi, bind_ok, f.copy_len dim h]

theorem first_index :
    Array.index_usize n.created.created 0#usize = .ok (some n.first.fresh) := by
  simp only [Array.index_usize, Array.getElem?_Usize_eq, created_val, Batch.copies, jobs_eq]
  rfl

theorem lane_val (i : Fin 8) : (laneIndex i).val = 1 + i.val := by
    have hs : 20 < UScalar.size .Usize := by simpa [Usize.size] using (20#usize).hSize
    have h1 : pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX.val = 1 := by unfold pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX; rfl
    have hi : (laneId i).val = i.val := rfl
    rw [laneIndex, Usize.wrapping_add_val_eq, h1, hi, Nat.mod_eq_of_lt (by omega)]

theorem lane_index (i : Fin 8) :
    Array.index_usize n.created.created (laneIndex i) = .ok (some (n.atLane i).fresh) := by
  have hv := lane_val i
  simp only [Array.index_usize, Array.getElem?_Usize_eq, created_val, Batch.copies, jobs_eq, hv]
  fin_cases i <;> rfl

#print axioms zero_one
end Nine.Input
end AspisE2E.PortH.L5.Sat
