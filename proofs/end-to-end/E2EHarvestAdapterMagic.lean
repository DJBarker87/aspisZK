import E2EHarvestSnapshot
import AspisPaymentReturnTrace

set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.G1
open Aeneas Aeneas.Std AspisX1 AspisRefine AspisRefine.Payment AspisRefine.Stage2
open aspis_statement.pool_v1.pair_forest_terminal
attribute [local instance] Classical.propDecidable

private theorem spec_of_result {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ a, m = .ok a ∧ p a := by
  cases hm : m with
  | ret a => exact ⟨a, rfl, by simpa [hm] using h⟩
  | vis e k => simp [hm] at h
  | div => simp [hm] at h

theorem sliceEq (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = .ok (decide (a = b)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b (by
    intro x y; simp [core.cmp.PartialEq.ne.default, bind_tc_eq])
  obtain ⟨out, he, hp⟩ := spec_of_result hs
  rw [he]
  cases out <;> simp_all


theorem full_slice {n : Usize} (a : Array U8 n) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) a () = .ok (Array.to_slice a) := by
  simp! only [core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index]

theorem magic_prefix (data : Slice U8)
    (h : r1_pool_adapter.owned.terminal_request_magic_differs data = .ok false) :
    data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8] := by
  unfold r1_pool_adapter.owned.terminal_request_magic_differs at h
  obtain ⟨o,ho,h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases o with
  | none => cases Result.ok_injective h
  | some s =>
    simp only [full_slice,bind_tc_eq,bind_ok] at h
    change (do let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s
                  (Array.to_slice POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC)
               Result.ok (!b)) = .ok false at h
    rw [sliceEq] at h
    simp at h
    subst s
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      Slice.subslice, Slice.length] at ho
    split_ifs at ho
    · have eq := Option.some.inj (Result.ok_injective ho)
      have v := congrArg Slice.val eq
      simp only [Slice.from_val, List.slice, List.drop_zero] at v
      have small : (4#usize).val = 4 := by scalar_tac
      rw [small, Nat.sub_zero] at v
      rw [v]
      simp only [POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC, Array.to_slice, Array.make, Slice.from_val]
      <;> rfl
    · cases Result.ok_injective ho

theorem accepted_magic {dc : DataCells} {lc : LamportCells} {H : AspisRefine.Oracle}
    {ix : AspisX2.solana_instruction.Instruction} {infos : Slice AspisX2.solana_account_info.AccountInfo}
    (accepted : SnapshotAccepted dc lc H ix infos) :
    ix.data.slice.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8] := by
  obtain ⟨_,_,_,_,h⟩ := accepted
  unfold entry at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
  obtain ⟨b,hm,h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases b with
  | true => cases Result.ok_injective h
  | false => exact magic_prefix _ hm

#print axioms accepted_magic
end AspisE2E.PortH.G1
