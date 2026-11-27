import AspisMerkleKeys

/-! Exact symbolic semantics of the emitted adjacent-swap insertion loop.
No tree or concrete query vector is normalized here. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
abbrev Keys := Aeneas.Std.Array U64 22#usize

/-- The two list writes performed by Slice.swap, retaining the fixed width. -/
def swapKeys (keys : Keys) (j : Nat) : Keys :=
  Array.from ((keys.val.set (j-1) keys.val[j]!).set j keys.val[j-1]!)
    (by simp [keys.property])

/-- A bounded, structurally recursive description of one insertion pass. -/
def insertPass : Nat → Keys → Keys
  | 0, keys => keys
  | j+1, keys =>
      if keys.val[j]!.val > keys.val[j+1]!.val then
        insertPass j (swapKeys keys (j+1))
      else keys

theorem insertion_decrement (j : Usize) (positive : 0 < j.val) :
    (Usize.wrapping_sub j 1#usize).val = j.val-1 := by
  have hb := j.hSize
  simp only [Usize.wrapping_sub_val_eq]
  have hone : (1#usize).val = 1 := by scalar_tac
  rw [hone]
  have he : j.val + (UScalar.size .Usize - 1) =
      (j.val-1) + UScalar.size .Usize := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val-1 < UScalar.size .Usize)]

theorem insertion_body (keys : Keys) (j : Usize) (bound : j.val < 22) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop1_loop0.body keys j =
      if j.val = 0 then .ok (.done keys)
      else if keys.val[j.val-1]!.val > keys.val[j.val]!.val then
        .ok (.cont (swapKeys keys j.val, Usize.wrapping_sub j 1#usize))
      else .ok (.done keys) := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop1_loop0.body
  by_cases hz : j.val = 0
  · simp [hz]
  · have hp : 0 < j.val := by omega
    have hs := insertion_decrement j hp
    have guard : (j > 0#usize) = True := by simp [UScalar.lt_equiv, hp]
    simp only [guard, ↓reduceIte]
    simp [Array.index_usize, hs, bound, show j.val-1 < 22 by omega,
      keys.property, lift, core.slice.Slice.swap, Slice.index_usize,
      Slice.update, Array.to_slice_mut, Array.to_slice,
      Array.from_slice, swapKeys, hz, UScalar.lt_equiv]

theorem insertion_loop (keys : Keys) (j : Usize) (bound : j.val < 22) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop1_loop0 keys j =
      .ok (insertPass j.val keys) := by
  generalize hn : j.val = n
  induction n using Nat.strong_induction_on generalizing keys j with
  | h n ih =>
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop1_loop0
    rw [loop]
    dsimp only
    rw [insertion_body keys j bound]
    cases n with
    | zero => simp [hn, insertPass]
    | succ n =>
      have hz : j.val ≠ 0 := by omega
      simp only [hz, ↓reduceIte]
      split <;> rename_i hg
      · have hs := insertion_decrement j (by omega)
        have hrec :=  ih n (by omega) (swapKeys keys j.val)
          (Usize.wrapping_sub j 1#usize) (by omega) (by omega)
        simp only [hn, Nat.add_sub_cancel] at hg
        simp only [insertPass, if_pos hg]
        simpa [aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop1_loop0,
          hn] using hrec
      · simp only [hn, Nat.add_sub_cancel] at hg
        simp only [insertPass, if_neg hg]
        simp

#print axioms insertion_decrement
#print axioms insertion_body
#print axioms insertion_loop
end AspisRefine.Merkle
