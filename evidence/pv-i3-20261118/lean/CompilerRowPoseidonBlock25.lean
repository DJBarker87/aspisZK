import CompilerRowPoseidonPerm2_25
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_block_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The inner round-row writer never touches cells from 192 on. -/
theorem round_row_hi25 (platform : I1.PlatformWord64) rounds block r out (hr : r.val < 11)
    (h : write_block_rounds_loop0_loop0 rounds block r 0#usize = ok out) :
    ∀ j, 192 ≤ j → out[j]! = block[j]! := by
  apply writer_read_invariant
    (fun s => write_block_rounds_loop0_loop0.body rounds r s.1 s.2)
    (fun s => s.2.val ≤ 16 ∧ ∀ j, 192 ≤ j → s.1[j]! = block[j]!)
    (fun b => ∀ j, 192 ≤ j → b[j]! = block[j]!)
    ?_ block 0#usize out ⟨by change (0:Nat) ≤ 16; decide, fun _ _ => rfl⟩ h
  intro b lane res hi hh
  dsimp only at hi
  unfold write_block_rounds_loop0_loop0.body at hh
  split at hh
  · rename_i hl
    change lane.val < 16 at hl
    simp only [lift, bind_ok] at hh
    obtain ⟨a, ha, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨x, hx, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b', hu, hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have h1 := wrap_add_small platform r 1#usize (by simp; omega)
    have h2 := wrap_mul_small platform (Usize.wrapping_add r 1#usize) 16#usize
      (by rw [h1]; simp; omega)
    have h3 := wrap_add_small platform
      (Usize.wrapping_mul (Usize.wrapping_add r 1#usize) 16#usize) lane
      (by rw [h2, h1]; simp; omega)
    have hn := wrap_add_small platform lane 1#usize (by simp; omega)
    have hv : ((Usize.wrapping_mul (Usize.wrapping_add r 1#usize) 16#usize).wrapping_add lane).val =
        (r.val + 1) * 16 + lane.val := by rw [h3, h2, h1]; rfl
    dsimp only
    refine ⟨by rw [hn]; change lane.val + 1 ≤ 16; omega, ?_⟩
    intro j hj
    exact (update_read_frame b b' _ x j (by rw [hv]; omega) hu).trans (hi.2 j hj)
  · rename_i hl
    change ¬lane.val < 16 at hl
    cases Result.ok_injective hh
    exact hi.2

/-- Outer writer: low and high cells survive. -/
theorem rounds_frame25 (platform : I1.PlatformWord64) rounds block out
    (h : write_block_rounds_loop0 rounds block 0#usize = ok out) :
    ∀ j, (j < 16 ∨ 192 ≤ j) → out[j]! = block[j]! := by
  apply writer_read_invariant
    (fun s => write_block_rounds_loop0.body rounds s.1 s.2)
    (fun s => s.2.val ≤ 11 ∧ ∀ j, (j < 16 ∨ 192 ≤ j) → s.1[j]! = block[j]!)
    (fun b => ∀ j, (j < 16 ∨ 192 ≤ j) → b[j]! = block[j]!)
    ?_ block 0#usize out ⟨by change (0:Nat) ≤ 11; decide, fun _ _ => rfl⟩ h
  intro b r res hi hh
  dsimp only at hi
  unfold write_block_rounds_loop0.body at hh
  split at hh
  · rename_i hr
    change r.val < 11 at hr
    obtain ⟨b', hb, hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift, bind_ok] at hh
    cases Result.ok_injective hh
    have row := block_round_row platform rounds b r b' hr hb
    have hi' := round_row_hi25 platform rounds b r b' hr hb
    have hn := wrap_add_small platform r 1#usize (by simp; omega)
    dsimp only
    refine ⟨by rw [hn]; change r.val + 1 ≤ 11; omega, ?_⟩
    intro j hj
    rcases hj with hj | hj
    · exact (row.2 j (by omega)).trans (hi.2 j (Or.inl hj))
    · exact (hi' j hj).trans (hi.2 j (Or.inr hj))
  · rename_i hr
    change ¬r.val < 11 at hr
    cases Result.ok_injective hh
    exact hi.2

/-- Everything a written block exposes: the input row, the absorbed row, and the eleven round rows. -/
theorem write_block_read25 (platform : I1.PlatformWord64) pre ab rounds out
    (h : write_block pre ab rounds = ok out) :
    (∀ k, k < 16 → out[k]! = pre[k]!) ∧ (∀ k, k < 16 → out[192 + k]! = ab[k]!) ∧
    ∀ t k, t < 11 → k < 16 → out[(t + 1) * 16 + k]! = (rounds[t]!)[k]! := by
  unfold write_block at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  have ends := block_ends_loop_read platform pre ab _ b hb
  have fr := rounds_frame25 platform rounds b out h
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    exact (fr k (Or.inl hk)).trans (ends k hk).1
  · intro k hk
    exact (fr (192 + k) (Or.inr (by omega))).trans (ends k hk).2
  · intro t k ht hk
    exact block_rounds_read platform rounds b out h t k ht hk

/-- Whatever kind of block the writer builds, it is the write of one permutation. -/
theorem writer_chain_perm25 w p h blk
    (hc : aspis_statement.pool_v1.pair_forest_copy_builder.rust_writer_chain w p h = ok blk) :
    ∃ pre ab rounds, aspis_r0_poseidon_copy.perm_rounds pre ab = ok rounds ∧
      write_block pre ab rounds = ok blk := by
  unfold aspis_statement.pool_v1.pair_forest_copy_builder.rust_writer_chain at hc
  obtain ⟨b, hb, hc⟩ := I1.bind_returns _ _ _ hc
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hc
    obtain ⟨b1, hb1, hc⟩ := I1.bind_returns _ _ _ hc
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hc
      obtain ⟨pre, hpre, hc⟩ := I1.bind_returns _ _ _ hc
      obtain ⟨a, ha, hc⟩ := I1.bind_returns _ _ _ hc
      obtain ⟨i, hi, hc⟩ := I1.bind_returns _ _ _ hc
      obtain ⟨ab, hab, hc⟩ := I1.bind_returns _ _ _ hc
      obtain ⟨a1, ha1, hc⟩ := I1.bind_returns _ _ _ hc
      exact ⟨pre, ab, a1, ha1, hc⟩
    · simp only [↓reduceIte] at hc
      obtain ⟨a, ha, hc⟩ := I1.bind_returns _ _ _ hc
      exact ⟨_, _, a, ha, hc⟩
  · simp only [↓reduceIte] at hc
    obtain ⟨⟨l, r⟩, hch, hc⟩ := I1.bind_returns _ _ _ hc
    obtain ⟨pre, hpre, hc⟩ := I1.bind_returns _ _ _ hc
    obtain ⟨ab, hab, hc⟩ := I1.bind_returns _ _ _ hc
    obtain ⟨a, ha, hc⟩ := I1.bind_returns _ _ _ hc
    exact ⟨pre, ab, a, ha, hc⟩

end I2
