import PathLevelFrame
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

def PathLevelReads (bits : Array U32 24#usize)
    (current left right : Array (Array U32 8#usize) 24#usize)
    (buf : Array U32 1536#usize) (l : Nat) : Prop :=
  buf[pathBase l]! = bits[l]! ∧ ∀ k, k < 8 →
    buf[pathBase l + 1 + k]! = (current[l]!)[k]! ∧
    buf[pathBase l + 16 + k]! = (left[l]!)[k]! ∧
    buf[pathBase l + 24 + k]! = (right[l]!)[k]!

/-- One level-step writes the new level and preserves all earlier level reads. -/
theorem path_block_step (platform : I1.PlatformWord64) bits current left right buf level out
    (hl : level.val < 24)
    (hi : ∀ l, l < level.val → PathLevelReads bits current left right buf l)
    (h : write_path_block_loop.body bits current left right buf level =
      ok (.cont (out, level.wrapping_add 1#usize))) :
    ∀ l, l < level.val + 1 → PathLevelReads bits current left right out l := by
  unfold write_path_block_loop.body at h
  simp only [show level < 24#usize from hl, ↓reduceIte] at h
  obtain ⟨bit, hbit, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨c, hc, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨buf', hw, h⟩ := I1.bind_returns _ _ _ h
  simp only [lift, bind_ok] at h
  cases Result.ok_injective h
  have eb := index_read _ _ _ hbit
  have ea := index_read _ _ _ ha
  have el := index_read _ _ _ hb
  have er := index_read _ _ _ hc
  intro l hll
  by_cases he : l = level.val
  · subst l
    obtain ⟨row, hrow, _, hbase, hbound⟩ := path_base_layout platform level hl
    have reads := path_level_read platform buf level bit a b c out row hrow hbound hw
    refine ⟨?_, ?_⟩
    · simpa [hbase, eb] using reads.1
    · intro k hk
      simpa [PathLaneReads, hbase, ea, el, er] using reads.2 k hk
  · have hlt : l < level.val := by omega
    have sep := path_base_separated l level.val hlt
    have old := hi l hlt
    have frame (j : Nat) (hj : j < pathBase level.val) :=
      path_level_frame platform buf level bit a b c out hl j (Or.inl hj) hw
    refine ⟨(frame _ (by omega)).trans old.1, ?_⟩
    intro k hk
    exact ⟨(frame _ (by omega)).trans (old.2 k hk).1,
      (frame _ (by omega)).trans (old.2 k hk).2.1,
      (frame _ (by omega)).trans (old.2 k hk).2.2⟩

/-- Block-wide readback by induction on the emitted loop's levels. -/
theorem path_block_loop_read (platform : I1.PlatformWord64) bits current left right buf out
    (h : write_path_block_loop bits current left right buf 0#usize = ok out) :
    ∀ l, l < 24 → PathLevelReads bits current left right out l := by
  apply writer_read_invariant
    (fun p => write_path_block_loop.body bits current left right p.1 p.2)
    (fun p => p.2.val ≤ 24 ∧ ∀ l, l < p.2.val → PathLevelReads bits current left right p.1 l)
    (fun b => ∀ l, l < 24 → PathLevelReads bits current left right b l)
    ?_ buf 0#usize out ⟨by change (0 : Nat) ≤ 24; decide, by intro l hl; simp at hl⟩ h
  intro b level r hi hh
  dsimp only at hi
  have hs := hh
  unfold write_path_block_loop.body at hh
  split at hh
  · rename_i hl
    change level.val < 24 at hl
    obtain ⟨bit, _, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨a, _, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨c, _, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨d, _, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b', _, hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift, bind_ok] at hh
    cases Result.ok_injective hh
    have hn := wrap_add_small platform level 1#usize (by simp; omega)
    constructor
    · rw [hn]; change level.val + 1 ≤ 24; omega
    · intro l hll
      apply path_block_step platform bits current left right b level b' hl hi.2 hs l
      simpa [hn] using hll
  · rename_i hl
    change ¬level.val < 24 at hl
    cases Result.ok_injective hh
    intro l hll
    exact hi.2 l (by omega)

theorem path_block_read (platform : I1.PlatformWord64) bits current left right out
    (h : write_path_block bits current left right = ok out) :
    ∀ l, l < 24 → PathLevelReads bits current left right out l :=
  path_block_loop_read platform bits current left right _ out h

#print axioms path_block_step
#print axioms path_block_loop_read
#print axioms path_block_read
end I2
